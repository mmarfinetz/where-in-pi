"""Exact minimum-count covers of digit strings by substrings of a finite π prefix."""

from array import array
import bz2
import lzma
import struct
import zlib

# One-based position in the top 24 bits, digit count in the low eight.
# Zero introduces a wide record for long matches or larger digit sources.
SHORT = struct.Struct(">I")
WIDE = struct.Struct(">QQ")
MAGIC = b"WIP2"
ENCODINGS = ("digits", "decimal", "dense", "zlib", "bz2", "lzma")
COMPRESSORS = {
    "zlib": lambda data: zlib.compress(data, 9),
    "bz2": bz2.compress,
    "lzma": lzma.compress,
}
DETAILS = struct.Struct(">BQ")  # encoding id, byte count before converting to digits
KEY = 6
DECIMAL = tuple(b"%03d" % i for i in range(256))


def decimal(data):
    """Every byte becomes exactly three digits, including leading zeroes."""
    return b"".join(DECIMAL[value] for value in data)


def _common(pi, start, target, offset, length):
    """Extend a known match, comparing long runs in blocks."""
    limit = min(len(pi) - start, len(target) - offset)
    step = 1
    while length < limit:
        end = min(length + step, limit)
        if pi[start + length : start + end] == target[offset + length : offset + end]:
            length = end
            step *= 2
        elif step == 1:
            break
        else:
            step //= 2
    return length


class PiIndex:
    """Share a lazy occurrence index across targets. All matches include overlaps."""

    def __init__(self, pi):
        self.pi = pi
        self.heads = None
        self.scans = 0

    def _build(self):
        # Linked lists in ascending position order, with 0 as the sentinel.
        pi = self.pi
        zero = array("I" if len(pi) < 2**32 else "Q", [0])
        heads = zero * (10**KEY)
        links = zero * (len(pi) + 1)
        for pos in range(len(pi) - KEY + 1, 0, -1):
            key = int(pi[pos - 1 : pos - 1 + KEY])
            links[pos] = heads[key]
            heads[key] = pos
        self.heads, self.links = heads, links

    def _scan(self, target, offset, prefix):
        self.scans += 1
        best = length = 0
        pos = self.pi.find(prefix) + 1
        while pos:
            best = pos
            length = _common(self.pi, pos - 1, target, offset, len(prefix))
            if offset + length == len(target):
                break
            # Only a strictly longer match could win. Include overlaps.
            prefix = target[offset : offset + length + 1]
            pos = self.pi.find(prefix, pos) + 1
        return best, length

    def _indexed(self, target, offset, prefix):
        pi = self.pi
        best = length = 0
        pos = self.heads[int(prefix)]
        while pos:
            # Reject candidates that cannot improve on the current best.
            probe = pos - 1 + length
            if not length or (probe < len(pi) and pi[probe] == target[offset + length]):
                size = _common(pi, pos - 1, target, offset, KEY)
                if size > length:
                    best, length = pos, size
                    if offset + length == len(target):
                        break
            pos = self.links[pos]
        return best, length

    def _longest(self, target, offset):
        prefix = target[offset : offset + KEY]
        if len(prefix) == KEY:
            # Avoid indexing 10 million digits for a short file or a single hit.
            if self.heads is None and self.scans >= 32 and len(self.pi) >= 100_000:
                self._build()
            search = self._scan if self.heads is None else self._indexed
            pos, length = search(target, offset, prefix)
            if length:
                return pos, length
            prefix = prefix[:-1]
        while prefix:
            start = self.pi.find(prefix)
            if start >= 0:
                return start + 1, len(prefix)
            prefix = prefix[:-1]
        raise ValueError(f"No match for digit at offset {offset} in the target.")

    def cover(self, target):
        """Yield a minimum number of (one-based start, digit count) pairs.

        Every suffix of a valid slice is valid. Taking the longest first
        slice can therefore only remove or shorten slices in any other cover.
        """
        if target and not target.isdigit():
            raise ValueError("The target must contain only ASCII digits.")
        offset = 0
        while offset < len(target):
            position, length = self._longest(target, offset)
            yield position, length
            offset += length


# Fixed-width big-endian integers keep leading zero bytes. The last block
# uses only the width needed for its actual number of bytes.
GROUP = 256
WIDTH = tuple(len(str(256**n - 1)) for n in range(GROUP + 1))


def dense(data):
    result = bytearray()
    for i in range(0, len(data), GROUP):
        block = data[i : i + GROUP]
        result.extend(b"%0*d" % (WIDTH[len(block)], int.from_bytes(block, "big")))
    return bytes(result)


def _targets(data, encoding):
    if encoding != "auto" and encoding not in ENCODINGS:
        raise ValueError("Unknown encoding.")
    if encoding == "digits" or (encoding == "auto" and data.isdigit()):
        yield "digits", len(data), data
    if encoding in ("auto", "dense"):
        yield "dense", len(data), dense(data)
    for name, compress in COMPRESSORS.items():
        if encoding in ("auto", name):
            compressed = compress(data)
            yield name, len(compressed), dense(compressed)
    if encoding in ("auto", "decimal"):
        yield (
            "decimal",
            len(data),
            b"".join(decimal(data[i : i + 65536]) for i in range(0, len(data), 65536)),
        )


def optimize(pi, data, encoding):
    """Choose the fewest records, stopping at the absolute minimum of zero or one."""
    index = PiIndex(pi)
    winner = None
    for name, size, target in _targets(data, encoding):
        records = bytearray()
        count = 0
        for pos, length in index.cover(target):
            count += 1
            if winner and count > winner[0]:
                break
            if pos < 1 << 24 and length < 256:
                records.extend(SHORT.pack(pos << 8 | length))
            else:
                records.extend(SHORT.pack(0))
                records.extend(WIDE.pack(pos, length))
        else:
            if not winner or (count, len(records)) < (winner[0], len(winner[3])):
                winner = count, name, size, records
            if count <= 1:
                break
    return winner


def read_details(source):
    raw = source.read(DETAILS.size)
    if len(raw) != DETAILS.size:
        raise ValueError("Incomplete range header.")
    code, size = DETAILS.unpack(raw)
    if code >= len(ENCODINGS):
        raise ValueError("Unknown range encoding.")
    return ENCODINGS[code], size


def read_pairs(source):
    while True:
        raw = source.read(SHORT.size)
        if not raw:
            return
        if len(raw) != SHORT.size:
            raise ValueError("Incomplete range.")
        (value,) = SHORT.unpack(raw)
        if value:
            pos, length = divmod(value, 256)
        else:
            raw = source.read(WIDE.size)
            if len(raw) != WIDE.size:
                raise ValueError("Incomplete wide range.")
            pos, length = WIDE.unpack(raw)
        if not pos or not length:
            raise ValueError("Positions and lengths must be positive.")
        yield pos, length


def restore(pi, source, original_size):
    name, size = read_details(source)
    if name not in COMPRESSORS and size != original_size:
        raise ValueError("Invalid payload size.")
    if name == "digits":
        expected = size
    elif name == "decimal":
        expected = size * 3
    else:
        groups, tail = divmod(size, GROUP)
        expected = groups * WIDTH[GROUP] + (WIDTH[tail] if tail else 0)
    digits = bytearray()
    for pos, length in read_pairs(source):
        start = pos - 1
        if start + length > len(pi) or len(digits) + length > expected:
            raise ValueError("Range exceeds the digit source or payload length.")
        digits.extend(pi[start : start + length])
    if len(digits) != expected:
        raise ValueError("Incomplete digit payload.")
    if name == "digits":
        return digits
    if name == "decimal":
        return bytes(int(digits[i : i + 3]) for i in range(0, expected, 3))
    data = bytearray()
    offset = 0
    for i in range(0, size, GROUP):
        n = min(GROUP, size - i)
        end = offset + WIDTH[n]
        try:
            data.extend(int(digits[offset:end]).to_bytes(n, "big"))
        except OverflowError as exc:
            raise ValueError("Invalid dense block.") from exc
        offset = end
    if name in COMPRESSORS:
        return _decompress(name, data, original_size)
    return data


def _decompress(name, data, original_size):
    if name == "zlib":
        decoder = zlib.decompressobj()
    elif name == "bz2":
        decoder = bz2.BZ2Decompressor()
    else:
        decoder = lzma.LZMADecompressor(memlimit=64 * 1024 * 1024)
    try:
        result = decoder.decompress(data, original_size + 1)
    except (OverflowError, OSError, zlib.error, lzma.LZMAError) as exc:
        raise ValueError("Invalid compressed payload.") from exc
    if not decoder.eof or decoder.unused_data or len(result) != original_size:
        raise ValueError("Incorrect compressed payload length.")
    return result
