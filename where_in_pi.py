"""Where in Pi | Decimal substring searches and reversible byte maps."""
import argparse
import os
from pathlib import Path
import struct
import zipfile
import zlib

import pi_ranges
from pi_ranges import DECIMAL, decimal

PREFIX = 3852
HEADER = struct.Struct(">4sQI")  # magic, number of original bytes, CRC-32
MAGIC = b"WIP1"
BLOCK = 65536


def pi_digits(limit=None):
    """Read the bundled decimal expansion from a directory or executable ZIP."""
    parent = Path(__file__).resolve().parent
    if parent.is_dir():
        with (parent / "pi.txt").open("rb") as f:
            result = f.read(limit)
    else:
        with zipfile.ZipFile(parent) as archive, archive.open("pi.txt") as f:
            result = f.read(limit)
    if not result.startswith(b"14159265358979323846") or not result.isdigit():
        raise ValueError("Invalid pi.txt. Expected fractional digits starting with 14159.")
    return result


def letters(s):
    """Bijective base 26, the same convention as spreadsheet column labels."""
    if not s or not s.isascii() or not s.isalpha() or not s.isupper():
        raise ValueError("Use uppercase A through Z in letters mode. For arbitrary text, use text.")
    if len(s) > 1000:
        raise ValueError("Use text for messages longer than 1,000 letters.")
    n = 0
    for char in s:
        n = 26 * n + ord(char) - 64
    return str(n).encode("ascii")


def first_position(pi, target):
    if not target:
        raise ValueError("Empty inputs have no specific position.")
    start = pi.find(target)
    return start + 1 if start >= 0 else None


def report(mode, value, pi):
    if mode == "digits":
        if not value.isascii() or not value.isdigit():
            raise ValueError("Digits mode takes only 0 through 9.")
        target = value.encode("ascii")
    elif mode == "letters":
        target = letters(value)
    else:
        if mode == "file":
            size = os.stat(value).st_size
        else:
            data = value.encode("utf-8")
            size = len(data)
        if size * 3 > len(pi):
            print(f"The encoding is {size * 3:,} digits. It cannot fit in {len(pi):,} digits.")
            print("Use ranges to find the fewest slices, or pack to map each byte separately.")
            return
        if mode == "file":
            with open(value, "rb") as f:
                data = f.read(len(pi) // 3 + 1)
        target = b"".join(decimal(data[i:i+BLOCK]) for i in range(0, len(data), BLOCK))
    start = first_position(pi, target)
    sample = target[:60].decode("ascii") + ("…" if len(target) > 60 else "")
    print(f"Target ({len(target):,} digits)  {sample}")
    if start is None:
        print(f"No continuous match in the first {len(pi):,} decimal places.")
        return
    print(f"First position  {start:,}  (the 1 in 3.14 is position 1)")
    i = start - 1
    before = pi[max(0, i - 12):i].decode("ascii")
    after = pi[i + len(target):i + len(target) + 12].decode("ascii")
    print(f"{before}[{sample}]{after}")


def byte_positions(pi):
    starts = [first_position(pi, code) for code in DECIMAL]
    if None in starts:
        raise ValueError("The digit source lacks at least one byte code.")
    return starts


def pack(source, out):
    """Write the one-based first position of each byte code, in input order."""
    positions = [struct.pack(">H", pos) for pos in byte_positions(pi_digits(PREFIX))]
    out.write(HEADER.pack(MAGIC, 0, 0))
    length = checksum = 0
    for block in iter(lambda: source.read(BLOCK), b""):
        length += len(block)
        checksum = zlib.crc32(block, checksum)
        out.write(b"".join(positions[b] for b in block))
    out.seek(0)
    out.write(HEADER.pack(MAGIC, length, checksum))


def pack_ranges(source, out, encoding="auto"):
    """Write a minimum-count map for the selected representation."""
    data = source.read()
    count, name, size, records = pi_ranges.optimize(pi_digits(), data, encoding)
    out.write(HEADER.pack(pi_ranges.MAGIC, len(data), zlib.crc32(data)))
    out.write(pi_ranges.DETAILS.pack(pi_ranges.ENCODINGS.index(name), size))
    out.write(records)
    return count, name


def read_header(source):
    header = source.read(HEADER.size)
    if len(header) != HEADER.size:
        raise ValueError("Incomplete map header.")
    return HEADER.unpack(header)


def show_pairs(source):
    magic, length, _ = read_header(source)
    if magic != pi_ranges.MAGIC:
        raise ValueError("Expected a WIP2 range map.")
    name, size = pi_ranges.read_details(source)
    print(f"# encoding={name} bytes={length} payload_bytes={size}")
    print("position\tlength")
    for pos, digits in pi_ranges.read_pairs(source):
        print(f"{pos}\t{digits}")


def unpack(source, out):
    """Restore a WIP1 byte map or a WIP2 range map."""
    magic, length, expected = read_header(source)
    if magic == pi_ranges.MAGIC:
        data = pi_ranges.restore(pi_digits(), source, length)
        if zlib.crc32(data) != expected:
            raise ValueError("Range map checksum mismatch.")
        out.write(data)
        return
    if magic != MAGIC:
        raise ValueError("Unrecognized map format.")
    pi = pi_digits(PREFIX)
    lookup = {p: int(pi[p-1:p+2]) for p in byte_positions(pi)}
    checksum = 0
    while length:
        amount = min(length, BLOCK)
        block = source.read(2 * amount)
        if len(block) != 2 * amount:
            raise ValueError("Incomplete position list.")
        try:
            data = bytes(lookup[pos] for pos, in struct.iter_unpack(">H", block))
        except KeyError as exc:
            raise ValueError("Invalid byte position.") from exc
        checksum = zlib.crc32(data, checksum)
        out.write(data)
        length -= amount
    if source.read(1) or checksum != expected:
        raise ValueError("The map has extra data or a checksum mismatch.")


def convert(action, source, destination):
    """Refuse to overwrite, and remove incomplete outputs after errors."""
    with open(source, "rb") as f:
        output = Path(destination)
        dest = output.open("xb")
        try:
            with dest:
                result = action(f, dest)
        except BaseException:
            output.unlink(missing_ok=True)
            raise
    print(f"Wrote {output} ({output.stat().st_size:,} bytes)")
    return result


def main():
    parser = argparse.ArgumentParser(
        description="Where in Pi | Search 10 million decimals offline or map a file to positions."
    )
    subs = parser.add_subparsers(dest="mode", required=True)
    for mode, help_text in (
        ("digits", "Find a literal digit string, preserving leading zeroes"),
        ("text", "Encode Unicode text with UTF-8 and three digits per byte"),
        ("letters", "Encode an uppercase A–Z name like a spreadsheet column"),
        ("file", "Search a whole file as one continuous sequence"),
    ):
        cmd = subs.add_parser(mode, help=help_text)
        cmd.add_argument("value", metavar="PATH" if mode == "file" else "INPUT")
    for mode, help_text in (
        ("ranges", "Find the fewest position and length pairs and write a WIP2 map"),
        ("pack", "Record separate positions for each byte of a file"),
        ("unpack", "Restore a file from its positions and check the result"),
    ):
        cmd = subs.add_parser(mode, help=help_text)
        cmd.add_argument("source")
        cmd.add_argument("destination")
        if mode == "ranges":
            cmd.add_argument("--encoding", choices=("auto",) + pi_ranges.ENCODINGS,
                             default="auto", help="Digit representation (default: fewest pairs across encodings)")
    cmd = subs.add_parser("pairs", help="Print the ordered positions and digit lengths in a WIP2 map")
    cmd.add_argument("source")
    args = parser.parse_args()
    try:
        if args.mode == "ranges":
            count, name = convert(
                lambda f, out: pack_ranges(f, out, args.encoding), args.source, args.destination
            )
            unit = "pair" if count == 1 else "pairs"
            print(f"{count:,} {unit} ({name} encoding)")
        elif args.mode == "pairs":
            with open(args.source, "rb") as f:
                show_pairs(f)
        elif args.mode in ("pack", "unpack"):
            convert(pack if args.mode == "pack" else unpack, args.source, args.destination)
        else:
            report(args.mode, args.value, pi_digits())
    except (ValueError, OSError, zipfile.BadZipFile) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
