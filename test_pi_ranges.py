import io
from itertools import product
import unittest
from unittest.mock import patch

import pi_ranges as r
import where_in_pi as w


def minimum_count(pi, target):
    """Independent exhaustive dynamic program over all possible last cuts."""
    costs = [0]
    for end in range(1, len(target) + 1):
        costs.append(1 + min(costs[i] for i in range(end) if target[i:end] in pi))
    return costs[-1]


def binary_words(size):
    for word in product(b"01", repeat=size):
        yield bytes(word)


class CoverTests(unittest.TestCase):
    def check_cover(self, index, target):
        pairs = list(index.cover(target))
        self.assertEqual(len(pairs), minimum_count(index.pi, target))
        cursor = 0
        for pos, length in pairs:
            piece = target[cursor : cursor + length]
            self.assertEqual(index.pi[pos - 1 : pos - 1 + length], piece)
            self.assertEqual(index.pi.find(piece) + 1, pos)
            if cursor + length < len(target):
                self.assertNotIn(target[cursor : cursor + length + 1], index.pi)
            cursor += length
        self.assertEqual(cursor, len(target))

    def test_all_short_covers(self):
        targets = [word for n in range(9) for word in binary_words(n)]
        for pi in binary_words(6):
            if len(set(pi)) == 2:
                index = r.PiIndex(pi)
                for target in targets:
                    self.check_cover(index, target)

    def test_indexed_and_direct(self):
        pi = b"000000011000000000110000000"
        direct, indexed = r.PiIndex(pi), r.PiIndex(pi)
        indexed._build()
        for target in (
            pi,
            b"0000000011",
            b"0000000" * 4,
            b"111111",
            b"000000110000000110",
        ):
            self.check_cover(direct, target)
            self.check_cover(indexed, target)
            self.assertEqual(list(direct.cover(target)), list(indexed.cover(target)))

    def test_invalid_targets(self):
        for target in (b"012", b"0\n", b"000000x"):
            with self.assertRaises(ValueError):
                list(r.PiIndex(b"01").cover(target))

    def test_real_cross_byte_split(self):
        pi = w.pi_digits()
        self.assertEqual(
            list(r.PiIndex(pi).cover(w.decimal(b"Mitch"))),
            [(35138, 6), (2702271, 7), (270, 2)],
        )
        self.assertEqual(
            list(r.PiIndex(pi).cover(r.dense(b"Mitch"))), [(2529237, 7), (456261, 6)]
        )


class MapTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pi = w.pi_digits(100_000)

    def setUp(self):
        digits = patch.object(w, "pi_digits", return_value=self.pi)
        digits.start()
        self.addCleanup(digits.stop)

    def pack(self, data, encoding):
        buf = io.BytesIO()
        count, name = w.pack_ranges(io.BytesIO(data), buf, encoding)
        buf.seek(0)
        self.assertEqual(w.read_header(buf)[:2], (b"WIP2", len(data)))
        self.assertEqual(r.read_details(buf)[0], name)
        pairs = list(r.read_pairs(buf))
        self.assertEqual(count, len(pairs))
        restored = io.BytesIO()
        buf.seek(0)
        w.unpack(buf, restored)
        self.assertEqual(restored.getvalue(), data)
        return buf.getvalue(), count, name

    def test_each_codec_and_auto_minimum(self):
        for data in (
            b"",
            b"\0" + bytes(range(256)) + b"\0",
            b"00000123" * 60,
            "π 🥧".encode(),
        ):
            counts = {}
            for name in r.ENCODINGS:
                if name != "digits" or not data or data.isdigit():
                    counts[name] = self.pack(data, name)[1]
            _, count, selected = self.pack(data, "auto")
            self.assertEqual(count, min(counts.values()))
            self.assertEqual(count, counts[selected])

    def test_long_slice(self):
        for n in (255, 256, len(self.pi)):
            raw, count, name = self.pack(self.pi[:n], "auto")
            self.assertEqual((count, name), (1, "digits"))
            self.assertEqual(len(raw), 25 + (4 if n == 255 else 20))

    def test_bad_maps(self):
        raw = self.pack(self.pi[:8], "digits")[0]
        header = raw[:25]
        for bad in [
            raw[:20],
            raw[:-1],
            raw + b"x",
            raw[:16] + b"\xff" + raw[17:],
            header + r.SHORT.pack(8),
            header + r.SHORT.pack(1 << 8),
            header + r.SHORT.pack(100_000 << 8 | 8),
            header + r.SHORT.pack(2 << 8 | 8),
            header + r.SHORT.pack(0),
            header,
            raw + raw[25:],
        ]:
            with self.assertRaises(ValueError):
                w.unpack(io.BytesIO(bad), io.BytesIO())

    def test_invalid_dense_and_decimal(self):
        for name in ("dense", "decimal"):
            payload = r.DETAILS.pack(r.ENCODINGS.index(name), 1) + r.SHORT.pack(259)
            with self.assertRaises(ValueError):
                r.restore(b"999", io.BytesIO(payload), 1)

    def test_invalid_compression(self):
        for name, compress in r.COMPRESSORS.items():
            raw = compress(b"12345")
            for data, length in ((raw, 4), (raw, 6), (raw[:-1], 5), (raw + b"x", 5)):
                with self.assertRaises(ValueError):
                    r._decompress(name, data, length)
