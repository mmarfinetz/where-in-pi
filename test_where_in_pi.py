import io
import tempfile
import unittest
from pathlib import Path

import where_in_pi as w


class Demo(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pi = w.pi_digits()

    def test_search(self):
        self.assertEqual(len(self.pi), 10_000_000)
        for pattern, pos in [
            (b"14159", 1), (b"999999", 762), (b"031415", 1_259_350),
            (w.decimal(b"Hi"), 349_566), (w.decimal("π".encode()), 180_732),
            (w.letters("MITCH"), 3_642_036), (w.decimal(b"Mitch"), None)
        ]:
            self.assertEqual(w.first_position(self.pi, pattern), pos)
        self.assertEqual(w.decimal(bytes([0, 7, 255])), b"000007255")
        self.assertEqual(w.letters("MITCH"), b"6112478")
        self.assertEqual(w.letters("AA"), b"27")
        with self.assertRaises(ValueError):
            w.first_position(self.pi, b"")
        with self.assertRaises(ValueError):
            w.letters("lowercase")

    def test_dictionary(self):
        self.assertEqual(max(w.byte_positions(self.pi[:3852])), 3850)
        self.assertEqual(self.pi[3849:3852], b"044")
        with self.assertRaises(ValueError):
            w.byte_positions(self.pi[:3851])

    def test_round_trip(self):
        for data in [b"", b"Hi", bytes(range(256)) * 500 + b"\x00", "π 🥧".encode()]:
            mapped, restored = io.BytesIO(), io.BytesIO()
            w.pack(io.BytesIO(data), mapped)
            self.assertEqual(len(mapped.getvalue()), 16 + len(data) * 2)
            mapped.seek(0)
            w.unpack(mapped, restored)
            self.assertEqual(restored.getvalue(), data)

    def test_bad_map(self):
        buf = io.BytesIO()
        w.pack(io.BytesIO(b"AB"), buf)
        data = buf.getvalue()
        for bad in [b"", data[:-1], data+b"x", data[:-2]+data[-4:-2], data[:-2]+b"\x00\x00"]:
            with self.assertRaises(ValueError):
                w.unpack(io.BytesIO(bad), io.BytesIO())

    def test_destination(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, dest = Path(tmp)/"original", Path(tmp)/"result"
            source.write_bytes(b"bad")
            with self.assertRaises(ValueError):
                w.convert(w.unpack, source, dest)
            self.assertFalse(dest.exists())
            with self.assertRaises(FileExistsError):
                w.convert(w.pack, source, source)
            self.assertEqual(source.read_bytes(), b"bad")


if __name__ == "__main__":
    unittest.main()
