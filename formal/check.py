"""Check the Lean proofs and compare the Lean definitions with the Python code."""

from concurrent.futures import ThreadPoolExecutor
import io
import os
from pathlib import Path
import subprocess
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import pi_ranges as r  # noqa: E402
import where_in_pi as w  # noqa: E402

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STORED = {name: bytes for name in r.COMPRESSORS}


def numbers(data):
    return str(list(data))


def digits(data):
    return numbers(d - 48 for d in data)


def lean(*command, program=None):
    """Run a command in the Lean project, showing its output if it fails."""
    done = subprocess.run(command, cwd=HERE, input=program, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if done.returncode:
        print(done.stdout, end="")
        raise SystemExit(f"{command[0]} failed")
    return done.stdout


def check_axioms():
    """Every reported theorem may use only Lean's three standard axioms."""
    count = 0
    for name in ("PiCover", "PiFormat"):
        for line in lean("lake", "env", "lean", f"{name}.lean").splitlines():
            if "depends on axioms:" in line:
                used = line.split("[", 1)[1].rstrip("]").split(", ")
                if not ALLOWED.issuperset(used):
                    raise SystemExit(f"Unexpected axiom. {line}")
                count += 1
            elif "does not depend on any axioms" in line:
                count += 1
    return count


def cover_checks(pi):
    """The Lean solver and both Python search paths return the same pairs."""
    direct, indexed = r.PiIndex(pi), r.PiIndex(pi)
    indexed._build()
    targets = [b"", pi[:1], pi[-6:], pi[:16], pi[4:12] + pi[6:14]]
    targets.extend(pi[i : i + 8] + pi[2 * i : 2 * i + 6] for i in range(32))
    targets.extend(r.decimal(bytes([b])) for b in range(256))
    for target in targets:
        pairs = list(direct.cover(target))
        if pairs != list(indexed.cover(target)):
            raise SystemExit(f"Python search paths disagree on {target!r}")
        pieces = ", ".join(f"⟨{pos}, {size}⟩" for pos, size in pairs)
        yield f"#guard solve source {digits(target)} == some [{pieces}]"


def dense_checks():
    """The dense encodings agree around every block boundary up to 600 bytes."""
    for size in (0, 1, 2, 5, 255, 256, 257, 511, 512, 513, 600):
        for data in (bytes(size), b"\xff" * size, bytes(i * 73 % 256 for i in range(size))):
            yield f"#guard dense {numbers(data)} == {digits(r.dense(data))}"


def map_checks():
    """Whole WIP2 files agree byte for byte, and both sides reject the same damage."""
    samples = (b"", b"\0", b"\xff\0\xff", b"Mitch", "π 🥧".encode(), b"14159265", b"000123")
    for data in samples:
        for number, name in enumerate(r.ENCODINGS):
            if name == "digits" and data and not data.isdigit():
                continue
            out = io.BytesIO()
            w.pack_ranges(io.BytesIO(data), out, name)
            raw = out.getvalue()
            encoding = f".{name}" if number < 3 else f"(.packed {number - 3})"
            yield f"#guard pack stored source {encoding} {numbers(data)} == some {numbers(raw)}"
            if number > 3:
                continue
            damaged = [raw, raw[:-1], raw + b"\1", raw + raw[25:]]
            for i in range(len(raw)):
                damaged.append(raw[:i] + bytes([raw[i] ^ 1]) + raw[i + 1 :])
            for bad in damaged:
                yield f"#guard unpack stored source {numbers(bad)} == {unpacked(bad)}"
    # A piece longer than 255 digits needs the wide record.
    piece = r.SHORT.pack(0) + r.WIDE.pack(3, 256)
    yield f"#guard record ⟨3, 256⟩ == {numbers(piece)}"
    yield f"#guard readPairs 1 {numbers(piece)} == some [⟨3, 256⟩]"


def unpacked(raw):
    out = io.BytesIO()
    try:
        w.unpack(io.BytesIO(raw), out)
    except ValueError:
        return "none"
    return f"some {numbers(out.getvalue())}"


def stored(name, data, original_size):
    """Python's counterpart of Codecs.stored."""
    if len(data) != original_size:
        raise ValueError("Incorrect payload length.")
    return bytes(data)


def main():
    pi = w.pi_digits(96)
    lean("lake", "build")
    theorems = check_axioms()
    with patch.object(w, "pi_digits", return_value=pi), \
            patch.object(r, "COMPRESSORS", STORED), patch.object(r, "_decompress", stored):
        checks = [*cover_checks(pi), *dense_checks(), *map_checks()]
    setup = ["import PiFormat", "open PiCover", "open PiCover.Codecs (stored)",
             f"def source : Digits := {digits(pi)}",
             "#guard pi32 == source.take 32"]
    # Deal the checks out evenly to a few independent Lean processes.
    jobs = min(4, os.cpu_count() or 1)
    programs = ["\n".join(setup + checks[i::jobs]) for i in range(jobs)]
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(lambda text: lean(
            "lake", "env", "lean", "-DwarningAsError=true", "--stdin", program=text), programs))
    print(f"{theorems} theorems use only Lean's standard axioms.")
    print(f"π prefix verified. Python matched Lean on {len(checks)} comparisons.")


if __name__ == "__main__":
    main()
