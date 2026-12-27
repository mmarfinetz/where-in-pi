"""Check the Lean proof and compare its solver with both Python search paths."""

from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from pi_ranges import PiIndex, decimal  # noqa: E402


def digits(data):
    return str([int(chr(d)) for d in data])


def main():
    with (HERE.parent / "pi.txt").open("rb") as file:
        pi = file.read(96)
    proof = (HERE / "PiCover.lean").read_text(encoding="utf-8")
    checks = [f"example : pi32 = {digits(pi[:32])} := by decide"]
    direct = PiIndex(pi)
    indexed = PiIndex(pi)
    indexed._build()
    targets = [b"", pi[:1], pi[-6:], pi[:16], pi[4:12] + pi[6:14]]
    targets.extend(pi[i : i + 8] + pi[2 * i : 2 * i + 6] for i in range(32))
    targets.extend(decimal(bytes([b])) for b in range(256))
    for target in targets:
        pairs = list(direct.cover(target))
        if pairs != list(indexed.cover(target)):
            raise ValueError(f"Python search paths disagree on {target!r}")
        pieces = ", ".join(f"⟨{pos}, {size}⟩" for pos, size in pairs)
        checks.append(f"#guard solve source {digits(target)} == some [{pieces}]")
    program = proof + f"\ndef source : Digits := {digits(pi)}\n" + "\n".join(checks)
    checked = subprocess.run(
        ["lean", "-DwarningAsError=true", "--stdin"],
        cwd=HERE,
        text=True,
        input=program,
        stdout=subprocess.PIPE,
    )
    print(checked.stdout, end="")
    checked.check_returncode()
    if "sorryAx" in checked.stdout:
        raise ValueError("Incomplete Lean proof")
    print(f"π prefix verified. Both Python paths matched Lean on {len(targets)} targets.")


if __name__ == "__main__":
    main()
