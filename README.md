# Where in Pi

Search the first 10,000,000 decimal places of π or reconstruct any file from an ordered list of π slices. Search stays on your computer. Requires Python 3.9 or newer and uses only the standard library.

## Try it

Clone the repository and run these commands inside it.

```sh
python3 . digits 031415
python3 . text 'π'
python3 . text Mitch
python3 . letters MITCH
python3 . --help
```

Run the tests with `python3 -m unittest -v`.

Python can also run the whole project from a single ZIP. Build it with `git archive -o where-in-pi.zip HEAD`, then use `python3 where-in-pi.zip` in place of `python3 .` anywhere.

## Three representations

| Mode | Rule | Example | First position |
|---|---|---|---|
| digits | Keep literal digits, including leading zeroes | 031415 | 1,259,350 |
| text or file | Three decimal digits per byte, from 000 to 255. Text becomes UTF-8 first. | π → 207128 | 180,732 |
| text | Case, spaces and punctuation are significant. | Mitch → 077105116099104 | No hit in 10 million |
| letters | Uppercase A–Z as a spreadsheet column number | MITCH → 6112478 | 3,642,036 |

The first digit is the 1 in 3.14. A hit is one continuous substring. A miss only rules it out within this prefix. File searches use the raw contents, excluding the filename and filesystem metadata. The program skips the scan if the encoded file exceeds the entire prefix.

The letters mode starts at zero and replaces the running value with 26 times that value plus the next letter's number, with A = 1 through Z = 26. For MITCH the intermediate values are 13, 347, 9042, 235095 and 6112478. This coding is reversible on uppercase A–Z strings. Use text to preserve the original case.

## Find the fewest π slices for a file

Substitute any local file for `sample.bin` and choose new output paths.

```sh
python3 . ranges sample.bin sample.wip
python3 . pairs sample.wip
python3 . unpack sample.wip restored.bin
cmp sample.bin restored.bin
```

Each pair gives a **one-based position and a length in decimal digits**. Read the slices in order, concatenate them, then reverse the encoding recorded in the map. Slices may overlap, repeat, jump backward or split a byte code. The original file and filename are unnecessary for decoding. Keep the same π prefix available. Empty files need zero pairs.

For example, the five bytes of `Mitch` become `0332481717096` under the dense encoding. Two slices suffice, `(2529237, 7)` and `(456261, 6)`. No single slice in the bundled prefix matches all 13 digits.

### What is minimized

For a fixed digit string and π prefix, the algorithm **provably minimizes the number of pairs**. It takes the longest available match at the current offset, using the earliest position on ties. To see why, take an optimal cover and replace its beginning with that longest match. This consumes at least its first slice. If it ends inside a later slice, the unused suffix is itself a valid slice at a shifted position. The replacement cannot increase the count. Repeat the argument for the remaining target. This is a classical result about greedy parsing. See [related work](#related-work).

By default, `ranges` selects the minimum count across the applicable encodings below. To use exactly the same digit string as the original `file` command, run `python3 . ranges sample.bin sample.wip --encoding decimal`.

| Encoding | How the target digits are formed |
|---|---|
| `digits` | Literal ASCII digits, including leading zeroes. No spaces or trailing newline. |
| `decimal` | Three digits per byte, from 000 to 255. |
| `dense` | Treat each 256-byte block as a big-endian integer and pad to 617 decimal digits. A final block of k bytes uses the number of digits in 256^k − 1. |
| `zlib`, `bz2`, `lzma` | Compress the file with the selected standard library codec, then apply the dense encoding. |

The guarantee covers these specific targets and the loaded prefix. A different encoding or a longer prefix might use fewer pairs. The map itself can exceed the original file size. For example, the bundled 147-byte `__main__.py` needed 65 pairs with `decimal`, 54 with `dense` and 43 with `zlib` in a local run. The 43-pair map occupied 197 bytes. Compression results can vary by library version. Inspect that run in [examples/main.tsv](examples/main.tsv) or try `python3 . unpack examples/main.wip restored.py`.

### Format and resource use

WIP2 uses big-endian integers. Its 25-byte header contains the magic `WIP2`, original byte count (8), original CRC-32 (4), encoding ID (1, numbered from 0 in table order) and byte count before conversion to digits (8). The records follow until EOF. Each has a 24-bit position and an 8-bit length. An all-zero record introduces a 64-bit position and a 64-bit length instead, so long matches stay intact. Unpack validates ranges, lengths and CRC-32. Output files must be new.

Range mode holds the input, encoded data and maps in memory. After 32 direct lookups on a large prefix it builds an index of every overlapping six-digit window, about 44 MB extra for the bundled digits. It reuses this index across encodings. Shorter matches use a direct search. For large files, specifying one encoding saves work.

## Lean verification

The proofs need only Lean 4.23.0 and its standard library. With [elan](https://github.com/leanprover/elan) installed, run

```sh
(cd formal && lake build)
python3 formal/check.py
```

The first command checks the proofs and prints the axioms they use. The second confirms that those are only Lean's three standard axioms, then compares the Lean definitions with the Python code on 1,666 cases built from the first 96 digits of `pi.txt`.

[PiCover.lean](formal/PiCover.lean) contains an executable reference solver.

- `run_correct` proves that taking any longest available match yields a minimum cover. Each step consumes at least one digit, so the target length bounds the number of steps.
- `solve_correct` instantiates the proof with a terminating exhaustive search. A successful result consists of positive, in-bounds slices that reconstruct the target exactly. Every competing valid cover uses at least as many pairs. `solve_none_iff` characterizes impossible targets.
- `decimal_file` proves that every finite byte file can be reconstructed from a minimum cover of its three-digit-per-byte encoding for any source beginning with the listed 32 digits of π. Those digits contain every decimal symbol.

[PiFormat.lean](formal/PiFormat.lean) covers the encodings and the WIP2 format.

- `dense_roundtrip` proves that the dense encoding is reversible, and `dense_length` that its digit count follows from the byte count. `digitCount_le` shows that the padding width is as small as possible.
- `auto_correct` proves that the pair count chosen across several encodings is at most that of any cover of any of them.
- `records_roundtrip` proves that the short and wide records read back exactly.
- `wip2_file` puts these together. Packing any byte file in any of the six encodings succeeds, uses the fewest pairs for that encoding, and unpacks to the original file. The source must begin with the 32 digits above, sizes must fit in 64 bits, and the `digits` encoding must be given ASCII digits.

The Lean model of the format defines the real CRC-32. It treats zlib, bz2 and lzma as arbitrary codecs assumed to be lossless.

The theorems are about the Lean definitions. The Python code is tested against them, and is not itself verified. The comparisons cover both search paths, the dense encoding around its block boundaries, whole WIP2 files byte for byte, and rejection of damaged maps. The compression libraries and the computation of π remain outside the proof.

## Original one-position-per-byte format

```sh
python3 . file sample.bin
python3 . pack sample.bin legacy.wip
python3 . unpack legacy.wip restored-legacy.bin
```

Every code from 000 through 255 occurs somewhere in the first 3,852 decimal places. The final new code, 044, starts at position 3,850. You can verify this in the dictionary test. For each byte, pack records its first position. Unpack reads three digits of π at that position and turns those digits back into a byte. The positions may jump backward, repeat or overlap. Empty files also round-trip. The file operations stream blocks and refuse to overwrite existing output.

The WIP1 format uses a 16-byte header (four bytes for WIP1, an eight-byte length and four bytes for CRC-32) followed by one two-byte position per input byte. Integers are big-endian. A 1,024-byte input produces a 2,064-byte map. The list of positions carries the information. Use this for puzzles and experiments. It provides no confidentiality and takes more space than the input.

## Why short inputs work best

In a model of independent uniform decimal digits, a fixed k-digit target has probability 10 to the power of −k at each starting position. In N digits, the expected number of hits is max(0, N − k + 1) divided by 10 to the power of k. Overlapping windows need not be independent. This is a model for estimating scale. Whether every finite string appears somewhere in π is an open question.

The bundled digits were computed locally with GNU MPFR. The lower and upper bounds for π gave identical truncated digits at all 10,000,000 places. For a larger local search you can replace pi.txt with a verified longer prefix of fractional digits only, with no leading 3, decimal point, separators or line breaks. The standard search loads the digit file into memory. For very large data use a memory-mapped file and consider a suffix array for repeated queries.

## Related work

The optimality theorem is not new. It is a special case of a known result, because the slices of a fixed source include every suffix of each slice.

- M. Cohn and R. Khazan, *Parsing with prefix and suffix dictionaries*, Data Compression Conference, 1996. Greedy parsing uses the fewest phrases for any fixed suffix-closed dictionary, as restated by Crochemore et al. below.
- M. Crochemore, A. Langiu and F. Mignosi, [Note on the greedy parsing optimality for dictionary-based text compression](https://arxiv.org/abs/1211.5350), 2012. Extends the result to dictionaries that change during parsing, and credits J. Storer and T. Szymanski (1982) with the case of LZ77 with an unbounded dictionary.
- P.-F. Marteau, [On the adaptive covering complexity of strings](https://arxiv.org/abs/2610.26021), 2026. Proves greedy optimality by an exchange lemma for covers that draw on a fixed dictionary and on the text already decoded.
- [cslib-frontier](https://github.com/cslib-community/cslib-frontier/blob/HEAD/CslibFrontier/Algorithms/Lean/LempelZiv/LZ77.lean) proves in Lean 4 that greedy LZ77 parsing uses the fewest phrases. Its phrases copy from the text already written and end with one extra symbol.
- C.-S. Senjak and M. Hofmann, [An implementation of Deflate in Coq](https://arxiv.org/abs/1609.01220), 2016, and [lean-zip](https://github.com/kim-em/lean-zip) in Lean 4 prove that decompression inverts compression.

This project formalizes the fixed-source case in Lean 4, applies it to the digits of π, and verifies a file format built on it.

Other projects that look things up in π:

- [Where in Pi Is](https://github.com/engelke/where-in-pi-is) searches decimal digit strings.
- [Everything-PI](https://github.com/loryzeta33/Everything-PI) includes ASCII text search.
- [πfs](https://github.com/philipl/pifs) looks up individual bytes.
- [pi-encode](https://github.com/daxtens/pi-encode) experiments with ranges of bits.
