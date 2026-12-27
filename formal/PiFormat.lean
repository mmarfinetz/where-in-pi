import PiCover

/-!
The digit encodings and the WIP2 container, on top of the cover solver.
Bytes are naturals below 256. Compression codecs are parameters: the only facts
used are that they map bytes to bytes and lose nothing.
-/
namespace PiCover

/-! ### Fixed-width positional notation, most significant digit first -/

def ofBase (b : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d * b ^ ds.length + ofBase b ds

def padded (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, n => n / b ^ w % b :: padded b w (n % b ^ w)

theorem padded_length (b w n : Nat) : (padded b w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => rw [padded, List.length_cons, ih]

theorem padded_lt {b : Nat} (hb : 0 < b) (w n : Nat) : ∀ d ∈ padded b w n, d < b := by
  induction w generalizing n with
  | zero => simp [padded]
  | succ w ih =>
    intro d hd
    rw [padded, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact Nat.mod_lt _ hb
    · exact ih _ d hd

theorem ofBase_lt {b : Nat} (ds : List Nat) (h : ∀ d ∈ ds, d < b) :
    ofBase b ds < b ^ ds.length := by
  induction ds with
  | nil => simp [ofBase]
  | cons d ds ih =>
    have hd : d + 1 ≤ b := h d (by simp)
    have tail := ih (fun a ha => h a (by simp [ha]))
    have le := Nat.mul_le_mul_right (b ^ ds.length) hd
    rw [Nat.succ_mul] at le
    rw [ofBase, List.length_cons, Nat.pow_succ, Nat.mul_comm (b ^ ds.length) b]
    omega

theorem ofBase_padded {b : Nat} (w n : Nat) (h : n < b ^ w) : ofBase b (padded b w n) = n := by
  induction w generalizing n with
  | zero => simp at h; simp [padded, ofBase, h]
  | succ w ih =>
    have pos : 0 < b ^ w := by
      rcases Nat.eq_zero_or_pos (b ^ w) with z | p
      · rw [Nat.pow_succ, z] at h; omega
      · exact p
    have top : n / b ^ w < b :=
      Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact h)
    rw [padded, ofBase, padded_length, ih _ (Nat.mod_lt _ pos), Nat.mod_eq_of_lt top]
    exact Nat.div_add_mod' n (b ^ w)

theorem padded_ofBase {b : Nat} (ds : List Nat) (h : ∀ d ∈ ds, d < b) :
    padded b ds.length (ofBase b ds) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : d < b := h d (by simp)
    have tail : ∀ a ∈ ds, a < b := fun a ha => h a (by simp [ha])
    have low := ofBase_lt ds tail
    have pos : 0 < b ^ ds.length := by omega
    have q : (d * b ^ ds.length + ofBase b ds) / b ^ ds.length = d := by
      rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt low, Nat.add_zero]
    have r : (d * b ^ ds.length + ofBase b ds) % b ^ ds.length = ofBase b ds := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt low]
    rw [List.length_cons, ofBase, padded, q, r, ih tail, Nat.mod_eq_of_lt hd]

/-! ### Dense encoding: 256-byte blocks as zero-padded decimal integers -/

/-- The length of the ordinary decimal numeral, so that `digitCount 0 = 1`. -/
def digitCount (n : Nat) : Nat :=
  if n < 10 then 1 else digitCount (n / 10) + 1

theorem lt_pow_digitCount (n : Nat) : n < 10 ^ digitCount n := by
  induction n using digitCount.induct with
  | case1 n h => rw [digitCount, if_pos h]; omega
  | case2 n h ih => rw [digitCount, if_neg h, Nat.pow_succ]; omega

/-- No shorter field can hold `n`, so the padding width is never wasteful. -/
theorem digitCount_le (n w : Nat) (pos : 0 < w) (h : n < 10 ^ w) : digitCount n ≤ w := by
  induction n using digitCount.induct generalizing w with
  | case1 n small => rw [digitCount, if_pos small]; exact pos
  | case2 n big ih =>
    cases w with
    | zero => omega
    | succ w =>
      rw [digitCount, if_neg big]
      rw [Nat.pow_succ] at h
      cases w with
      | zero => simp at h; omega
      | succ w => exact Nat.succ_le_succ (ih (w + 1) (by omega) (by omega))

/-- Decimal digits needed for every block of `n` bytes. -/
def width (n : Nat) : Nat := digitCount (256 ^ n - 1)

theorem width_ok (n : Nat) : 256 ^ n ≤ 10 ^ width n := by
  have h := lt_pow_digitCount (256 ^ n - 1)
  unfold width
  omega

def denseBlock (bs : List Nat) : Digits := padded 10 (width bs.length) (ofBase 256 bs)

def dense (bs : List Nat) : Digits :=
  if bs = [] then [] else denseBlock (bs.take 256) ++ dense (bs.drop 256)
termination_by bs.length
decreasing_by
  have := List.length_pos_iff.mpr ‹bs ≠ []›
  rw [List.length_drop]
  omega

/-- The decoder needs only the byte count, as stored in the map header. -/
def unDense (size : Nat) (ds : Digits) : List Nat :=
  if size = 0 then [] else
    let n := min 256 size
    padded 256 n (ofBase 10 (ds.take (width n))) ++ unDense (size - n) (ds.drop (width n))
termination_by size
decreasing_by omega

def denseSize (size : Nat) : Nat :=
  size / 256 * width 256 + if size % 256 = 0 then 0 else width (size % 256)

theorem denseBlock_length (bs : List Nat) : (denseBlock bs).length = width bs.length :=
  padded_length ..

theorem denseBlock_roundtrip (bs : List Nat) (bytes : ∀ b ∈ bs, b < 256) :
    padded 256 bs.length (ofBase 10 (denseBlock bs)) = bs := by
  rw [denseBlock, ofBase_padded _ _ (Nat.lt_of_lt_of_le (ofBase_lt bs bytes) (width_ok _)),
    padded_ofBase bs bytes]

theorem dense_digits (bs : List Nat) : ∀ d ∈ dense bs, d < 10 := by
  induction bs using dense.induct with
  | case1 => simp [dense]
  | case2 bs h ih =>
    rw [dense, if_neg h]
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact padded_lt (by omega) _ _ d hd
    · exact ih d hd

theorem dense_roundtrip (bs : List Nat) (bytes : ∀ b ∈ bs, b < 256) :
    unDense bs.length (dense bs) = bs := by
  induction bs using dense.induct with
  | case1 => simp [unDense]
  | case2 bs h ih =>
    have pos : bs.length ≠ 0 := by simpa using h
    have first := denseBlock_roundtrip (bs.take 256) (fun b hb => bytes b (List.mem_of_mem_take hb))
    have tail := ih (fun b hb => bytes b (List.mem_of_mem_drop hb))
    have len := denseBlock_length (bs.take 256)
    rw [List.length_take] at first len
    rw [List.length_drop] at tail
    have sub : bs.length - min 256 bs.length = bs.length - 256 := by omega
    rw [dense, if_neg h, unDense, if_neg pos]
    simp only [List.take_left' len, List.drop_left' len]
    rw [first, sub, tail, List.take_append_drop]

/-- The digit count that `restore` computes from the header before decoding. -/
theorem dense_length (bs : List Nat) : (dense bs).length = denseSize bs.length := by
  induction bs using dense.induct with
  | case1 => simp [dense, denseSize]
  | case2 bs h ih =>
    have pos : bs.length ≠ 0 := by simpa using h
    rw [dense, if_neg h, List.length_append, denseBlock_length, ih, List.length_take,
      List.length_drop]
    unfold denseSize
    by_cases big : 256 ≤ bs.length
    · have q : bs.length / 256 = (bs.length - 256) / 256 + 1 := by omega
      have r : (bs.length - 256) % 256 = bs.length % 256 := by omega
      rw [q, r, Nat.min_eq_left big, Nat.succ_mul]
      omega
    · have q : bs.length / 256 = 0 := by omega
      have r : bs.length % 256 = bs.length := by omega
      have z : bs.length - 256 = 0 := by omega
      rw [q, r, z, Nat.min_eq_right (by omega), if_neg pos]
      simp

/-! ### Choosing among encodings -/

/-- Solve every candidate digit string and keep the fewest pieces. -/
def auto (s : Digits) : List Digits → Option (Digits × List Piece)
  | [] => none
  | t :: ts =>
    match solve s t, auto s ts with
    | none, r => r
    | some ps, none => some (t, ps)
    | some ps, some (u, qs) => if ps.length ≤ qs.length then some (t, ps) else some (u, qs)

def AutoSpec (s : Digits) (ts : List Digits) : Option (Digits × List Piece) → Prop
  | none => ∀ u ∈ ts, ∀ qs, ¬ Covers s u qs
  | some (t, ps) => t ∈ ts ∧ Optimal s t ps ∧ ∀ u ∈ ts, ∀ qs, Covers s u qs → ps.length ≤ qs.length

/-- The winner beats every cover of every candidate, not only the solver's own. -/
theorem auto_correct (s : Digits) (ts : List Digits) : AutoSpec s ts (auto s ts) := by
  induction ts with
  | nil => simp [auto, AutoSpec]
  | cons t ts ih =>
    have ok := solve_correct s t
    rw [auto]
    cases a : solve s t with
    | none =>
      rw [a] at ok
      cases b : auto s ts with
      | none =>
        rw [b] at ih
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ok
        · exact ih u hu
      | some r =>
        rw [b] at ih
        refine ⟨List.mem_cons_of_mem _ ih.1, ih.2.1, ?_⟩
        intro u hu qs c
        rcases List.mem_cons.mp hu with rfl | hu
        · exact absurd c (ok qs)
        · exact ih.2.2 u hu qs c
    | some ps =>
      rw [a] at ok
      cases b : auto s ts with
      | none =>
        rw [b] at ih
        refine ⟨List.mem_cons_self, ok, ?_⟩
        intro u hu qs c
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ok.2 qs c
        · exact absurd c (ih u hu qs)
      | some r =>
        rw [b] at ih
        by_cases le : ps.length ≤ r.2.length
        · simp only [le, if_true]
          refine ⟨List.mem_cons_self, ok, ?_⟩
          intro u hu qs c
          rcases List.mem_cons.mp hu with rfl | hu
          · exact ok.2 qs c
          · exact Nat.le_trans le (ih.2.2 u hu qs c)
        · simp only [le, if_false]
          refine ⟨List.mem_cons_of_mem _ ih.1, ih.2.1, ?_⟩
          intro u hu qs c
          rcases List.mem_cons.mp hu with rfl | hu
          · have := ok.2 qs c
            omega
          · exact ih.2.2 u hu qs c

/-! ### WIP2 records -/

/-- Read an `n`-byte big-endian integer, failing on a short input. -/
def take (n : Nat) (bs : List Nat) : Option (Nat × List Nat) :=
  if n ≤ bs.length then some (ofBase 256 (bs.take n), bs.drop n) else none

theorem take_padded {n v : Nat} (h : v < 256 ^ n) (rest : List Nat) :
    take n (padded 256 n v ++ rest) = some (v, rest) := by
  have len := padded_length 256 n v
  rw [take, if_pos (by rw [List.length_append, len]; omega), List.take_left' len,
    List.drop_left' len, ofBase_padded n v h]

def Short (p : Piece) : Prop := p.pos < 2 ^ 24 ∧ p.len < 256

instance (p : Piece) : Decidable (Short p) := by unfold Short; infer_instance

/-- Four bytes when the pair fits, otherwise a zero marker and two 64-bit fields. -/
def record (p : Piece) : List Nat :=
  if Short p then padded 256 4 (p.pos * 256 + p.len)
  else padded 256 4 0 ++ (padded 256 8 p.pos ++ padded 256 8 p.len)

def records : List Piece → List Nat
  | [] => []
  | p :: ps => record p ++ records ps

/-- Read one record. A zero marker announces the wide form. -/
def readPair (bs : List Nat) : Option (Piece × List Nat) :=
  (take 4 bs).bind fun (v, rest) =>
    if v = 0 then
      (take 8 rest).bind fun (pos, rest) =>
        (take 8 rest).bind fun (len, rest) => some (⟨pos, len⟩, rest)
    else some (⟨v / 256, v % 256⟩, rest)

/-- Structural recursion on fuel. Each record has at least four bytes. -/
def readPairs : Nat → List Nat → Option (List Piece)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, b :: bs =>
    (readPair (b :: bs)).bind fun (p, rest) =>
      if p.pos = 0 ∨ p.len = 0 then none else (readPairs n rest).map (p :: ·)

/-- A piece that WIP2 can store. -/
def Storable (p : Piece) : Prop := 0 < p.pos ∧ 0 < p.len ∧ p.pos < 2 ^ 64 ∧ p.len < 2 ^ 64

theorem record_length (p : Piece) : 4 ≤ (record p).length := by
  unfold record
  split <;> simp only [List.length_append, padded_length] <;> omega

theorem take_short {p : Piece} (h : Short p) (rest : List Nat) :
    take 4 (padded 256 4 (p.pos * 256 + p.len) ++ rest) = some (p.pos * 256 + p.len, rest) := by
  refine take_padded ?_ rest
  have ⟨h1, h2⟩ := h
  have e : 256 ^ 4 = 2 ^ 24 * 256 := by decide
  rw [e]
  omega

theorem take_wide {v : Nat} (h : v < 2 ^ 64) (rest : List Nat) :
    take 8 (padded 256 8 v ++ rest) = some (v, rest) := by
  refine take_padded ?_ rest
  have e : 256 ^ 8 = 2 ^ 64 := by decide
  rw [e]
  exact h

theorem take_zero (rest : List Nat) : take 4 (padded 256 4 0 ++ rest) = some (0, rest) :=
  take_padded (Nat.pow_pos (by omega)) rest

theorem readPair_record (h : Storable p) (rest : List Nat) :
    readPair (record p ++ rest) = some (p, rest) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold record readPair
  by_cases s : Short p
  · have small := s.2
    have nz : p.pos * 256 + p.len ≠ 0 := by omega
    have q : (p.pos * 256 + p.len) / 256 = p.pos := by omega
    have r : (p.pos * 256 + p.len) % 256 = p.len := by omega
    rw [if_pos s, take_short s, Option.bind_some]
    simp only [if_neg nz, q, r]
  · rw [if_neg s, List.append_assoc, List.append_assoc, take_zero, Option.bind_some]
    simp only [if_true, take_wide h3, take_wide h4, Option.bind_some]

theorem readPairs_step (h : Storable p) (n : Nat) (rest : List Nat) :
    readPairs (n + 1) (record p ++ rest) = (readPairs n rest).map (p :: ·) := by
  have ok : ¬ (p.pos = 0 ∨ p.len = 0) := by have := h.1; have := h.2.1; omega
  have read := readPair_record h rest
  cases e : record p ++ rest with
  | nil =>
    have len := record_length p
    have := congrArg List.length e
    simp only [List.length_append, List.length_nil] at this
    omega
  | cons b bs =>
    rw [e] at read
    rw [readPairs, read, Option.bind_some]
    simp only [if_neg ok]

theorem records_roundtrip (ps : List Piece) (h : ∀ p ∈ ps, Storable p) (n : Nat)
    (enough : ps.length ≤ n) : readPairs n (records ps) = some ps := by
  induction ps generalizing n with
  | nil => cases n <;> rfl
  | cons p ps ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      rw [records, readPairs_step (h p (by simp)),
        ih (fun q hq => h q (by simp [hq])) n (by simpa using enough)]
      rfl

theorem records_length (ps : List Piece) : ps.length ≤ (records ps).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have := record_length p
    rw [records, List.length_append, List.length_cons]
    omega

/-! ### WIP2 files -/

def Bytes (bs : List Nat) : Prop := ∀ b ∈ bs, b < 256

/-- Any three lossless byte codecs, standing for zlib, bz2 and lzma. -/
structure Codecs where
  comp : Fin 3 → List Nat → List Nat
  decomp : Fin 3 → List Nat → Option (List Nat)
  lossless : ∀ i bs, Bytes bs → decomp i (comp i bs) = some bs
  bytes : ∀ i bs, Bytes bs → Bytes (comp i bs)

/-- Storing the bytes unchanged is a codec, so the assumptions are consistent. -/
def Codecs.stored : Codecs := ⟨fun _ bs => bs, fun _ bs => some bs, fun _ _ _ => rfl, fun _ _ h => h⟩

inductive Encoding where
  | digits | decimal | dense
  | packed (codec : Fin 3)
deriving DecidableEq

namespace Encoding

def id : Encoding → Nat
  | digits => 0
  | decimal => 1
  | dense => 2
  | packed i => 3 + i.val

def ofId : Nat → Option Encoding
  | 0 => some digits
  | 1 => some decimal
  | 2 => some dense
  | 3 => some (packed 0)
  | 4 => some (packed 1)
  | 5 => some (packed 2)
  | _ => none

theorem ofId_id (e : Encoding) : ofId e.id = some e := by
  cases e with
  | packed i => revert i; decide
  | _ => rfl

theorem id_lt (e : Encoding) : e.id < 256 := by
  cases e with
  | packed i => have := i.isLt; simp only [id]; omega
  | _ => decide

/-- Literal digit files hold ASCII codes 48 to 57. -/
def Accepts : Encoding → List Nat → Prop
  | digits, bs => ∀ b ∈ bs, 48 ≤ b ∧ b < 58
  | _, _ => True

def payload (C : Codecs) : Encoding → List Nat → List Nat
  | packed i, bs => C.comp i bs
  | _, bs => bs

def unpayload (C : Codecs) : Encoding → List Nat → Option (List Nat)
  | packed i, bs => C.decomp i bs
  | _, bs => some bs

def render : Encoding → List Nat → Digits
  | digits, bs => bs.map (· - 48)
  | decimal, bs => PiCover.decimal bs
  | _, bs => PiCover.dense bs

def unrender : Encoding → Nat → Digits → List Nat
  | digits, _, ds => ds.map (· + 48)
  | decimal, _, ds => unDecimal ds
  | _, size, ds => unDense size ds

/-- Digits needed for a payload of a given size, known before decoding. -/
def span : Encoding → Nat → Nat
  | digits, size => size
  | decimal, size => 3 * size
  | _, size => denseSize size

theorem render_length (e : Encoding) (bs : List Nat) : (e.render bs).length = e.span bs.length := by
  cases e with
  | digits => simp [render, span]
  | decimal =>
    simp only [render, span]
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [PiCover.decimal, List.length_cons, ih]; omega
  | dense => exact dense_length bs
  | packed i => exact dense_length bs

theorem payload_bytes (C : Codecs) (e : Encoding) {bs : List Nat} (bytes : Bytes bs) :
    Bytes (e.payload C bs) := by
  cases e with
  | packed i => exact C.bytes i bs bytes
  | _ => exact bytes

theorem unpayload_payload (C : Codecs) (e : Encoding) {bs : List Nat} (bytes : Bytes bs) :
    e.unpayload C (e.payload C bs) = some bs := by
  cases e with
  | packed i => exact C.lossless i bs bytes
  | _ => rfl

theorem render_digits (C : Codecs) (e : Encoding) {bs : List Nat} (bytes : Bytes bs)
    (accepts : e.Accepts bs) : ∀ d ∈ e.render (e.payload C bs), d < 10 := by
  cases e with
  | digits =>
    intro d hd
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
    have := accepts b hb
    omega
  | decimal => exact decimal_digits bs bytes
  | dense => exact dense_digits _
  | packed i => exact dense_digits _

theorem unrender_render (C : Codecs) (e : Encoding) {bs : List Nat} (bytes : Bytes bs)
    (accepts : e.Accepts bs) :
    e.unrender (e.payload C bs).length (e.render (e.payload C bs)) = e.payload C bs := by
  cases e with
  | digits =>
    simp only [unrender, render, payload, List.map_map]
    refine (List.map_congr_left (g := _root_.id) ?_).trans (List.map_id _)
    intro b hb
    have := accepts b hb
    simp only [Function.comp, _root_.id]
    omega
  | decimal => exact decimal_roundtrip bs
  | dense => exact dense_roundtrip bs bytes
  | packed i => exact dense_roundtrip _ (C.bytes i bs bytes)

end Encoding

/-- CRC-32 as in zlib: reflected polynomial, one bit at a time. -/
def crcBit (c : Nat) : Nat := if c % 2 = 1 then c / 2 ^^^ 0xEDB88320 else c / 2

def crcByte (c b : Nat) : Nat := (List.range 8).foldl (fun c _ => crcBit c) (c ^^^ b)

def crc32 (bs : List Nat) : Nat := bs.foldl crcByte 0xFFFFFFFF ^^^ 0xFFFFFFFF

theorem crcBit_lt {c : Nat} (h : c < 2 ^ 32) : crcBit c < 2 ^ 32 := by
  unfold crcBit
  split
  · exact Nat.xor_lt_two_pow (by omega) (by decide)
  · omega

theorem crcByte_lt {c b : Nat} (hc : c < 2 ^ 32) (hb : b < 256) : crcByte c b < 2 ^ 32 := by
  have all (l : List Nat) (c : Nat) (h : c < 2 ^ 32) :
      l.foldl (fun c _ => crcBit c) c < 2 ^ 32 := by
    induction l generalizing c with
    | nil => exact h
    | cons _ l ih => exact ih _ (crcBit_lt h)
  exact all _ _ (Nat.xor_lt_two_pow hc (by omega))

theorem crc32_lt (bs : List Nat) (bytes : Bytes bs) : crc32 bs < 2 ^ 32 := by
  have all (bs : List Nat) (bytes : Bytes bs) (c : Nat) (h : c < 2 ^ 32) :
      bs.foldl crcByte c < 2 ^ 32 := by
    induction bs generalizing c with
    | nil => exact h
    | cons b bs ih =>
      exact ih (fun a ha => bytes a (by simp [ha])) _ (crcByte_lt h (bytes b (by simp)))
  exact Nat.xor_lt_two_pow (all bs bytes _ (by decide)) (by decide)

/-- The bytes `WIP2` as a big-endian integer. -/
def magic : Nat := 0x57495032

/-- The 25-byte header and the records, in file order. -/
def wip2 (C : Codecs) (e : Encoding) (bs : List Nat)
    (ps : List Piece) : List Nat :=
  padded 256 4 magic ++ (padded 256 8 bs.length ++ (padded 256 4 (crc32 bs) ++
    (padded 256 1 e.id ++ (padded 256 8 (e.payload C bs).length ++ records ps))))

def pack (C : Codecs) (s : Digits) (e : Encoding) (bs : List Nat) :
    Option (List Nat) :=
  (solve s (e.render (e.payload C bs))).map (wip2 C e bs)

instance (s : Digits) (p : Piece) : Decidable (Valid s p) := by
  unfold Valid
  infer_instance

/-- Parse and check a map. The digit count is compared with the header before
decoding. Rendering the payload again rejects blocks whose value does not fit. -/
def unpack (C : Codecs) (s : Digits) (file : List Nat) :
    Option (List Nat) := do
  let (m, file) ← take 4 file
  let (length, file) ← take 8 file
  let (check, file) ← take 4 file
  let (code, file) ← take 1 file
  let (size, file) ← take 8 file
  let e ← Encoding.ofId code
  let ps ← readPairs file.length file
  let payload ← if (decode s ps).length = e.span size
    then some (e.unrender size (decode s ps)) else none
  let bs ← e.unpayload C payload
  if m = magic ∧ (∀ p ∈ ps, Valid s p) ∧ payload.length = size ∧ (∀ b ∈ payload, b < 256) ∧
      e.render payload = decode s ps ∧ bs.length = length ∧ crc32 bs = check
  then some bs else none

/-- Reading back any cover of the encoded file restores the file. -/
theorem unpack_wip2 (C : Codecs)
    {s : Digits} (source : s.length < 2 ^ 64) (e : Encoding) {bs : List Nat}
    (bytes : Bytes bs) (accepts : e.Accepts bs) (small : bs.length < 2 ^ 64)
    (small' : (e.payload C bs).length < 2 ^ 64) {ps : List Piece}
    (c : Covers s (e.render (e.payload C bs)) ps) :
    unpack C s (wip2 C e bs ps) = some bs := by
  have store : ∀ p ∈ ps, Storable p := by
    intro p hp
    have v := c.1 p hp
    unfold Valid at v
    unfold Storable
    omega
  have pairs := records_roundtrip ps store _ (records_length ps)
  have back := e.unrender_render C bytes accepts
  have crcs := crc32_lt bs bytes
  have ids := e.id_lt
  unfold unpack wip2
  rw [take_padded (by decide)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [take_padded (by omega)]
  simp only [Option.bind_some]
  rw [take_padded (by omega)]
  simp only [Option.bind_some]
  rw [take_padded (by omega)]
  simp only [Option.bind_some]
  rw [take_padded (by omega)]
  simp only [Option.bind_some, Encoding.ofId_id, pairs, c.2, e.render_length, if_true, back, e.unpayload_payload C bytes]
  exact if_pos ⟨trivial, c.1, trivial, e.payload_bytes C bytes, trivial, trivial, trivial⟩

/-- End to end. Any byte file can be packed against any source that begins
with 32 digits of π. The map has the fewest pairs for the chosen encoding,
and unpacking it returns the original file. -/
theorem wip2_file (C : Codecs)
    (extra : Digits) (source : (pi32 ++ extra).length < 2 ^ 64) (e : Encoding) {bs : List Nat}
    (bytes : Bytes bs) (accepts : e.Accepts bs) (small : bs.length < 2 ^ 64)
    (small' : (e.payload C bs).length < 2 ^ 64) :
    ∃ ps, pack C (pi32 ++ extra) e bs = some (wip2 C e bs ps) ∧
      Optimal (pi32 ++ extra) (e.render (e.payload C bs)) ps ∧
      unpack C (pi32 ++ extra) (wip2 C e bs ps) = some bs := by
  have available : ∀ d ∈ e.render (e.payload C bs), d ∈ pi32 ++ extra := fun d hd =>
    List.mem_append.mpr (.inl (pi32_all ⟨d, e.render_digits C bytes accepts d hd⟩))
  obtain ⟨ps, h, opt⟩ := solve_complete available
  exact ⟨ps, by rw [pack, h]; rfl, opt,
    unpack_wip2 C source e bytes accepts small small' opt.1⟩

end PiCover

open PiCover

-- The CRC-32 check value for the ASCII string 123456789.
#guard crc32 [49,50,51,52,53,54,55,56,57] == 0xCBF43926
-- Widths used by the Python implementation, and one block boundary.
#guard width 1 == 3
#guard width 256 == 617
#guard (dense (List.replicate 257 255)).length == 620
#guard unDense 257 (dense (List.replicate 257 255)) == List.replicate 257 255

#print axioms PiCover.dense_roundtrip
#print axioms PiCover.dense_length
#print axioms PiCover.digitCount_le
#print axioms PiCover.auto_correct
#print axioms PiCover.records_roundtrip
#print axioms PiCover.crc32_lt
#print axioms PiCover.unpack_wip2
#print axioms PiCover.wip2_file
