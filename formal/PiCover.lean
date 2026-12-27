import Std

/-!
Minimum-cardinality covers by substrings of a finite source. A digit is
represented by a natural number. No assumption about π or its distribution
is needed. Positions are one-based and lengths count individual digits.
-/
namespace PiCover

abbrev Digits := List Nat

structure Piece where
  pos : Nat
  len : Nat
deriving Repr, DecidableEq

def Valid (s : Digits) (p : Piece) : Prop :=
  0 < p.pos ∧ 0 < p.len ∧ p.pos - 1 + p.len ≤ s.length

def slice (s : Digits) (p : Piece) : Digits :=
  (s.drop (p.pos - 1)).take p.len

def decode (s : Digits) : List Piece → Digits
  | [] => []
  | p :: ps => slice s p ++ decode s ps

def Covers (s t : Digits) (ps : List Piece) : Prop :=
  (∀ p ∈ ps, Valid s p) ∧ decode s ps = t

variable {s t : Digits} {p : Piece} {ps : List Piece}

theorem slice_length (h : Valid s p) : (slice s p).length = p.len := by
  unfold Valid at h
  simp only [slice, List.length_take, List.length_drop]
  omega

theorem prepend (h : Valid s p) (rest : Covers s t ps) :
    Covers s (slice s p ++ t) (p :: ps) := by
  exact ⟨by simp only [List.forall_mem_cons]; exact ⟨h, rest.1⟩, by rw [decode, rest.2]⟩

/-- Cutting anywhere in a reconstruction leaves a cover with at most
the original number of pieces. A partial cut advances the source position. -/
theorem trim (s : Digits) (ps : List Piece) (legal : ∀ p ∈ ps, Valid s p) (k : Nat) :
    ∃ qs, Covers s ((decode s ps).drop k) qs ∧ qs.length ≤ ps.length := by
  induction ps generalizing k with
  | nil => exact ⟨[], by simp [Covers, decode]⟩
  | cons p ps ih =>
    have hp := legal p (by simp)
    have tail : ∀ q ∈ ps, Valid s q := fun q hq => legal q (by simp [hq])
    rw [decode, List.drop_append, slice_length hp]
    by_cases hk : p.len ≤ k
    · rw [List.drop_eq_nil_of_le (by rw [slice_length hp]; exact hk), List.nil_append]
      obtain ⟨qs, hc, hn⟩ := ih tail (k - p.len)
      exact ⟨qs, hc, Nat.le.step hn⟩
    · let r : Piece := ⟨p.pos + k, p.len - k⟩
      have hr : Valid s r := by
        unfold Valid at hp
        simp only [Valid, r]
        omega
      have eq : (slice s p).drop k = slice s r := by
        have offset : p.pos - 1 + k = p.pos + k - 1 := by
          unfold Valid at hp
          omega
        simp only [slice, List.drop_take, List.drop_drop, r, offset]
      rw [eq, Nat.sub_eq_zero_of_le (by omega : k ≤ p.len), List.drop_zero]
      exact ⟨r :: ps, prepend hr ⟨tail, rfl⟩, by simp⟩

def Matches (s t : Digits) (p : Piece) : Prop :=
  Valid s p ∧ slice s p = t.take p.len

instance (s t : Digits) (p : Piece) : Decidable (Matches s t p) := by
  unfold Matches Valid
  infer_instance

def Longest (s t : Digits) (p : Piece) : Prop :=
  Matches s t p ∧ ∀ q, Matches s t q → q.len ≤ p.len

theorem fits (h : Matches s t p) : p.len ≤ t.length := by
  have e := slice_length h.1
  rw [h.2, List.length_take] at e
  omega

theorem first_match {q : Piece} (c : Covers s t (q :: ps)) : Matches s t q := by
  have hq := c.1 q (by simp)
  refine ⟨hq, ?_⟩
  rw [← c.2, decode]
  simpa only [slice_length hq] using
    (List.take_left (l₁ := slice s q) (l₂ := decode s ps)).symm

/-- Exchange lemma. Dropping a longest prefix consumes at least one
piece of every competing cover, even if the two covers have different cuts. -/
theorem exchange (h : Longest s t p) (c : Covers s t ps) :
    ∃ qs, Covers s (t.drop p.len) qs ∧ qs.length < ps.length := by
  cases ps with
  | nil =>
    have e : t = [] := c.2.symm
    have f := fits h.1
    have pos := h.1.1.2.1
    simp [e] at f
    omega
  | cons q qs =>
    have hq := first_match c
    have le := h.2 q hq
    have legal : ∀ r ∈ qs, Valid s r := fun r hr => c.1 r (by simp [hr])
    rw [← c.2, decode, List.drop_append, List.drop_eq_nil_of_le
      (by rw [slice_length hq.1]; exact le), List.nil_append]
    obtain ⟨rs, hc, hn⟩ := trim s qs legal (p.len - (slice s q).length)
    exact ⟨rs, hc, Nat.lt_succ_of_le hn⟩

/- An executable specification of longest-prefix search. Try each positive
length in descending order, testing positions from left to right. -/
def atLength (s t : Digits) (n : Nat) : Option Nat :=
  (List.range (s.length + 1)).find? fun i => decide (Matches s t ⟨i, n⟩)

def search (s t : Digits) : Nat → Option Piece
  | 0 => none
  | n + 1 =>
    match atLength s t (n + 1) with
    | some i => some ⟨i, n + 1⟩
    | none => search s t n

theorem absent {n : Nat} (h : atLength s t n = none)
    (m : Matches s t p) : p.len ≠ n := by
  intro eq
  have hv := m.1
  unfold Valid at hv
  have hi : p.pos ∈ List.range (s.length + 1) := List.mem_range.mpr (by omega)
  apply List.find?_eq_none.mp h p.pos hi
  rw [decide_eq_true_eq, ← eq]
  exact m

theorem search_spec (s t : Digits) (n : Nat) :
    match search s t n with
    | some r => Matches s t r ∧ ∀ q, Matches s t q → q.len ≤ n → q.len ≤ r.len
    | none => ∀ q, Matches s t q → n < q.len := by
  induction n with
  | zero => exact fun _ m => m.1.2.1
  | succ n ih =>
    rw [search]
    cases e : atLength s t (n + 1) with
    | some i =>
      have hm : Matches s t ⟨i, n + 1⟩ :=
        by
          unfold atLength at e
          have hi := List.find?_some e
          exact of_decide_eq_true hi
      exact ⟨hm, fun _ _ le => le⟩
    | none =>
      cases a : search s t n with
      | none =>
        rw [a] at ih
        intro q m
        have gt : n < q.len := ih q m
        have ne := absent e m
        omega
      | some r =>
        rw [a] at ih
        refine ⟨ih.1, ?_⟩
        intro q m le
        have ne := absent e m
        exact ih.2 q m (by omega)

def longest (s t : Digits) := search s t t.length

theorem longest_ok (e : longest s t = some p) : Longest s t p := by
  have h := search_spec s t t.length
  unfold longest at e
  rw [e] at h
  exact ⟨h.1, fun q m => h.2 q m (fits m)⟩

theorem longest_none (e : longest s t = none) (m : Matches s t p) : False := by
  have h := search_spec s t t.length
  unfold longest at e
  rw [e] at h
  exact Nat.not_lt_of_ge (fits m) (h p m)

/-- Contract for any longest-prefix implementation. Ties can be broken
arbitrarily. The reference search above satisfies this contract. -/
def SearchSpec (s : Digits) (pick : Digits → Option Piece) : Prop :=
  ∀ t, match pick t with
       | none => ∀ q, Matches s t q → False
       | some r => Longest s t r

theorem search_correct (s : Digits) : SearchSpec s (longest s) := by
  intro t
  cases h : longest s t with
  | none => exact fun _ m => longest_none h m
  | some _ => exact longest_ok h

/-- Structural recursion on fuel makes termination explicit. The proof
below shows that one step per target digit is always enough. -/
def run (pick : Digits → Option Piece) : Nat → Digits → Option (List Piece)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, x :: xs =>
    match pick (x :: xs) with
    | none => none
    | some r => (run pick n ((x :: xs).drop r.len)).map (r :: ·)

def Optimal (s t : Digits) (ps : List Piece) : Prop :=
  Covers s t ps ∧ ∀ qs, Covers s t qs → ps.length ≤ qs.length

def Correct (s t : Digits) : Option (List Piece) → Prop
  | none => ∀ qs, ¬ Covers s t qs
  | some rs => Optimal s t rs

theorem optimal_step (h : Longest s t p) (tail : Optimal s (t.drop p.len) ps) :
    Optimal s t (p :: ps) := by
  constructor
  · have hc := prepend h.1.1 tail.1
    rw [h.1.2, List.take_append_drop] at hc
    exact hc
  · intro qs competitor
    obtain ⟨rs, hc, hn⟩ := exchange h competitor
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (tail.2 rs hc) hn)

theorem run_correct {pick : Digits → Option Piece} (spec : SearchSpec s pick)
    (n : Nat) (enough : t.length ≤ n) : Correct s t (run pick n t) := by
  induction n generalizing t with
  | zero =>
    cases t with
    | nil => simp [run, Correct, Optimal, Covers, decode]
    | cons => simp at enough
  | succ n ih =>
    cases t with
    | nil => simp [run, Correct, Optimal, Covers, decode]
    | cons x xs =>
      have ok := spec (x :: xs)
      rw [run]
      cases e : pick (x :: xs) with
      | none =>
        rw [e] at ok
        intro qs c
        cases qs with
        | nil => have bad := c.2; simp [decode] at bad
        | cons q qs => exact ok q (first_match c)
      | some r =>
        rw [e] at ok
        have h : Longest s (x :: xs) r := ok
        have shorter : ((x :: xs).drop r.len).length ≤ n := by
          have pos := h.1.1.2.1
          rw [List.length_drop]
          omega
        change Correct s (x :: xs) ((run pick n ((x :: xs).drop r.len)).map (r :: ·))
        have tail := ih shorter
        cases a : run pick n ((x :: xs).drop r.len) with
        | none =>
          rw [a] at tail
          intro qs c
          obtain ⟨rs, hc, _⟩ := exchange h c
          exact tail rs hc
        | some rs =>
          rw [a] at tail
          exact optimal_step h tail

def solve (s t : Digits) := run (longest s) t.length t

/-- A fully executable solver, with no assumed search oracle. -/
theorem solve_correct (s t : Digits) : Correct s t (solve s t) :=
  run_correct (search_correct s) t.length (Nat.le_refl _)

theorem solve_optimal (h : solve s t = some ps) : Optimal s t ps := by
  have ok := solve_correct s t
  rw [h] at ok
  exact ok

theorem solve_none_iff : solve s t = none ↔ ¬ ∃ qs, Covers s t qs := by
  constructor
  · intro h c
    obtain ⟨qs, hc⟩ := c
    have ok := solve_correct s t
    rw [h] at ok
    exact ok qs hc
  · intro impossible
    cases e : solve s t with
    | none => rfl
    | some rs => exact False.elim (impossible ⟨rs, (solve_optimal e).1⟩)

/-- A one-digit fallback is enough to establish existence. -/
theorem cover_exists (available : ∀ d ∈ t, d ∈ s) : ∃ qs, Covers s t qs := by
  induction t with
  | nil => exact ⟨[], by simp [Covers, decode]⟩
  | cons d ds ih =>
    obtain ⟨qs, hqs⟩ := ih (fun a ha => available a (by simp [ha]))
    obtain ⟨before, after, he⟩ := List.append_of_mem (available d (by simp))
    let q : Piece := ⟨before.length + 1, 1⟩
    have valid : Valid s q := by
      rw [he]
      simp [Valid, q]
    have one : slice s q = [d] := by
      rw [he]
      simp [slice, q]
    have c := prepend valid hqs
    rw [one] at c
    exact ⟨q :: qs, c⟩

theorem solve_complete (available : ∀ d ∈ t, d ∈ s) :
    ∃ qs, solve s t = some qs ∧ Optimal s t qs := by
  cases e : solve s t with
  | none => exact False.elim ((solve_none_iff.mp e) (cover_exists available))
  | some rs => exact ⟨rs, rfl, solve_optimal e⟩

/- The project's decimal encoding, with bytes represented by bounded naturals.
Digits can be split between slices even inside a three-digit code. -/
def decimal : List Nat → Digits
  | [] => []
  | b :: bs => b / 100 :: b / 10 % 10 :: b % 10 :: decimal bs

def unDecimal : Digits → List Nat
  | a :: b :: c :: rest => (100 * a + 10 * b + c) :: unDecimal rest
  | _ => []

theorem decimal_roundtrip (bs : List Nat) : unDecimal (decimal bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [decimal, unDecimal, ih]
    congr 1
    omega

theorem decimal_digits (bs : List Nat) (bytes : ∀ b ∈ bs, b < 256) :
    ∀ d ∈ decimal bs, d < 10 := by
  induction bs with
  | nil => simp [decimal]
  | cons b bs ih =>
    have hb := bytes b (by simp)
    have tail := ih (fun a ha => bytes a (by simp [ha]))
    simp only [decimal, List.mem_cons]
    intro d hd
    rcases hd with rfl | rfl | rfl | h
    · omega
    · omega
    · omega
    · exact tail d h

/-- Literal fractional digits, checked against the beginning of pi.txt.
The theorem below permits any continuation of this finite prefix. -/
def pi32 : Digits :=
  [1,4,1,5,9,2,6,5,3,5,8,9,7,9,3,2,3,8,4,6,2,6,4,3,3,8,3,2,7,9,5,0]

theorem pi32_all : ∀ d : Fin 10, d.val ∈ pi32 := by decide

/-- Every byte file admits a minimum-pair reconstruction in decimal mode.
The quantifier over alternatives includes overlapping and reused slices. -/
theorem decimal_file (extra bs : List Nat) (bytes : ∀ b ∈ bs, b < 256) :
    let source := pi32 ++ extra
    ∃ qs, solve source (decimal bs) = some qs ∧
      Optimal source (decimal bs) qs ∧ unDecimal (decode source qs) = bs := by
  have available : ∀ d ∈ decimal bs, d ∈ pi32 ++ extra := by
    intro d hd
    exact List.mem_append.mpr (.inl (pi32_all ⟨d, decimal_digits bs bytes d hd⟩))
  obtain ⟨qs, e, opt⟩ := solve_complete available
  exact ⟨qs, e, opt, by rw [opt.1.2, decimal_roundtrip]⟩

end PiCover

open PiCover

-- Empty, impossible, and overlapping covers, checked by kernel reduction.
example : solve [] [] = some [] := by decide
example : solve [1,4,1] [1,5] = none := by decide
example : solve [1,4,1,5] [1,4,1,4,1,5] = some [⟨1,3⟩, ⟨2,3⟩] := by decide

#print axioms PiCover.run_correct
#print axioms PiCover.solve_correct
#print axioms PiCover.solve_none_iff
#print axioms PiCover.decimal_file
