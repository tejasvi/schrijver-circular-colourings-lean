import SGCirc.Circ
import Mathlib.Combinatorics.Colex

/-!
# A checker for colourings of Schrijver graphs given by tables

A vertex `S` of `SG(n,k)` is encoded by its bitmask `maskOf S = ∑_{i ∈ S} 2^i`. A table is a list of pairs
(bitmask, colour).
* `coverOK n k table`: every bitmask `m < 2^n` of an independent `k`-set of `C_n` occurs in the table.
* `pairsOK p q table`: any two entries with disjoint bitmasks have colours at circular distance at least `q`.
* `arcsOK p q table ranks`: along every arc of `D_c` between table entries the rank increases.

`circColourable_of_check` and `acyclic_of_check` turn successful checks into a `(p,q)`-colouring of `SG(n,k)` and
the acyclicity of its digraph `D_c`. The checks are evaluated by the kernel in `SGCirc.Colourings`.
-/

namespace SGCirc

open SGCrit

/-- The bitmask `∑_{i ∈ S} 2^i` of `S ⊆ Fin n`. -/
def maskOf {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ i ∈ S.map Fin.valEmbedding, 2 ^ i

theorem testBit_maskOf {n : ℕ} (S : Finset (Fin n)) (j : ℕ) :
    (maskOf S).testBit j = true ↔ ∃ i ∈ S, i.val = j := by
  unfold maskOf
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow, Finset.mem_map]
  exact Iff.rfl

theorem maskOf_lt {n : ℕ} (S : Finset (Fin n)) : maskOf S < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra h
  have h' : (maskOf S).testBit i = true := by simpa using h
  obtain ⟨x, -, hx⟩ := (testBit_maskOf S i).mp h'
  have := x.isLt
  omega

theorem maskOf_and_eq_zero {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    maskOf S &&& maskOf T = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hs : (maskOf S).testBit j = true
  · by_cases ht : (maskOf T).testBit j = true
    · exfalso
      obtain ⟨x, hx, hxj⟩ := (testBit_maskOf S j).mp hs
      obtain ⟨y, hy, hyj⟩ := (testBit_maskOf T j).mp ht
      have hxy : x = y := Fin.ext (hxj.trans hyj.symm)
      exact Finset.disjoint_left.mp h hx (hxy ▸ hy)
    · simp [hs, ht]
  · simp [hs]

/-- The number of `i < n` such that bit `i` of `m` is set. -/
def popcountN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => popcountN n m + (if m.testBit n then 1 else 0)

theorem popcountN_eq (n m : ℕ) :
    popcountN n m = ((Finset.range n).filter (fun i => m.testBit i = true)).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [popcountN, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem]
      simp
    · rfl

theorem filter_testBit_maskOf {n : ℕ} (S : Finset (Fin n)) :
    (Finset.range n).filter (fun i => (maskOf S).testBit i = true) = S.map Fin.valEmbedding := by
  ext j
  rw [Finset.mem_filter, Finset.mem_range, testBit_maskOf, Finset.mem_map]
  constructor
  · rintro ⟨-, x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.isLt, x, hx, rfl⟩

/-- Cyclic rotation of an `n`-bit mask by one position. -/
def rotl (n m : ℕ) : ℕ := ((m <<< 1) ||| (m >>> (n - 1))) &&& (2 ^ n - 1)

/-- An independent set of `C_n` has no bit in common with its rotation. -/
theorem maskOf_and_rotl {n : ℕ} {S : Finset (Fin n)} (hS : CycIndep S) :
    maskOf S &&& rotl n (maskOf S) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  unfold rotl
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases hj : (maskOf S).testBit j = true
  · obtain ⟨x, hx, hxj⟩ := (testBit_maskOf S j).mp hj
    have hxn := x.isLt
    have h1 : (decide (j ≥ 1) && (maskOf S).testBit (j - 1)) = false := by
      by_contra hc
      simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hj1, hb⟩ := hc
      obtain ⟨y, hy, hyj⟩ := (testBit_maskOf S (j - 1)).mp hb
      have hsy : (cycSucc y).val = y.val + 1 := cycSucc_val_of_lt (by omega)
      have heq : cycSucc y = x := by
        apply Fin.ext
        omega
      exact hS y hy (heq ▸ hx)
    have h2 : (maskOf S).testBit (n - 1 + j) = false := by
      by_contra hc
      have hc' : (maskOf S).testBit (n - 1 + j) = true := by simpa using hc
      obtain ⟨z, hz, hzj⟩ := (testBit_maskOf S (n - 1 + j)).mp hc'
      have hzn := z.isLt
      have hsz : (cycSucc z).val = 0 := cycSucc_val_of_eq (by omega)
      have heq : cycSucc z = x := by
        apply Fin.ext
        omega
      exact hS z hz (heq ▸ hx)
    rw [hj, h1, h2]
    simp
  · simp [hj]

/-- `m` is the bitmask of an independent `k`-set of `C_n` (assuming `m < 2^n`). Only the direction used for
soundness is proved (`validMask_maskOf`: every vertex passes). -/
def validMask (n k m : ℕ) : Bool := popcountN n m == k && (m &&& rotl n m == 0)

theorem validMask_maskOf {n k : ℕ} {S : Finset (Fin n)} (hk : S.card = k) (hS : CycIndep S) :
    validMask n k (maskOf S) = true := by
  unfold validMask
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, popcountN_eq, filter_testBit_maskOf, Finset.card_map, hk]
  exact ⟨rfl, maskOf_and_rotl hS⟩

/-- The entry of `m` in a table (`0` if `m` does not occur). -/
def lookup (table : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
  match table.find? (fun e => e.1 == m) with
  | some e => e.2
  | none => 0

theorem lookup_spec {table : List (ℕ × ℕ)} {m : ℕ} (h : ∃ e ∈ table, e.1 = m) :
    ∃ e ∈ table, e.1 = m ∧ lookup table m = e.2 := by
  unfold lookup
  cases hf : table.find? (fun e => e.1 == m) with
  | none =>
    exfalso
    obtain ⟨e, he, hem⟩ := h
    rw [List.find?_eq_none] at hf
    exact hf e he (by simp [hem])
  | some e =>
    exact ⟨e, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, rfl⟩

/-- Every bitmask `m < 2^n` of an independent `k`-set of `C_n` occurs in the table. -/
def coverOK (n k : ℕ) (table : List (ℕ × ℕ)) : Bool :=
  (List.range (2 ^ n)).all fun m => !validMask n k m || table.any fun e => e.1 == m

/-- Any two entries with disjoint bitmasks have colours at circular distance at least `q`. -/
def pairsOK (p q : ℕ) (table : List (ℕ × ℕ)) : Bool :=
  table.all fun e₁ => table.all fun e₂ =>
    (e₁.1 &&& e₂.1 != 0) || decide (q ≤ circDist p (e₁.2 % p) (e₂.2 % p))

/-- Along every arc of `D_c` between table entries the rank (looked up in `ranks`) increases. -/
def arcsOK (p q : ℕ) (table ranks : List (ℕ × ℕ)) : Bool :=
  table.all fun e₁ => table.all fun e₂ =>
    (e₁.1 &&& e₂.1 != 0) || (e₂.2 % p != (e₁.2 % p + q) % p) ||
      decide (lookup ranks e₁.1 < lookup ranks e₂.1)

theorem mem_table_of_cover {n k : ℕ} {table : List (ℕ × ℕ)} (h : coverOK n k table = true)
    (U : SGVert n k) : ∃ e ∈ table, e.1 = maskOf U.1 := by
  unfold coverOK at h
  rw [List.all_eq_true] at h
  have hm := h (maskOf U.1) (List.mem_range.mpr (maskOf_lt U.1))
  rw [validMask_maskOf U.2.1 U.2.2] at hm
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hm
  exact hm

/-- The colouring given by a table: `U ↦ (colour of maskOf U) mod p`. -/
def tableColouring {n k : ℕ} (p : ℕ) (hp : 0 < p) (table : List (ℕ × ℕ)) : SGVert n k → Fin p :=
  fun U => ⟨lookup table (maskOf U.1) % p, Nat.mod_lt _ hp⟩

/-- Successful checks give a `(p,q)`-colouring of `SG(n,k)`. -/
theorem isCircColouring_of_check {n k p q : ℕ} (hp : 0 < p) {table : List (ℕ × ℕ)}
    (h1 : pairsOK p q table = true) (h2 : coverOK n k table = true) :
    IsCircColouring (SG n k) p q (tableColouring p hp table) := by
  intro U W hUW
  obtain ⟨eU, heU, heU1, hlU⟩ := lookup_spec (mem_table_of_cover h2 U)
  obtain ⟨eW, heW, heW1, hlW⟩ := lookup_spec (mem_table_of_cover h2 W)
  unfold pairsOK at h1
  rw [List.all_eq_true] at h1
  have h3 := h1 eU heU
  rw [List.all_eq_true] at h3
  have h4 := h3 eW heW
  have hdis : eU.1 &&& eW.1 = 0 := by
    rw [heU1, heW1]
    exact maskOf_and_eq_zero hUW.2
  rw [hdis] at h4
  simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at h4
  show q ≤ circDist p (lookup table (maskOf U.1) % p) (lookup table (maskOf W.1) % p)
  rw [hlU, hlW]
  exact h4

theorem circColourable_of_check {n k p q : ℕ} (hp : 0 < p) {table : List (ℕ × ℕ)}
    (h1 : pairsOK p q table = true) (h2 : coverOK n k table = true) : CircColourable (SG n k) p q :=
  ⟨_, isCircColouring_of_check hp h1 h2⟩

/-- Successful checks give the acyclicity of `D_c` for the table colouring. -/
theorem acyclic_of_check {n k p q : ℕ} (hp : 0 < p) {table ranks : List (ℕ × ℕ)}
    (h2 : coverOK n k table = true) (h3 : arcsOK p q table ranks = true) :
    TightAcyclic (SG n k) p q (tableColouring p hp table) := by
  have harc : ∀ U W, tightArc (SG n k) p q (tableColouring p hp table) U W →
      lookup ranks (maskOf U.1) < lookup ranks (maskOf W.1) := by
    rintro U W ⟨hUW, hc⟩
    obtain ⟨eU, heU, heU1, hlU⟩ := lookup_spec (mem_table_of_cover h2 U)
    obtain ⟨eW, heW, heW1, hlW⟩ := lookup_spec (mem_table_of_cover h2 W)
    unfold arcsOK at h3
    rw [List.all_eq_true] at h3
    have h4 := h3 eU heU
    rw [List.all_eq_true] at h4
    have h5 := h4 eW heW
    have hdis : eU.1 &&& eW.1 = 0 := by
      rw [heU1, heW1]
      exact maskOf_and_eq_zero hUW.2
    have hc' : lookup table (maskOf W.1) % p = (lookup table (maskOf U.1) % p + q) % p := hc
    rw [hlU, hlW] at hc'
    rw [hdis, hc'] at h5
    simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at h5
    rw [← heU1, ← heW1]
    exact h5
  have key : ∀ a b, Relation.TransGen (tightArc (SG n k) p q (tableColouring p hp table)) a b →
      lookup ranks (maskOf a.1) < lookup ranks (maskOf b.1) := by
    intro a b hab
    induction hab with
    | single h => exact harc _ _ h
    | tail _ h ih => exact lt_trans ih (harc _ _ h)
  intro v hv
  exact lt_irrefl _ (key v v hv)

end SGCirc
