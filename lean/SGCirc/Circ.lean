import SGCirc.Spec
import SGCrit.Basic

/-!
# Circular colourings: basic facts

* `le_circDist_iff`: `q ≤ |a - b|_p` if and only if `a - b` has distance at least `q` from every multiple of `p`.
* Homomorphisms pull back `(p,q)`-colourings (`CircColourable.of_hom`), so `χ_c` does not increase along
  homomorphisms of finite graphs (`circChromaticNumber_le_of_hom`).
* A `(p,q)`-colouring with `p ≥ 2q ≥ 2` bounds `χ_c` by `p/q` (`circChromaticNumber_le`).
-/

namespace SGCirc

open SGCrit

/-- The circular distance is symmetric. -/
theorem circDist_comm (p a b : ℕ) : circDist p a b = circDist p b a := by
  unfold circDist
  exact min_comm _ _

/-- For `b ≤ a < p`: `q ≤ |a - b|_p` iff `q ≤ |(a - b) - j p|` for every integer `j`. -/
theorem le_circDist_iff_of_le {p a b q : ℕ} (hp : 0 < p) (ha : a < p) (hba : b ≤ a) :
    q ≤ circDist p a b ↔ ∀ j : ℤ, (q : ℤ) ≤ |(a : ℤ) - b - j * p| := by
  have h1 : (a + p - b) % p = a - b := by
    rw [show a + p - b = (a - b) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (b + p - a) % p = if a = b then 0 else p - (a - b) := by
    split_ifs with h
    · subst h
      rw [show a + p - a = p by omega, Nat.mod_self]
    · rw [show b + p - a = p - (a - b) by omega, Nat.mod_eq_of_lt (by omega)]
  unfold circDist
  rw [h1, h2]
  constructor
  · intro hq j
    by_cases hab : a = b
    · subst hab
      have hq0 : q = 0 := by simpa using hq
      subst hq0
      rw [Nat.cast_zero]
      exact abs_nonneg _
    · rw [ite_eq_right hab] at hq
      have hq1 : q ≤ a - b := le_trans hq (min_le_left _ _)
      have hq2 : q ≤ p - (a - b) := le_trans hq (min_le_right _ _)
      rcases le_or_gt j 0 with hj | hj
      · have hjp : (j : ℤ) * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hj (by positivity)
        have hx : (0 : ℤ) ≤ (a : ℤ) - b - j * p := by omega
        rw [abs_of_nonneg hx]
        omega
      · have hjp : (1 : ℤ) * p ≤ j * p := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        have hx : (a : ℤ) - b - j * p < 0 := by omega
        rw [abs_of_neg hx]
        omega
  · intro h
    have e0 := h 0
    have e1 := h 1
    simp only [zero_mul, sub_zero, one_mul] at e0 e1
    have hx0 : (0 : ℤ) ≤ (a : ℤ) - b := by omega
    have hx1 : (a : ℤ) - b - p ≤ 0 := by omega
    rw [abs_of_nonneg hx0] at e0
    rw [abs_of_nonpos hx1] at e1
    split_ifs with hab
    · subst hab
      omega
    · apply le_min <;> omega

/-- `q ≤ |a - b|_p` iff `a - b` has distance at least `q` from every multiple of `p`. -/
theorem le_circDist_iff {p a b q : ℕ} (hp : 0 < p) (ha : a < p) (hb : b < p) :
    q ≤ circDist p a b ↔ ∀ j : ℤ, (q : ℤ) ≤ |(a : ℤ) - b - j * p| := by
  rcases le_total b a with hba | hab
  · exact le_circDist_iff_of_le hp ha hba
  · rw [circDist_comm, le_circDist_iff_of_le hp hb hab]
    constructor
    · intro h j
      have := h (-j)
      rw [show (b : ℤ) - a - -j * p = -((a : ℤ) - b - j * p) by ring, abs_neg] at this
      exact this
    · intro h j
      have := h (-j)
      rw [show (a : ℤ) - b - -j * p = -((b : ℤ) - a - j * p) by ring, abs_neg] at this
      exact this

/-- Distinct colours have circular distance at least `1`. -/
theorem one_le_circDist {p a b : ℕ} (ha : a < p) (hb : b < p) (hab : a ≠ b) : 1 ≤ circDist p a b := by
  have hp : 0 < p := by omega
  rw [le_circDist_iff hp ha hb]
  intro j
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have h1 : (1 : ℤ) * p ≤ (-j) * p := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hneg : -j * (p : ℤ) = -(j * p) := by ring
    rw [hneg] at h1
    have hx : (0 : ℤ) < (a : ℤ) - b - j * p := by omega
    rw [abs_of_pos hx]
    omega
  · subst hj
    simp only [zero_mul, sub_zero]
    rcases lt_or_gt_of_ne hab with h | h
    · have hx : (a : ℤ) - b < 0 := by omega
      rw [abs_of_neg hx]
      omega
    · have hx : (0 : ℤ) < (a : ℤ) - b := by omega
      rw [abs_of_pos hx]
      omega
  · have h1 : (1 : ℤ) * p ≤ j * p := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hx : (a : ℤ) - b - j * p < 0 := by omega
    rw [abs_of_neg hx]
    omega

/-- Homomorphisms pull back `(p,q)`-colourings. -/
theorem CircColourable.of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) {p q : ℕ} (h : CircColourable H p q) :
    CircColourable G p q := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c ∘ f, fun u v huv => hc _ _ (hf u v huv)⟩

/-- Every finite graph has a `(2N+2, 1)`-colouring, `N` its number of vertices (colour the vertices injectively). -/
theorem circColourable_of_fintype {V : Type*} [Fintype V] (G : SimpleGraph V) :
    CircColourable G (2 * Fintype.card V + 2) 1 := by
  classical
  refine ⟨fun v => ⟨(Fintype.equivFin V v).val, by have := (Fintype.equivFin V v).isLt; omega⟩,
    fun u v huv => ?_⟩
  have hne : u ≠ v := G.ne_of_adj huv
  have h1 := (Fintype.equivFin V u).isLt
  have h2 := (Fintype.equivFin V v).isLt
  show 1 ≤ circDist _ (Fintype.equivFin V u).val (Fintype.equivFin V v).val
  refine one_le_circDist (by omega) (by omega) ?_
  intro h
  exact hne ((Fintype.equivFin V).injective (Fin.ext h))

/-- The set whose infimum is `χ_c(G)`. -/
def circSet {V : Type*} (G : SimpleGraph V) : Set ℝ :=
  {r : ℝ | ∃ p q : ℕ, 1 ≤ q ∧ 2 * q ≤ p ∧ CircColourable G p q ∧ r = (p : ℝ) / q}

theorem circChromaticNumber_eq {V : Type*} (G : SimpleGraph V) : circChromaticNumber G = sInf (circSet G) :=
  rfl

theorem circSet_bddBelow {V : Type*} (G : SimpleGraph V) : BddBelow (circSet G) := by
  refine ⟨0, fun r hr => ?_⟩
  obtain ⟨p, q, -, -, -, rfl⟩ := hr
  positivity

theorem circSet_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) : (circSet G).Nonempty :=
  ⟨_, 2 * Fintype.card V + 2, 1, le_refl _, by omega, circColourable_of_fintype G, rfl⟩

/-- A `(p,q)`-colouring with `p ≥ 2q ≥ 2` gives `χ_c(G) ≤ p/q`. -/
theorem circChromaticNumber_le {V : Type*} {G : SimpleGraph V} {p q : ℕ} (hq : 1 ≤ q) (hpq : 2 * q ≤ p)
    (h : CircColourable G p q) : circChromaticNumber G ≤ (p : ℝ) / q := by
  rw [circChromaticNumber_eq]
  exact csInf_le (circSet_bddBelow G) ⟨p, q, hq, hpq, h, rfl⟩

/-- `χ_c` does not increase along homomorphisms of finite graphs. -/
theorem circChromaticNumber_le_of_hom {V W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) :
    circChromaticNumber G ≤ circChromaticNumber H := by
  rw [circChromaticNumber_eq, circChromaticNumber_eq]
  refine csInf_le_csInf (circSet_bddBelow G) (circSet_nonempty H) ?_
  rintro r ⟨p, q, hq, hpq, hc, rfl⟩
  exact ⟨p, q, hq, hpq, hc.of_hom f hf, rfl⟩

end SGCirc
