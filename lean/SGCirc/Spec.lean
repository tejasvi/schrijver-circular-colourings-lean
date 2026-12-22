import SGCrit.Spec
import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Relation

/-!
# Odd-chromatic Schrijver graphs: circular colourings (statements)

Statements for Section 5 ("Odd-chromatic Schrijver graphs") of the paper "Circular chromatic numbers of some
small iterated Mycielskians and Schrijver graphs" (version 2). The proofs are in `SGCirc.Delta`, `SGCirc.PQ` and
`SGCirc.Main`.

Not formalized: the equality `χ_c(SG(9,3)) = 9/2`, which needs the refutation of `(22,5)`-colourings of `SG(9,3)`,
certified in the paper by a DRAT proof; the clauses for `k ≤ 2` in Theorems 5.3 and 5.4 (they rest on `K_5`, `K_7`
and a result of Lih and Liu); the "only if" direction of Lemma 5.2; and Conjecture 5.6.

`SGCrit/Spec.lean` and `SGCrit/Basic.lean` are reproduced unchanged from the Lean formalization of the note "Edges
at regular vertices of Schrijver graphs are critical". This package uses only `SG`, `SGVert`, `CycIndep`, `cycSucc`,
`premise_LS` and two `cycSucc` lemmas from them. The statements `stmt_colouring` and `stmt_critical`, and the module
`SGCrit.Main` mentioned there, belong to that formalization and are not part of this package.

Schrijver graphs and the named input `premise_LS` are those of `SGCrit.Spec`. The vertices of `SG(n,k)` are the
independent `k`-subsets of the cycle `C_n` on `Fin n = {0, …, n-1}`, and two vertices are adjacent when they are
disjoint. The paper represents `Z_n` by `1, …, n`; here every element is shifted down by one.
-/

namespace SGCirc

open SGCrit

/-- The circular distance `|a - b|_p` of `a, b ∈ {0, …, p-1}` in `Z_p`. -/
def circDist (p a b : ℕ) : ℕ := min ((a + p - b) % p) ((b + p - a) % p)

/-- `c` is a `(p,q)`-colouring of `G`: `q ≤ |c(u) - c(v)|_p` for every edge `uv`. -/
def IsCircColouring {V : Type*} (G : SimpleGraph V) (p q : ℕ) (c : V → Fin p) : Prop :=
  ∀ u v, G.Adj u v → q ≤ circDist p (c u) (c v)

/-- `G` has a `(p,q)`-colouring. -/
def CircColourable {V : Type*} (G : SimpleGraph V) (p q : ℕ) : Prop :=
  ∃ c : V → Fin p, IsCircColouring G p q c

/-- The circular chromatic number: `χ_c(G)` is the infimum of `p/q` over the `(p,q)`-colourings of `G` with
`p ≥ 2q ≥ 2`. For a finite graph with at least one edge this set is nonempty and this is the usual `χ_c`. (A graph
with no `(p,q)`-colouring at all would get `sInf ∅ = 0`, and an edgeless graph gets `2`; no statement below
concerns such graphs.) -/
noncomputable def circChromaticNumber {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ p q : ℕ, 1 ≤ q ∧ 2 * q ≤ p ∧ CircColourable G p q ∧ r = (p : ℝ) / q}

/-- The digraph `D_c` of a `(p,q)`-colouring `c`: an arc `u → v` for every edge `uv` with `c(v) = c(u) + q` in
`Z_p`. -/
def tightArc {V : Type*} (G : SimpleGraph V) (p q : ℕ) (c : V → Fin p) (u v : V) : Prop :=
  G.Adj u v ∧ (c v).val = ((c u).val + q) % p

/-- `D_c` is acyclic: no vertex reaches itself along a nonempty directed path. -/
def TightAcyclic {V : Type*} (G : SimpleGraph V) (p q : ℕ) (c : V → Fin p) : Prop :=
  ∀ v, ¬ Relation.TransGen (tightArc G p q c) v v

/-- Lemma 5.1 (Almási and Simonyi). For `k ≥ 2` and `n ≥ 2k`, the map `δ : S ↦ S \ {max S}` is a homomorphism
`SG(n,k) → SG(n-2,k-1)`. It is stated here with `n + 2` and `k + 1` in place of `n` and `k`: `δ U` is the vertex
of `SG(n,k)` whose image in `Fin (n+2)` is `U` without its largest element. -/
def stmt_delta : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → ∃ δ : SGVert (n + 2) (k + 1) → SGVert n k,
    (∀ (U : SGVert (n + 2) (k + 1)) (hU : U.1.Nonempty),
      (δ U).1.map (Fin.castLEEmb (Nat.le_add_right n 2)) = U.1.erase (U.1.max' hU)) ∧
    (∀ U W, (SG (n + 2) (k + 1)).Adj U W → (SG n k).Adj (δ U) (δ W))

/-- Lemma 5.1, consequence: for fixed `t ≥ 2`, `χ_c(SG(2k+t-2, k))` is non-increasing in `k ≥ 1`. -/
def stmt_delta_mono : Prop :=
  ∀ t k : ℕ, 2 ≤ t → 1 ≤ k →
    circChromaticNumber (SG (2 * (k + 1) + t - 2) (k + 1)) ≤ circChromaticNumber (SG (2 * k + t - 2) k)

/-- Lemma 5.2, "if" direction (the direction used in the paper): if `G` is finite with at least one edge,
`p ≥ 2q ≥ 2`, and `G` has a `(p,q)`-colouring `c` with `D_c` acyclic, then `χ_c(G) < p/q`. -/
def stmt_pq_if : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (p q : ℕ), (∃ u v, G.Adj u v) → 1 ≤ q → 2 * q ≤ p →
    ∀ c : V → Fin p, IsCircColouring G p q c → TightAcyclic G p q c → circChromaticNumber G < (p : ℝ) / q

/-- Table 2 and Theorem 5.3, upper bounds: `SG(9,3)` has a `(9,2)`-colouring, so `χ_c(SG(9,3)) ≤ 9/2`, and
`χ_c(SG(2k+3,k)) ≤ 9/2 < 5` for every `k ≥ 3`. -/
def stmt_thm53_upper : Prop :=
  CircColourable (SG 9 3) 9 2 ∧ circChromaticNumber (SG 9 3) ≤ 9 / 2 ∧
    ∀ k : ℕ, 3 ≤ k → circChromaticNumber (SG (2 * k + 3) k) ≤ 9 / 2

/-- Theorem 5.4, upper bounds: `SG(13,4)` has a `(13,2)`-colouring, so `χ_c(SG(13,4)) ≤ 13/2`, and
`χ_c(SG(2k+5,k)) ≤ 13/2 < 7` for every `k ≥ 4`. -/
def stmt_thm54_upper : Prop :=
  CircColourable (SG 13 4) 13 2 ∧ circChromaticNumber (SG 13 4) ≤ 13 / 2 ∧
    ∀ k : ℕ, 4 ≤ k → circChromaticNumber (SG (2 * k + 5) k) ≤ 13 / 2

/-- The bounds after Theorem 5.4: `SG(11,4)` has a `(13,3)`-colouring, and `SG(13,5)` has a `(38,9)`-colouring
whose digraph `D_c` is acyclic. Hence `χ_c(SG(11,4)) ≤ 13/3` and `χ_c(SG(13,5)) < 38/9`, and `χ_c(SG(2k+3,k)) ≤ 13/3`
for `k ≥ 4` and `χ_c(SG(2k+3,k)) < 38/9` for `k ≥ 5`. -/
def stmt_after_thm54 : Prop :=
  CircColourable (SG 11 4) 13 3 ∧
    (∃ c : SGVert 13 5 → Fin 38, IsCircColouring (SG 13 5) 38 9 c ∧ TightAcyclic (SG 13 5) 38 9 c) ∧
    circChromaticNumber (SG 11 4) ≤ 13 / 3 ∧ circChromaticNumber (SG 13 5) < 38 / 9 ∧
    (∀ k : ℕ, 4 ≤ k → circChromaticNumber (SG (2 * k + 3) k) ≤ 13 / 3) ∧
    (∀ k : ℕ, 5 ≤ k → circChromaticNumber (SG (2 * k + 3) k) < 38 / 9)

/-- `χ_c(G) = χ(G)`. -/
def CircEqChrom {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, G.chromaticNumber = m ∧ circChromaticNumber G = m

/-- `n₀` is a threshold for `k`: `χ_c(SG(n,k)) = χ(SG(n,k))` for every `n ≥ n₀`. The paper's `n(k)` is the least
threshold. Thresholds exist by a theorem of Hajiabolhassan and Zhu, which is not formalized here. -/
def IsThreshold (k n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → CircEqChrom (SG n k)

/-- Corollary 5.5, relative to the named input `premise_LS` (`χ(SG(n,k)) ≥ n - 2k + 2`): `n(k) ≥ 2k+4` for all
`k ≥ 3`, and `n(k) ≥ 2k+6` for all `k ≥ 4`; that is, every threshold `n₀` satisfies these bounds. -/
def stmt_cor55 : Prop :=
  (∀ k : ℕ, 3 ≤ k → premise_LS (2 * k + 3) k → ∀ n₀, IsThreshold k n₀ → 2 * k + 4 ≤ n₀) ∧
    (∀ k : ℕ, 4 ≤ k → premise_LS (2 * k + 5) k → ∀ n₀, IsThreshold k n₀ → 2 * k + 6 ≤ n₀)

end SGCirc
