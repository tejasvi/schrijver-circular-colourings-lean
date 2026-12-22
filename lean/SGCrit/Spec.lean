import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Edges at regular vertices of Schrijver graphs are critical: statements

This file states Theorem 1.1 of the note "Edges at regular vertices of Schrijver graphs are critical" (the
affirmative answer to Problem 1 of Simonyi and Tardos). The proofs are in `SGCrit.Main`.

Conventions. The cycle `C_n` has vertex set `Fin n = {0, ..., n-1}`. The note's `[n] = {1, ..., n}` corresponds
to it via `i ↦ i - 1`. The cyclic successor of `i` is `cycSucc i = (i + 1) mod n`, so the edges of `C_n` are
the pairs `{i, cycSucc i}`. The vertices of `SG(n,k)` are the independent `k`-subsets of `C_n`, and two vertices
are adjacent when they are disjoint.

* `stmt_colouring` (with no named input): if `V` is a regular vertex and `VW` is an edge of `SG(n,k)`, then
  `SG(n,k) - VW` has a proper colouring with `n - 2k + 1` colours.
* `stmt_critical`: if moreover `χ(SG(n,k)) ≥ n - 2k + 2` (the named input `premise_LS n k`: Schrijver's
  theorem (1978), extending Lovász's bound (1978)), then the edge `VW` is critical.
-/

namespace SGCrit

/-- The cyclic successor `i ↦ (i + 1) mod n` on `Fin n`. -/
def cycSucc {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- `S` is an independent set of the cycle `C_n`: it contains no two cyclically consecutive elements. -/
def CycIndep {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, cycSucc i ∉ S

/-- The vertices of the Schrijver graph `SG(n,k)`: the independent `k`-subsets of `C_n`. -/
abbrev SGVert (n k : ℕ) : Type := {S : Finset (Fin n) // S.card = k ∧ CycIndep S}

/-- The Schrijver graph `SG(n,k)`: two vertices are adjacent when they are disjoint. (Distinctness is
required only to exclude the loop at the empty set when `k = 0`.) -/
def SG (n k : ℕ) : SimpleGraph (SGVert n k) where
  Adj U W := U ≠ W ∧ Disjoint U.1 W.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A set `V ⊆ Fin n` is regular if it meets every three cyclically consecutive elements of `C_n`. -/
def IsRegular {n : ℕ} (V : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, i ∈ V ∨ cycSucc i ∈ V ∨ cycSucc (cycSucc i) ∈ V

/-- An edge `e` of a graph `G` is critical if deleting it lowers the chromatic number. -/
def IsCriticalEdge {α : Type*} (G : SimpleGraph α) (e : Sym2 α) : Prop :=
  (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber

/-- Theorem 1.1, colouring part (with no named input): if `V` is a regular vertex of `SG(n,k)` and `VW` is an edge,
then `SG(n,k) - VW` has a proper colouring with `n - 2k + 1` colours. -/
def stmt_colouring : Prop :=
  ∀ (n k : ℕ) (V W : SGVert n k), IsRegular V.1 → (SG n k).Adj V W →
    ((SG n k).deleteEdges {s(V, W)}).Colorable (n - 2 * k + 1)

/-- The named input for `(n, k)`: `χ(SG(n,k)) ≥ n - 2k + 2`, i.e. `SG(n,k)` has no proper colouring with
`n - 2k + 1` colours. For `n ≥ 2k ≥ 2` this is the lower bound of Lovász (1978) for Kneser graphs, shown by
Schrijver (1978) to hold already for `SG(n,k)`. It is not proved here. -/
def premise_LS (n k : ℕ) : Prop :=
  ¬ (SG n k).Colorable (n - 2 * k + 1)

/-- Schrijver's theorem (1978), extending Lovász's bound (1978), for all `n ≥ 2k ≥ 2` (named input, not
proved here). -/
def SchrijverBound : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → premise_LS n k

/-- Theorem 1.1 relative to the named input for `(n, k)`: every edge `VW` of `SG(n,k)` with `V` regular is
critical. (An edge `VW` exists only if `n ≥ 2k ≥ 2`.) -/
def stmt_critical : Prop :=
  ∀ (n k : ℕ), premise_LS n k → ∀ (V W : SGVert n k), IsRegular V.1 → (SG n k).Adj V W →
    IsCriticalEdge (SG n k) s(V, W)

end SGCrit
