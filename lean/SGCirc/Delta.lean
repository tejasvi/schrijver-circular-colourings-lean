import SGCirc.Circ

/-!
# Lemma 5.1: `δ : S ↦ S \ {max S}` is a homomorphism `SG(n+2, k+1) → SG(n, k)`

The paper states it as `SG(n,k) → SG(n-2,k-1)` for `k ≥ 2` and `n ≥ 2k`; here `n + 2` and `k + 1` replace `n`
and `k`. In `0`-based positions: if `S` is an independent set of `C_{n+2}` and `z < x` are elements of `S`, then
`z < n` (`val_lt_of_lt`), so `S` without its largest element lies in `Fin n`, and it is independent in `C_n`.
-/

namespace SGCirc

open SGCrit

variable {n k : ℕ}

/-- `S` without its largest element, as a subset of `Fin n` (for `S ⊆ Fin (n + 2)`): the `y < n` with `y ∈ S` and
`y < x` for some `x ∈ S`. -/
def deltaSet (S : Finset (Fin (n + 2))) : Finset (Fin n) :=
  Finset.univ.filter (fun y : Fin n => Fin.castLE (Nat.le_add_right n 2) y ∈ S ∧
    ∃ x ∈ S, Fin.castLE (Nat.le_add_right n 2) y < x)

theorem mem_deltaSet {S : Finset (Fin (n + 2))} {y : Fin n} :
    y ∈ deltaSet S ↔
      Fin.castLE (Nat.le_add_right n 2) y ∈ S ∧ ∃ x ∈ S, Fin.castLE (Nat.le_add_right n 2) y < x := by
  simp only [deltaSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem castLE_val (y : Fin n) : (Fin.castLE (Nat.le_add_right n 2) y).val = y.val := rfl

/-- In an independent set of `C_{n+2}`, every element below another element is less than `n`. -/
theorem val_lt_of_lt {S : Finset (Fin (n + 2))} (hS : CycIndep S) {z x : Fin (n + 2)} (hz : z ∈ S)
    (hx : x ∈ S) (hzx : z < x) : z.val < n := by
  have hx2 := x.isLt
  have hzx' : z.val < x.val := hzx
  by_contra h
  have h1 : (cycSucc z).val = z.val + 1 := cycSucc_val_of_lt (by omega)
  have hsz : cycSucc z = x := by
    apply Fin.ext
    omega
  exact hS z hz (hsz ▸ hx)

/-- The image of `deltaSet S` in `Fin (n + 2)` is `S` without its largest element. -/
theorem deltaSet_map {S : Finset (Fin (n + 2))} (hS : CycIndep S) (hne : S.Nonempty) :
    (deltaSet S).map (Fin.castLEEmb (Nat.le_add_right n 2)) = S.erase (S.max' hne) := by
  ext z
  rw [Finset.mem_map, Finset.mem_erase]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_deltaSet] at hy
    obtain ⟨hyS, x, hxS, hyx⟩ := hy
    rw [Fin.castLEEmb_apply]
    refine ⟨fun h => ?_, hyS⟩
    have hle := S.le_max' x hxS
    rw [← h] at hle
    exact absurd hyx (not_lt.mpr hle)
  · rintro ⟨hne', hzS⟩
    have hlt : z < S.max' hne := lt_of_le_of_ne (S.le_max' z hzS) hne'
    have hzn : z.val < n := val_lt_of_lt hS hzS (S.max'_mem hne) hlt
    have hz' : Fin.castLE (Nat.le_add_right n 2) (⟨z.val, hzn⟩ : Fin n) = z := Fin.ext rfl
    refine ⟨⟨z.val, hzn⟩, ?_, ?_⟩
    · rw [mem_deltaSet, hz']
      exact ⟨hzS, S.max' hne, S.max'_mem hne, hlt⟩
    · rw [Fin.castLEEmb_apply, hz']

theorem card_deltaSet {S : Finset (Fin (n + 2))} (hS : CycIndep S) (hne : S.Nonempty) :
    (deltaSet S).card = S.card - 1 := by
  rw [← Finset.card_map (Fin.castLEEmb (Nat.le_add_right n 2)), deltaSet_map hS hne,
    Finset.card_erase_of_mem (S.max'_mem hne)]

/-- `S` without its largest element is independent in `C_n`. -/
theorem cycIndep_deltaSet {S : Finset (Fin (n + 2))} (hS : CycIndep S) : CycIndep (deltaSet S) := by
  intro y hy hsy
  rw [mem_deltaSet] at hy hsy
  obtain ⟨hyS, x, hxS, hyx⟩ := hy
  obtain ⟨hsyS, -, -, -⟩ := hsy
  have hyn := y.isLt
  have hx2 := x.isLt
  have hxv : y.val < x.val := hyx
  by_cases h : y.val + 1 < n
  · -- `y + 1` is the successor of `y` in both cycles
    have h1 : (cycSucc (Fin.castLE (Nat.le_add_right n 2) y)).val = y.val + 1 :=
      cycSucc_val_of_lt (by rw [castLE_val]; omega)
    have h2 : (cycSucc y).val = y.val + 1 := cycSucc_val_of_lt h
    have heq : cycSucc (Fin.castLE (Nat.le_add_right n 2) y) =
        Fin.castLE (Nat.le_add_right n 2) (cycSucc y) := by
      apply Fin.ext
      rw [h1, castLE_val, h2]
    exact hS _ hyS (heq ▸ hsyS)
  · -- `y = n - 1` and `cycSucc y = 0`; the larger element `x` is `n` or `n + 1`
    have hy1 : y.val + 1 = n := by omega
    have hs0 : (cycSucc y).val = 0 := cycSucc_val_of_eq hy1
    rcases (show x.val = n ∨ x.val = n + 1 by omega) with hxn | hxn
    · have h1 : (cycSucc (Fin.castLE (Nat.le_add_right n 2) y)).val = y.val + 1 :=
        cycSucc_val_of_lt (by rw [castLE_val]; omega)
      have heq : cycSucc (Fin.castLE (Nat.le_add_right n 2) y) = x := by
        apply Fin.ext
        rw [h1]
        omega
      exact hS _ hyS (heq ▸ hxS)
    · have h1 : (cycSucc x).val = 0 := cycSucc_val_of_eq (by omega)
      have heq : cycSucc x = Fin.castLE (Nat.le_add_right n 2) (cycSucc y) := by
        apply Fin.ext
        rw [h1, castLE_val, hs0]
      exact hS _ hxS (heq ▸ hsyS)

/-- The map `δ` on vertices: `SG(n+2, k+1) → SG(n, k)`. -/
def delta (U : SGVert (n + 2) (k + 1)) : SGVert n k :=
  ⟨deltaSet U.1, by
    have hne : U.1.Nonempty := Finset.card_pos.mp (by rw [U.2.1]; omega)
    rw [card_deltaSet U.2.2 hne, U.2.1]
    omega,
   cycIndep_deltaSet U.2.2⟩

/-- `δ` maps edges to edges (for `k ≥ 1`, so that `δ U` is nonempty). -/
theorem delta_adj (hk : 1 ≤ k) {U W : SGVert (n + 2) (k + 1)} (h : (SG (n + 2) (k + 1)).Adj U W) :
    (SG n k).Adj (delta U) (delta W) := by
  obtain ⟨-, hd⟩ := h
  have hdisj : Disjoint (deltaSet U.1) (deltaSet W.1) := by
    rw [Finset.disjoint_left]
    intro y hyU hyW
    rw [mem_deltaSet] at hyU hyW
    exact Finset.disjoint_left.mp hd hyU.1 hyW.1
  refine ⟨fun heq => ?_, hdisj⟩
  have h1 : deltaSet U.1 = deltaSet W.1 := congrArg Subtype.val heq
  have hcard : (deltaSet U.1).card = k := (delta U).2.1
  have hpos : 0 < (deltaSet U.1).card := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact Finset.disjoint_left.mp hdisj hy (h1 ▸ hy)

/-- Lemma 5.1. -/
theorem delta_thm : stmt_delta := by
  intro n k hk _
  exact ⟨delta, fun U hU => deltaSet_map U.2.2 hU, fun U W h => delta_adj hk h⟩

/-- Colourings of `SG(n,k)` give colourings of `SG(n+2,k+1)` (for `k ≥ 1`). -/
theorem circColourable_succ (hk : 1 ≤ k) {p q : ℕ} (h : CircColourable (SG n k) p q) :
    CircColourable (SG (n + 2) (k + 1)) p q :=
  h.of_hom delta (fun _ _ huv => delta_adj hk huv)

/-- Lemma 5.1, consequence: `χ_c(SG(2k+t-2, k))` is non-increasing in `k ≥ 1` for fixed `t ≥ 2`. -/
theorem delta_mono : stmt_delta_mono := by
  intro t k ht hk
  have e : 2 * (k + 1) + t - 2 = (2 * k + t - 2) + 2 := by omega
  rw [e]
  have : Fintype (SGVert (2 * k + t - 2) k) := Fintype.ofFinite _
  exact circChromaticNumber_le_of_hom delta (fun _ _ huv => delta_adj hk huv)

end SGCirc
