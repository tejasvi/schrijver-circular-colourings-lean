import SGCrit.Spec

/-!
# Basic API: cyclic successor and predecessor, rotations, the normalised edge

`cycPred` is the inverse of `cycSucc`. `rot r` rotates `C_n` by `r` steps; it commutes with `cycSucc`, so it
maps independent sets, regular sets and vertices of `SG(n,k)` to the same kind of objects. `Edge n k` bundles
the standing hypotheses of Section 2 of the note after rotating so that the first position lies in `V`.
-/

namespace SGCrit

variable {n : ℕ}

/-- The cyclic predecessor `i ↦ (i - 1) mod n` on `Fin n`. -/
def cycPred (i : Fin n) : Fin n :=
  ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem cycSucc_val (i : Fin n) : (cycSucc i).val = (i.val + 1) % n := rfl

theorem cycSucc_val_of_lt {i : Fin n} (h : i.val + 1 < n) : (cycSucc i).val = i.val + 1 := by
  rw [cycSucc_val, Nat.mod_eq_of_lt h]

theorem cycSucc_val_of_eq {i : Fin n} (h : i.val + 1 = n) : (cycSucc i).val = 0 := by
  rw [cycSucc_val, h, Nat.mod_self]

theorem cycPred_val_of_pos {i : Fin n} (h : 0 < i.val) : (cycPred i).val = i.val - 1 := by
  have hi := i.isLt
  show (i.val + (n - 1)) % n = i.val - 1
  rw [show i.val + (n - 1) = (i.val - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cycPred_val_of_zero {i : Fin n} (h : i.val = 0) : (cycPred i).val = n - 1 := by
  have hi := i.isLt
  show (i.val + (n - 1)) % n = n - 1
  rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

theorem cycSucc_cycPred (i : Fin n) : cycSucc (cycPred i) = i := by
  have hi := i.isLt
  apply Fin.ext
  rcases Nat.eq_zero_or_pos i.val with h | h
  · have h1 : (cycPred i).val = n - 1 := cycPred_val_of_zero h
    have h2 : (cycSucc (cycPred i)).val = 0 := cycSucc_val_of_eq (by omega)
    omega
  · have h1 : (cycPred i).val = i.val - 1 := cycPred_val_of_pos h
    have h2 : (cycSucc (cycPred i)).val = (cycPred i).val + 1 := cycSucc_val_of_lt (by omega)
    omega

theorem cycPred_cycSucc (i : Fin n) : cycPred (cycSucc i) = i := by
  have hi := i.isLt
  apply Fin.ext
  by_cases h : i.val + 1 < n
  · have h1 : (cycSucc i).val = i.val + 1 := cycSucc_val_of_lt h
    have h2 : (cycPred (cycSucc i)).val = (cycSucc i).val - 1 := cycPred_val_of_pos (by omega)
    omega
  · have h1 : (cycSucc i).val = 0 := cycSucc_val_of_eq (by omega)
    have h2 : (cycPred (cycSucc i)).val = n - 1 := cycPred_val_of_zero h1
    omega

theorem cycSucc_injective : Function.Injective (cycSucc : Fin n → Fin n) := fun a b h => by
  rw [← cycPred_cycSucc a, h, cycPred_cycSucc]

theorem cycPred_injective : Function.Injective (cycPred : Fin n → Fin n) := fun a b h => by
  rw [← cycSucc_cycPred a, h, cycSucc_cycPred]

/-! ### Rotations -/

/-- Rotation of `C_n` by `r` steps: `i ↦ (i + r) mod n`. -/
def rot (r : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val + r) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem rot_cycSucc (r : ℕ) (i : Fin n) : rot r (cycSucc i) = cycSucc (rot r i) := by
  apply Fin.ext
  show ((i.val + 1) % n + r) % n = ((i.val + r) % n + 1) % n
  rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

theorem rot_injective (r : ℕ) : Function.Injective (rot r : Fin n → Fin n) := by
  intro a b h
  have h' : (a.val + r) % n = (b.val + r) % n := congrArg Fin.val h
  have h'' : a.val % n = b.val % n := Nat.ModEq.add_right_cancel' r h'
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h''
  exact Fin.ext h''

theorem rot_surjective (r : ℕ) : Function.Surjective (rot r : Fin n → Fin n) :=
  Finite.surjective_of_injective (rot_injective r)

/-- The image of a set under `rot r`. -/
def rotSet (r : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.map ⟨rot r, rot_injective r⟩

theorem mem_rotSet {r : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ rotSet r S ↔ ∃ y ∈ S, rot r y = x := by
  simp only [rotSet, Finset.mem_map, Function.Embedding.coeFn_mk]

theorem rot_mem_rotSet {r : ℕ} {S : Finset (Fin n)} {y : Fin n} : rot r y ∈ rotSet r S ↔ y ∈ S :=
  Finset.mem_map' ⟨rot r, rot_injective r⟩

theorem card_rotSet (r : ℕ) (S : Finset (Fin n)) : (rotSet r S).card = S.card :=
  Finset.card_map _

theorem rotSet_injective (r : ℕ) : Function.Injective (rotSet r : Finset (Fin n) → Finset (Fin n)) :=
  Finset.map_injective _

theorem disjoint_rotSet {r : ℕ} {S T : Finset (Fin n)} :
    Disjoint (rotSet r S) (rotSet r T) ↔ Disjoint S T :=
  Finset.disjoint_map _

theorem CycIndep.rotSet {S : Finset (Fin n)} (h : CycIndep S) (r : ℕ) : CycIndep (rotSet r S) := by
  intro x hx hx'
  obtain ⟨y, hy, rfl⟩ := mem_rotSet.mp hx
  rw [← rot_cycSucc, rot_mem_rotSet] at hx'
  exact h y hy hx'

theorem IsRegular.rotSet {S : Finset (Fin n)} (h : IsRegular S) (r : ℕ) : IsRegular (rotSet r S) := by
  intro x
  obtain ⟨y, rfl⟩ := rot_surjective r x
  rcases h y with h1 | h1 | h1
  · exact Or.inl (rot_mem_rotSet.mpr h1)
  · refine Or.inr (Or.inl ?_)
    rw [← rot_cycSucc]
    exact rot_mem_rotSet.mpr h1
  · refine Or.inr (Or.inr ?_)
    rw [← rot_cycSucc, ← rot_cycSucc]
    exact rot_mem_rotSet.mpr h1

/-! ### The normalised edge -/

/-- The standing hypotheses of Section 2 of the note: an edge `VW` of `SG(n,k)` with `V` regular, rotated so
that the first position `0` (the note's `1`) lies in `V`. -/
structure Edge (n k : ℕ) where
  /-- The regular end. -/
  V : Finset (Fin n)
  /-- The other end. -/
  W : Finset (Fin n)
  indV : CycIndep V
  indW : CycIndep W
  cardV : V.card = k
  cardW : W.card = k
  disj : Disjoint V W
  reg : IsRegular V
  npos : 0 < n
  zero_mem : (⟨0, npos⟩ : Fin n) ∈ V

end SGCrit
