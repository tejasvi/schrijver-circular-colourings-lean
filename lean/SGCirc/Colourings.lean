import SGCirc.Check
import SGCirc.Data

/-!
# The four colourings, checked by the kernel

`decide +kernel` evaluates the checks of `SGCirc.Check` on the tables of `SGCirc.Data` in the kernel (no
`native_decide`). With the soundness theorems of `SGCirc.Check` this gives:
* a `(9,2)`-colouring of `SG(9,3)` (Table 2 of the paper),
* a `(13,2)`-colouring of `SG(13,4)`,
* a `(13,3)`-colouring of `SG(11,4)`,
* a `(38,9)`-colouring of `SG(13,5)` whose digraph `D_c` is acyclic.
-/

namespace SGCirc

open SGCrit

theorem cover93 : coverOK 9 3 table93 = true := by decide +kernel
theorem pairs93 : pairsOK 9 2 table93 = true := by decide +kernel
theorem cover134 : coverOK 13 4 table134 = true := by decide +kernel
theorem pairs134 : pairsOK 13 2 table134 = true := by decide +kernel
theorem cover114 : coverOK 11 4 table114 = true := by decide +kernel
theorem pairs114 : pairsOK 13 3 table114 = true := by decide +kernel
theorem cover135 : coverOK 13 5 table135 = true := by decide +kernel
theorem pairs135 : pairsOK 38 9 table135 = true := by decide +kernel
theorem arcs135 : arcsOK 38 9 table135 rank135 = true := by decide +kernel

/-- Table 2: `SG(9,3)` has a `(9,2)`-colouring. -/
theorem sg93 : CircColourable (SG 9 3) 9 2 := circColourable_of_check (by norm_num) pairs93 cover93

/-- `SG(13,4)` has a `(13,2)`-colouring. -/
theorem sg134 : CircColourable (SG 13 4) 13 2 := circColourable_of_check (by norm_num) pairs134 cover134

/-- `SG(11,4)` has a `(13,3)`-colouring. -/
theorem sg114 : CircColourable (SG 11 4) 13 3 := circColourable_of_check (by norm_num) pairs114 cover114

/-- `SG(13,5)` has a `(38,9)`-colouring whose digraph `D_c` is acyclic. -/
theorem sg135 : ∃ c : SGVert 13 5 → Fin 38, IsCircColouring (SG 13 5) 38 9 c ∧ TightAcyclic (SG 13 5) 38 9 c :=
  ⟨tableColouring 38 (by norm_num) table135, isCircColouring_of_check (by norm_num) pairs135 cover135,
    acyclic_of_check (by norm_num) cover135 arcs135⟩

end SGCirc
