import SGCirc.Delta
import SGCirc.PQ
import SGCirc.Colourings

/-!
# Section 5: the results

* `SGCirc.delta_thm : stmt_delta` and `SGCirc.delta_mono : stmt_delta_mono` (Lemma 5.1, in `SGCirc.Delta`).
* `SGCirc.pq_if : stmt_pq_if` (Lemma 5.2, "if" direction, in `SGCirc.PQ`).
* `thm53_upper : stmt_thm53_upper`, `thm54_upper : stmt_thm54_upper`, `after_thm54 : stmt_after_thm54`.
* `cor55 : stmt_cor55` (Corollary 5.5, relative to the named input `premise_LS`).
-/

namespace SGCirc

open SGCrit

/-- Iterating Lemma 5.1: a `(p,q)`-colouring of `SG(2k₀+t, k₀)` gives one of `SG(2k+t, k)` for every `k ≥ k₀`. -/
theorem circColourable_iter {t k₀ p q : ℕ} (hk₀ : 1 ≤ k₀) (h : CircColourable (SG (2 * k₀ + t) k₀) p q) :
    ∀ k, k₀ ≤ k → CircColourable (SG (2 * k + t) k) p q := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    have e : 2 * (k + 1) + t = (2 * k + t) + 2 := by ring
    rw [e]
    exact circColourable_succ (by omega) ih

/-- An edge of `SG(13,5)`. -/
theorem sg135_edge : ∃ U W : SGVert 13 5, (SG 13 5).Adj U W := by
  refine ⟨⟨{0, 2, 4, 6, 8}, by decide, by unfold CycIndep; decide⟩,
    ⟨{1, 3, 5, 7, 9}, by decide, by unfold CycIndep; decide⟩, ?_, by decide⟩
  intro h
  have : ({0, 2, 4, 6, 8} : Finset (Fin 13)) = {1, 3, 5, 7, 9} := congrArg Subtype.val h
  revert this
  decide

/-- Table 2 and Theorem 5.3, upper bounds. -/
theorem thm53_upper : stmt_thm53_upper := by
  have hc : circChromaticNumber (SG 9 3) ≤ 9 / 2 := by
    have := circChromaticNumber_le (by norm_num) (by norm_num) sg93
    norm_num at this ⊢
    exact this
  refine ⟨sg93, hc, fun k hk => ?_⟩
  have h := circColourable_iter (t := 3) (k₀ := 3) (by norm_num) sg93 k hk
  have := circChromaticNumber_le (by norm_num) (by norm_num) h
  norm_num at this ⊢
  exact this

/-- Theorem 5.4, upper bounds. -/
theorem thm54_upper : stmt_thm54_upper := by
  have hc : circChromaticNumber (SG 13 4) ≤ 13 / 2 := by
    have := circChromaticNumber_le (by norm_num) (by norm_num) sg134
    norm_num at this ⊢
    exact this
  refine ⟨sg134, hc, fun k hk => ?_⟩
  have h := circColourable_iter (t := 5) (k₀ := 4) (by norm_num) sg134 k hk
  have := circChromaticNumber_le (by norm_num) (by norm_num) h
  norm_num at this ⊢
  exact this

/-- The bounds after Theorem 5.4. -/
theorem after_thm54 : stmt_after_thm54 := by
  have : Fintype (SGVert 13 5) := Fintype.ofFinite _
  obtain ⟨c, hc, hac⟩ := sg135
  have hlt : circChromaticNumber (SG 13 5) < 38 / 9 := by
    have h := pq_if (SGVert 13 5) (SG 13 5) 38 9 sg135_edge (by norm_num) (by norm_num) c hc hac
    norm_num at h ⊢
    exact h
  have h114 : circChromaticNumber (SG 11 4) ≤ 13 / 3 := by
    have := circChromaticNumber_le (by norm_num) (by norm_num) sg114
    norm_num at this ⊢
    exact this
  refine ⟨sg114, ⟨c, hc, hac⟩, h114, hlt, fun k hk => ?_, fun k hk => ?_⟩
  · have h := circColourable_iter (t := 3) (k₀ := 4) (by norm_num) sg114 k hk
    have := circChromaticNumber_le (by norm_num) (by norm_num) h
    norm_num at this ⊢
    exact this
  · -- `χ_c` does not increase along `δ`: compare with `SG(13,5)` step by step
    induction k, hk using Nat.le_induction with
    | base => exact hlt
    | succ k hk ih =>
      have hmono := delta_mono 5 k (by norm_num) (by omega)
      have e1 : 2 * (k + 1) + 5 - 2 = 2 * (k + 1) + 3 := by omega
      have e2 : 2 * k + 5 - 2 = 2 * k + 3 := by omega
      rw [e1, e2] at hmono
      exact lt_of_le_of_lt hmono ih

/-- `χ(SG(n,k)) ≥ n - 2k + 2` and `χ_c(SG(n,k)) ≤ r < n - 2k + 2` exclude `χ_c = χ`. -/
theorem not_circEqChrom {n k : ℕ} {r : ℝ} (hLS : premise_LS n k) (hc : circChromaticNumber (SG n k) ≤ r)
    (hr : r < ((n - 2 * k + 2 : ℕ) : ℝ)) : ¬ CircEqChrom (SG n k) := by
  rintro ⟨m, hχ, hχc⟩
  have hm : n - 2 * k + 2 ≤ m := by
    by_contra h
    apply hLS
    have hcol : (SG n k).Colorable m := SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq hχ)
    exact hcol.mono (by omega)
  have hmR : ((n - 2 * k + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
  rw [hχc] at hc
  linarith

/-- Corollary 5.5, relative to the named input `premise_LS`. -/
theorem cor55 : stmt_cor55 := by
  refine ⟨fun k hk hLS n₀ hth => ?_, fun k hk hLS n₀ hth => ?_⟩
  · by_contra hlt
    have hle : n₀ ≤ 2 * k + 3 := by omega
    refine not_circEqChrom hLS (thm53_upper.2.2 k hk) ?_ (hth (2 * k + 3) hle)
    have e : 2 * k + 3 - 2 * k + 2 = 5 := by omega
    rw [e]
    norm_num
  · by_contra hlt
    have hle : n₀ ≤ 2 * k + 5 := by omega
    refine not_circEqChrom hLS (thm54_upper.2.2 k hk) ?_ (hth (2 * k + 5) hle)
    have e : 2 * k + 5 - 2 * k + 2 = 7 := by omega
    rw [e]
    norm_num

end SGCirc
