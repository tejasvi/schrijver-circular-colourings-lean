import SGCirc.Circ

/-!
# Lemma 5.2, "if" direction

If `c` is a `(p,q)`-colouring and `ρ : V → {0, …, M-1}` increases strictly along the arcs of `D_c`, then
`F = M c + ρ` is an `(Mp, Mq+1)`-colouring (`pq_step`; the paper takes `M = |V|` and `ρ` a topological order).
For finite `V` an acyclic `D_c` has such a `ρ` (`rank_of_acyclic`: the number of vertices from which `v` is
reachable). If `G` has an edge, acyclicity also forces `p ≥ 2q + 1`. Hence `χ_c(G) ≤ Mp/(Mq+1) < p/q`.
-/

namespace SGCirc

open SGCrit

variable {V : Type*} {G : SimpleGraph V} {p q : ℕ}

/-- If `b = a + q - j p` with `0 ≤ b < p`, then `b = (a + q) mod p`. -/
theorem eq_mod_of_int {a b : ℕ} (hb : b < p) {j : ℤ} (h : (b : ℤ) = a + q - j * p) :
    b = (a + q) % p := by
  have hp : 0 < p := by omega
  have h1 : ((a + q : ℕ) : ℤ) = b + j * p := by
    push_cast
    linarith
  have h2 : ((a + q : ℕ) : ℤ) % p = b := by
    rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hb)]
  have h3 : (((a + q) % p : ℕ) : ℤ) = b := by
    rw [Int.natCast_emod]
    exact h2
  exact_mod_cast h3.symm

/-- The colour `M c(v) + ρ(v)` is less than `M p`. -/
theorem mul_add_lt {M a r : ℕ} (ha : a < p) (hr : r < M) : M * a + r < M * p := by
  have h1 : M * (a + 1) ≤ M * p := Nat.mul_le_mul_left M ha
  rw [Nat.mul_succ] at h1
  omega

/-- Key step of Lemma 5.2: if `ρ < M` increases strictly along the arcs of `D_c`, then `M c + ρ` is an
`(Mp, Mq+1)`-colouring. -/
theorem pq_step {M : ℕ} (hp : 0 < p) (c : V → Fin p) (ρ : V → ℕ) (hρ : ∀ v, ρ v < M)
    (hc : IsCircColouring G p q c) (harc : ∀ u v, tightArc G p q c u v → ρ u < ρ v) :
    ∃ F : V → Fin (M * p), IsCircColouring G (M * p) (M * q + 1) F := by
  refine ⟨fun v => ⟨M * (c v).val + ρ v, mul_add_lt (c v).isLt (hρ v)⟩, fun u v huv => ?_⟩
  have hMpos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hρ u)
  have hMp : 0 < M * p := Nat.mul_pos hMpos hp
  show M * q + 1 ≤ circDist (M * p) (M * (c u).val + ρ u) (M * (c v).val + ρ v)
  rw [le_circDist_iff hMp (mul_add_lt (c u).isLt (hρ u)) (mul_add_lt (c v).isLt (hρ v))]
  intro j
  have hcj := (le_circDist_iff hp (c u).isLt (c v).isLt).mp (hc u v huv) j
  have hru := hρ u
  have hrv := hρ v
  -- e = c(u) - c(v) - j p and x = M e + (ρ u - ρ v)
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = ((c u).val : ℤ) - (c v).val - j * p := ⟨_, rfl⟩
  have hx : ((M * (c u).val + ρ u : ℕ) : ℤ) - ((M * (c v).val + ρ v : ℕ) : ℤ) - j * ((M * p : ℕ) : ℤ) =
      M * e + ((ρ u : ℤ) - ρ v) := by
    rw [he]
    push_cast
    ring
  rw [hx]
  rw [← he] at hcj
  have hM0 : (0 : ℤ) ≤ M := by positivity
  have hMq : (0 : ℤ) ≤ (M : ℤ) * q := by positivity
  rcases le_abs'.mp hcj with hneg | hpos
  · -- e ≤ -q
    rcases lt_or_eq_of_le hneg with hlt | heq
    · have h1 : (M : ℤ) * e ≤ -(M * q) - M := by nlinarith
      have h2 : (M : ℤ) * e + ((ρ u : ℤ) - ρ v) < 0 := by omega
      rw [abs_of_neg h2]
      push_cast
      omega
    · -- e = -q: `c(v) = c(u) + q` in `Z_p`, an arc `u → v`
      have hcv : ((c v).val : ℤ) = (c u).val + q - j * p := by omega
      have harcuv : tightArc G p q c u v := ⟨huv, eq_mod_of_int (c v).isLt hcv⟩
      have hlt := harc u v harcuv
      have h1 : (M : ℤ) * e = -(M * q) := by rw [heq]; ring
      have h2 : (M : ℤ) * e + ((ρ u : ℤ) - ρ v) < 0 := by omega
      rw [abs_of_neg h2]
      push_cast
      omega
  · -- e ≥ q
    rcases lt_or_eq_of_le hpos with hlt | heq
    · have h1 : (M : ℤ) * q + M ≤ M * e := by nlinarith
      have h2 : (0 : ℤ) ≤ M * e + ((ρ u : ℤ) - ρ v) := by omega
      rw [abs_of_nonneg h2]
      push_cast
      omega
    · -- e = q: `c(u) = c(v) + q` in `Z_p`, an arc `v → u`
      have hcu : ((c u).val : ℤ) = (c v).val + q - (-j) * p := by
        rw [neg_mul]
        omega
      have harcvu : tightArc G p q c v u := ⟨huv.symm, eq_mod_of_int (c u).isLt hcu⟩
      have hlt := harc v u harcvu
      have h1 : (M : ℤ) * e = M * q := by rw [heq]
      have h2 : (0 : ℤ) ≤ M * e + ((ρ u : ℤ) - ρ v) := by omega
      rw [abs_of_nonneg h2]
      push_cast
      omega

/-- For finite `V`, an acyclic `D_c` has a ranking: the number of vertices from which `v` is reachable. -/
theorem rank_of_acyclic [Fintype V] (c : V → Fin p) (hac : TightAcyclic G p q c) :
    ∃ ρ : V → ℕ, (∀ v, ρ v < Fintype.card V) ∧ ∀ u v, tightArc G p q c u v → ρ u < ρ v := by
  classical
  refine ⟨fun v => (Finset.univ.filter (fun u => Relation.TransGen (tightArc G p q c) u v)).card, ?_, ?_⟩
  · intro v
    have hss : Finset.univ.filter (fun u => Relation.TransGen (tightArc G p q c) u v) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      refine ⟨v, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_filter]
      exact fun h => hac v h.2
    have := Finset.card_lt_card hss
    rwa [Finset.card_univ] at this
  · intro u v huv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Relation.TransGen.single huv⟩
      · rw [Finset.mem_filter]
        exact fun h => hac u h.2
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ _, Relation.TransGen.tail hw.2 huv⟩

/-- With an edge, an acyclic `D_c` forces `p ≠ 2q`: for `p = 2q` an edge gives arcs in both directions. -/
theorem two_mul_lt_of_acyclic {c : V → Fin p} (hc : IsCircColouring G p q c) (hac : TightAcyclic G p q c)
    {u v : V} (huv : G.Adj u v) (hpq : 2 * q ≤ p) (hq : 1 ≤ q) : 2 * q + 1 ≤ p := by
  by_contra hcon
  have hpeq : p = 2 * q := by omega
  have hp : 0 < p := by omega
  have hcu := (c u).isLt
  have hcv := (c v).isLt
  have hall := (le_circDist_iff hp hcu hcv).mp (hc u v huv)
  have e0 := hall 0
  have e1 := hall 1
  have em := hall (-1)
  simp only [zero_mul, sub_zero, one_mul, neg_mul, sub_neg_eq_add] at e0 e1 em
  rw [le_abs'] at e0 e1 em
  have hd : ((c u).val : ℤ) - (c v).val = q ∨ ((c u).val : ℤ) - (c v).val = -q := by omega
  have harcs : tightArc G p q c u v ∧ tightArc G p q c v u := by
    rcases hd with hd | hd
    · refine ⟨⟨huv, eq_mod_of_int hcv (j := 1) (by omega)⟩,
        ⟨huv.symm, eq_mod_of_int hcu (j := 0) (by omega)⟩⟩
    · refine ⟨⟨huv, eq_mod_of_int hcv (j := 0) (by omega)⟩,
        ⟨huv.symm, eq_mod_of_int hcu (j := 1) (by omega)⟩⟩
  exact hac u (Relation.TransGen.tail (Relation.TransGen.single harcs.1) harcs.2)

/-- Lemma 5.2, "if" direction. -/
theorem pq_if : stmt_pq_if := by
  intro V _ G p q hedge hq hpq c hc hac
  obtain ⟨u₀, v₀, huv₀⟩ := hedge
  have hp : 0 < p := by omega
  have hp2 := two_mul_lt_of_acyclic hc hac huv₀ hpq hq
  obtain ⟨ρ, hρ, harc⟩ := rank_of_acyclic c hac
  obtain ⟨F, hF⟩ := pq_step hp c ρ hρ hc harc
  have hM : 2 ≤ Fintype.card V := by
    classical
    have hne : u₀ ≠ v₀ := G.ne_of_adj huv₀
    have h2 : ({u₀, v₀} : Finset V).card = 2 := Finset.card_pair hne
    rw [← h2]
    exact Finset.card_le_univ _
  have hcol : circChromaticNumber G ≤ ((Fintype.card V * p : ℕ) : ℝ) / ((Fintype.card V * q + 1 : ℕ) : ℝ) :=
    circChromaticNumber_le (by omega) (by nlinarith) ⟨F, hF⟩
  refine lt_of_le_of_lt hcol ?_
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hbpos : (0 : ℝ) < ((Fintype.card V * q + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_div_iff₀ hbpos hqR]
  push_cast
  nlinarith

end SGCirc
