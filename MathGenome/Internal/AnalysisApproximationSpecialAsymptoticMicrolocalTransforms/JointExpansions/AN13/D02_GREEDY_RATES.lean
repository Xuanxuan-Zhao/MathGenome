import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D02_GREEDY_RATES
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GreedyPowers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup
open Filter Topology

namespace JointExpansions.AN13

private lemma halves {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) / ((2*m : ℕ) : ℝ) = 1/2 := by
  have : 0 < (m : ℝ) := by positivity
  push_cast
  field_simp

theorem greedyRootHilbert : Specs.JointExpansions.AN13.greedyRootHilbert := by
  intro 𝕜 _ X _ _ _ F γ V f run m hm
  have conv := greedy_convergence 𝕜 F γ run.1 run.2.1 run.2.2.1 run.2.2.2.1
  have h := (conv.2.2.2.2 V f run).2.2.2
  have hs : 0 ≤ Specs.JointExpansions.AN13.subspaceError F (V 0) :=
    h.1.le_of_tendsto h.2 0
  rw [Real.sqrt_mul hs, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← mul_assoc]
  simpa only [halves hm, show (1:ℝ) - 1/2 = 1/2 by norm_num, zero_add,
    Real.sqrt_eq_rpow] using (greedyBlockHilbert run 0 (2*m) m hm (by omega)).2

theorem greedyRootBanach : Specs.JointExpansions.AN13.greedyRootBanach := by
  intro 𝕜 _ X _ _ _ F γ V f run m hm
  have conv := greedy_convergence 𝕜 F γ run.1 run.2.1 run.2.2.1 run.2.2.2.1
  have h := (conv.2.2.2.2 V f run).2.2.2
  have hs : 0 ≤ Specs.JointExpansions.AN13.subspaceError F (V 0) :=
    h.1.le_of_tendsto h.2 0
  rw [Real.sqrt_mul hs]
  simpa only [halves hm, show (1:ℝ) - 1/2 = 1/2 by norm_num, zero_add,
    Real.sqrt_eq_rpow, mul_assoc] using (greedyBlockBanach run 0 (2*m) m hm (by omega)).2

theorem greedyPolynomialRates : Specs.JointExpansions.AN13.greedyPolynomialRates := by
  refine ⟨greedyPowersHilbert, greedyPowersBanach, ?_⟩
  intro α η D h
  have ht := (tendsto_rpow_neg_atTop (show 0 < -(-α + 1/2 + η) by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, neg_neg, mul_zero] using ht.const_mul D

private lemma absorb {α c : ℝ} (ha : 0 < α) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, Real.sqrt n * Real.exp (-c * (n : ℝ) ^ α) ≤ B := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1/2) / α) c hc).comp
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨b, hb⟩ := ht.bddAbove_range
  refine ⟨max 1 b, by positivity, fun n => le_trans ?_ (le_max_right _ _)⟩
  have h := hb (Set.mem_range_self n)
  simpa only [Function.comp_apply, ← Real.rpow_mul (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    show α * (1/2 / α) = 1/2 by field_simp, Real.sqrt_eq_rpow] using h

private lemma splitExp {α c₀ : ℝ} (ha : 0 < α) (hc : 0 < c₀)
    {m n : ℕ} (hmn : n ≤ 3*m) :
    let c := c₀ / (4 * 3 ^ α)
    Real.sqrt (Real.exp (-c₀ * (m : ℝ) ^ α)) ≤
      Real.exp (-c * (n : ℝ) ^ α) * Real.exp (-c * (n : ℝ) ^ α) := by
  dsimp
  rw [← Real.exp_half, ← Real.exp_add, Real.exp_le_exp]
  have h := Real.rpow_le_rpow (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    (show (n : ℝ) ≤ 3 * m by exact_mod_cast hmn) ha.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (Nat.cast_nonneg m)] at h
  have hp : 0 < (3:ℝ) ^ α := by positivity
  field_simp
  linarith only [h]

theorem greedyStretchedExp : Specs.JointExpansions.AN13.greedyStretchedExp := by
  intro γ α c₀ C₀ s hg ha hc
  let c := c₀ / (4 * 3 ^ α)
  have hp : 0 < c := by unfold c; positivity
  obtain ⟨B, hb, bound⟩ := absorb ha hp
  let A := Real.sqrt 2 * γ⁻¹ * Real.sqrt (s * C₀)
  have hA : 0 ≤ A := by unfold A; positivity
  let C := max 1 (max (s / Real.exp (-c)) (A*B))
  refine ⟨c, C, hp, by unfold C; positivity, ?_⟩
  intro 𝕜 _ X _ _ _ F V f run init width n hn
  have conv := greedy_convergence 𝕜 F γ run.1 run.2.1 hg run.2.2.2.1
  have h := (conv.2.2.2.2 V f run).2.2.2
  have hs : 0 ≤ s := init ▸ (show 0 ≤ Specs.JointExpansions.AN13.subspaceError F (V 0)
    from h.1.le_of_tendsto h.2 0)
  by_cases h1 : n = 1
  · subst n
    rw [Nat.cast_one, Real.one_rpow, mul_one]
    exact (h.1 (Nat.zero_le 1)).trans (init.le.trans
      ((div_le_iff₀ (Real.exp_pos _)).mp ((le_max_left _ _).trans (le_max_right _ _))))
  let m := n / 2
  have hm : 1 ≤ m := by unfold m; omega
  have hmn : 2*m ≤ n := by unfold m; omega
  have hnm : n ≤ 3*m := by unfold m; omega
  let E := Real.exp (-c * (n : ℝ) ^ α)
  have hE : 0 < E := Real.exp_pos _
  refine (h.1 hmn).trans ((greedyRootBanach run m hm).trans ?_)
  rw [init]
  calc
    _ ≤ Real.sqrt 2 * γ⁻¹ *
        Real.sqrt (s * (C₀ * Real.exp (-c₀ * (m : ℝ) ^ α))) * Real.sqrt n := by
      gcongr
      exact width m hm
    _ = A * Real.sqrt (Real.exp (-c₀ * (m : ℝ) ^ α)) * Real.sqrt n := by
      rw [← mul_assoc s, Real.sqrt_mul' _ (Real.exp_pos _).le]
      unfold A
      ring
    _ ≤ A * (E * E) * Real.sqrt n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (splitExp ha hc hnm) hA) (Real.sqrt_nonneg _)
    _ = A * (Real.sqrt n * E) * E := by ring
    _ ≤ A * B * E := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bound n) hA) hE.le
    _ ≤ C * E := mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hE.le

end JointExpansions.AN13
