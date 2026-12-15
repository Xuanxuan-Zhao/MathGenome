import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ShortFactor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeFactors
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FactorSeparation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Filter MeasureTheory
open scoped Topology
open LocalUniformity
open LocalUniformity.CubeDataSpec (CubeTuple)
open LocalUniformity.CubePhaseSpec (phase oscillation realFactor)

namespace OrdinaryV89.ShortFactor

noncomputable section

open private phaseDerivative phaseDerivative_mean_value phaseDerivative_zero
  logDerivative_succ from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RealCube

theorem oscillation_bound : ShortFactorSpec.oscillationBoundStatement := by
  intro j H X τ x c hj hX hH hc hx
  have hXp : 0 < X := zero_lt_one.trans_le hX
  -- The mixed-difference mean value formula includes negative and zero steps.
  obtain ⟨y, hy, he⟩ := phaseDerivative_mean_value hc hX hH hx τ 0
  rw [phaseDerivative_zero, zero_add] at he
  have hj' : j - 1 + 1 = j := by omega
  have hd := logDerivative_succ (j - 1) y
  rw [hj'] at hd
  rw [hd] at he
  have hy' : 0 < y := hXp.trans_le hy.1
  have hprod : (∏ i : Fin j, |(c.2 i : ℝ)|) ≤ (H : ℝ) ^ j := calc
    _ ≤ ∏ _ : Fin j, (H : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
        exact_mod_cast CubeData.shift_bound hc i
    _ = _ := by simp
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := phase τ c x)).trans ?_
  rw [Real.norm_eq_abs, he, abs_mul, abs_mul, Finset.abs_prod, abs_div,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity : 0 ≤ ((j - 1).factorial : ℝ)),
    abs_of_pos (pow_pos hy' j), div_pow]
  simp only [abs_neg]
  calc
    _ ≤ (|τ| * (H : ℝ) ^ j) * (((j - 1).factorial : ℝ) / X ^ j) := by
      gcongr
      exact hy.1
    _ = _ := by ring

private theorem realFactor_sub_one {j H : ℕ} {X τ : ℝ} {c : CubeTuple j}
    (hj : 1 ≤ j) (hX : 1 ≤ X) (hH : (H : ℝ) ≤ X + 1)
    (hc : c ∈ CubeFactorsSpec.positiveCubes j H) :
    ‖realFactor X τ c - 1‖ ≤ ((j - 1).factorial : ℝ) * (|τ| * ((H : ℝ) / X) ^ j) := by
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hX₂ : X ≤ 2 * X := by linarith
  have hCont : ContinuousOn (oscillation τ c) (Set.uIcc X (2 * X)) := by
    rw [Set.uIcc_of_le hX₂]
    exact CubePhase.continuousOn_oscillation hXp hc τ
  have hInt := hCont.intervalIntegrable (μ := volume)
  have hOne : (∫ _ in X..2 * X, (1 : ℂ)) = (X : ℂ) := by
    rw [intervalIntegral.integral_const, two_mul, add_sub_cancel_right, Complex.real_smul, mul_one]
  have hEq : realFactor X τ c - 1 =
      (X : ℂ)⁻¹ * ∫ x in X..2 * X, (oscillation τ c x - 1) := by
    rw [intervalIntegral.integral_sub hInt intervalIntegrable_const, hOne, mul_sub,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hXp.ne')]
    rfl
  rw [hEq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXp]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x hx => oscillation_bound hj hX hH hc (by
      rw [Set.uIoc_of_le hX₂] at hx
      exact ⟨hx.1.le, hx.2⟩))) (inv_nonneg.mpr hXp.le)).trans_eq ?_
  rw [two_mul, add_sub_cancel_right, abs_of_pos hXp, mul_comm _ X, ← mul_assoc,
    inv_mul_cancel₀ hXp.ne', one_mul]

private theorem eventually_small_phase (A : ℝ) (j : ℕ) (hj : A < j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      ((j - 1).factorial : ℝ) * (X ^ A * (Real.log X / X) ^ j) ≤ ε := by
  have ht := (isLittleO_log_rpow_rpow_atTop (j : ℝ) (sub_pos.mpr hj)).bound
    (show 0 < ε / ((j - 1).factorial : ℝ) by positivity)
  filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with X hb hX
  have hp : 0 < X := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hX) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), Real.rpow_natCast] at hb
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (pow_pos hp _), ← mul_assoc]
  have hfac : ((j - 1).factorial : ℝ) * (ε / ((j - 1).factorial : ℝ)) = ε := by
    field_simp
  calc
    _ = (((j - 1).factorial : ℝ) * X ^ A) * Real.log X ^ j := rfl
    _ ≤ (((j - 1).factorial : ℝ) * X ^ A) *
        (ε / ((j - 1).factorial : ℝ) * X ^ ((j : ℝ) - A)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      rw [show (((j - 1).factorial : ℝ) * X ^ A) *
        (ε / ((j - 1).factorial : ℝ) * X ^ ((j : ℝ) - A)) =
        (((j - 1).factorial : ℝ) * (ε / ((j - 1).factorial : ℝ))) *
          (X ^ A * X ^ ((j : ℝ) - A)) by ring,
        hfac, ← Real.rpow_add hp,
        show A + ((j : ℝ) - A) = (j : ℝ) by ring, Real.rpow_natCast]

theorem short_factor : ShortFactorSpec.shortFactorStatement := by
  classical
  intro A C j hAj hj ε hε
  filter_upwards [FactorSeparation.separation j hj A C (ε / 2) (by positivity),
    eventually_small_phase A j (by linarith) (show 0 < ε / 2 by positivity),
    eventually_ge_atTop (1 : ℝ)] with X hsep hsmall hX
  intro f a hf hmul hq hτ z hz H c hH hc
  have hXp : 0 < X := by linarith
  have hH' : (H : ℝ) ≤ X + 1 := by linarith [Real.log_le_sub_one_of_pos hXp]
  have hlevel : ((a.xi.level : ℕ) : ℝ) ≤ modelLog X ^ C := by
    rwa [← a.xi.primitive]
  have hτ' : |a.tau| ≤ 3 * X ^ A := hτ.trans (by linarith [Real.rpow_nonneg hXp.le A])
  have hZ : ¬ ModelSpec.ZeroOnPositive f := fun h => by
    have h₁ := h 1 Nat.one_pos
    rw [hmul.1] at h₁
    exact one_ne_zero h₁
  have hs := hsep a.xi.character a.xi.primitive hlevel f hf hmul.2 hmul.1
    a.tau hτ' z hz H c hH' hc
  simp only [ModelSpec.model, ite_eq_right hZ]
  let P := ∏ p : PadicSpec.cutoffPrimes (modelCutoff X),
      @CubeFactorsSpec.localCubeIntegral j p.val.val ⟨p.val.property⟩
        (@CubeFactorsSpec.localFactor _ a.xi.character f a.tau
          p.val.val ⟨p.val.property⟩ (z p.val.val)) c
  have hP : ‖P‖ ≤ 1 := by
    dsimp only [P]
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro p _
    have hp : p.val.val ∈ primesUpTo (modelCutoff X) := by
      obtain ⟨r, _, hr⟩ := Finset.mem_map.mp p.property
      exact (congrArg Subtype.val hr) ▸ r.property
    let : Fact p.val.val.Prime := ⟨p.val.property⟩
    exact (CubeFactors.local_cube_bound a.xi.character f hf a.tau
      p.val.val (z p.val.val) (hz _ hp) c).2
  have hI : ‖realFactor X a.tau c - 1‖ ≤ ε / 2 :=
    (realFactor_sub_one (by omega) hX hH' hc).trans (le_trans (by gcongr) hsmall)
  change ‖_ - P‖ ≤ ε
  refine (norm_sub_le_norm_sub_add_norm_sub _ (realFactor X a.tau c * P) P).trans ?_
  have hdiff : ‖realFactor X a.tau c * P - P‖ ≤ ε / 2 := by
    rw [← sub_one_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hP).trans hI
  exact (add_le_add hs hdiff).trans_eq (by ring)

end
end OrdinaryV89.ShortFactor
