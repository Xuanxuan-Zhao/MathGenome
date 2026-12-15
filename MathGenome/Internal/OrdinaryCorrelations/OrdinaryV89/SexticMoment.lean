import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticMoment
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticUpperEnergy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTrigger
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticLowerEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticUpperEnergy
namespace OrdinaryV89.SexticMoment

open LocalUniformity.Eisenstein LocalUniformity.Eisenstein.CompletedSpec
open SexticDyadicWeights.Spec Filter
open scoped ContDiff

noncomputable section

open private exclusions_valid symbol_one from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticLowerEnergy

private def complexWeight (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hs : Function.support w ⊆ Set.Icc (1 / 2 : ℝ) 2) :
    SexticEnergy.Spec.weightValue :=
  ⟨Complex.ofRealCLM ∘ w, Complex.ofRealCLM.contDiff.comp hw, fun x hx =>
    hs (fun h => hx (by simp [h]))⟩

private theorem complexWeight_bounds {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hs : Function.support w ⊆ Set.Icc (1 / 2 : ℝ) 2) {B : ℕ → ℝ}
    (hB : ∀ j i : ℕ, i ≤ j → ∀ x : ℝ, ‖iteratedDeriv i w x‖ ≤ B j) :
    SexticEnergy.Spec.weightBoundsValue B (complexWeight w hw hs) := by
  intro j x _
  refine ⟨((complexWeight w hw hs).property.1.of_le (by simp)).contDiffAt, fun i hi => ?_⟩
  change ‖iteratedFDeriv ℝ i (Complex.ofRealLI ∘ w) x‖ ≤ B j
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hw.contDiffAt (by simp),
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hB j i hi x

private theorem idealSum_at_one {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (W : SexticEnergy.Spec.weightValue) (D : PositiveScale) :
    SexticEnergy.Spec.idealSumValue ψ v W D 1 =
      ∑' I : StarredIdeal ψ, twist ψ v I * W.val ((idealNorm I.val : ℝ) / D.val) := by
  classical
  let e : SquarefreeGoodIdeal (SexticInverseSeriesSpec.excludedIdeals ψ) ≃ StarredIdeal ψ :=
    { toFun := fun I => ⟨I.val.val, I.val.property, I.property⟩
      invFun := fun I => ⟨⟨I.val, I.property.1⟩, I.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq (fun I => twist ψ v I * W.val ((idealNorm I.val : ℝ) / D.val))]
  unfold SexticEnergy.Spec.idealSumValue
  congr 1
  funext I
  simp only [symbol_one (exclusions_valid ψ) I.val.val I.val.property, star_one, mul_one]
  rfl

private theorem energy_upper_lt_lower (C : ℝ) (hC : 0 < C) :
    ∃ R : ℝ, ∀ d ≥ R, 2 ≤ d ∧
      C * d ^ (1 / 1000 : ℝ) * (d ^ 2 + d ^ (2 + 1 / 6 - 1 / 300 : ℝ)) ≤
        d ^ (1 / 6 - 1 / 10000 : ℝ) * d ^ 2 := by
  let gap : ℝ := 1 / 300 - 1 / 10000 - 1 / 1000
  have hgap : 0 < gap := by norm_num [gap]
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((eventually_ge_atTop (2 : ℝ)).and
    ((tendsto_rpow_atTop hgap).eventually_ge_atTop (2 * C)))
  refine ⟨R, fun d hd => ?_⟩
  obtain ⟨hd₂, hlarge⟩ := hR d hd
  have hd₀ : 0 < d := by linarith
  have hd₁ : 1 ≤ d := by linarith
  have hpow : d ^ (2 : ℕ) ≤ d ^ (2 + 1 / 6 - 1 / 300 : ℝ) := by
    rw [← Real.rpow_natCast d 2]
    apply Real.rpow_le_rpow_of_exponent_le hd₁
    norm_num
  refine ⟨hd₂, ?_⟩
  calc
    _ ≤ C * d ^ (1 / 1000 : ℝ) * (2 * d ^ (2 + 1 / 6 - 1 / 300 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = (2 * C) * d ^ ((1 / 1000 : ℝ) + (2 + 1 / 6 - 1 / 300)) := by
      rw [Real.rpow_add hd₀]
      ring
    _ ≤ d ^ gap * d ^ ((1 / 1000 : ℝ) + (2 + 1 / 6 - 1 / 300)) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = d ^ (1 / 6 - 1 / 10000 : ℝ) * d ^ 2 := by
      rw [← Real.rpow_add hd₀, ← Real.rpow_natCast d 2, ← Real.rpow_add hd₀]
      congr 1
      norm_num [gap]

/-- Close the coefficient argument given the uniform upper bound for the energy. -/
theorem prime_power_coefficients_conditional (upper : SexticUpperEnergy.Spec.upperBound) :
    Spec.primePowerCoefficients := by
  obtain ⟨B, _, m₀, hm₀, trigger⟩ := SexticTrigger.trigger
  obtain ⟨Φ, radial, CΦ, hΦ⟩ := SexticIdeals.radial_majorant_exists
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm q inst ψ v hψ hexception hheight
  by_contra! hfailure
  obtain ⟨N₁, hN₁⟩ := trigger m hm ψ v hψ hexception hheight hfailure
  obtain ⟨_, _, N₂, hN₂⟩ := SexticLowerEnergy.lower_energy ψ v B Φ radial CΦ hΦ
  obtain ⟨C, hC, hupper⟩ := upper ψ hψ v Φ radial CΦ hΦ B (1 / 1000) (by norm_num)
  obtain ⟨R, hR⟩ := energy_upper_lt_lower C hC
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (5 * R)
  let N := max N₁ (max N₂ N₃)
  have hNN : (N₃ : ℝ) ≤ N := by exact_mod_cast (show N₃ ≤ N by dsimp [N]; omega)
  obtain ⟨k, l, _, _, _, hlo, hhi, hw, hs, hb, htrigger⟩ :=
    hN₁ N (le_max_left ..)
  let D : PositiveScale := ⟨scale l, (Real.exp_pos _).trans_le hlo⟩
  let W := complexWeight (weight (scale l) k) hw hs
  have hW : SexticEnergy.Spec.weightBoundsValue B W := complexWeight_bounds hw hs hb
  have hD : R ≤ D.val := by
    change R ≤ scale l
    linarith [Real.add_one_le_exp ((N : ℝ) / 5)]
  obtain ⟨hD₂, hcompare⟩ := hR D.val hD
  have hvalue : D.val * Real.exp (-(5 / 1000000 : ℝ) * N) ≤
      ‖SexticEnergy.Spec.idealSumValue ψ v W D 1‖ := by
    rw [idealSum_at_one, ← show -(5 / 10 ^ 6 : ℝ) = -(5 / 1000000 : ℝ) by norm_num]
    exact htrigger
  have hlower := (hN₂ N (by dsimp [N]; omega) W D hW hlo hhi hvalue).2
  have hlt := (lt_div_iff₀ (pow_pos D.property 2)).mp hlower
  exact (not_lt_of_ge ((hupper W D hW hD₂).trans hcompare)) hlt

end

end OrdinaryV89.SexticMoment

theorem _root_.«OrdinaryV89».«SexticMoment».«prime_power_coefficients» : _root_.«OrdinaryV89».«SexticMoment».«Spec».«primePowerCoefficients» :=
  @_root_.«OrdinaryV89».«SexticMoment».«prime_power_coefficients_conditional» (@_root_.«OrdinaryV89».«SexticUpperEnergy».«upper_bound»)
