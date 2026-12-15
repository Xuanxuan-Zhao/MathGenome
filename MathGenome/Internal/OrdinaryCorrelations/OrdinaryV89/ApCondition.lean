import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCondition
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter
open scoped Topology ENNReal ComplexConjugate

namespace OrdinaryV89.ApCondition

theorem closedL2 : Specs.ClosedL2 := by
  intro Ω 𝕜 mΩ _ μ m hm
  exact isClosed_aestronglyMeasurable hm

theorem projection : Specs.Projection := by
  intro Ω 𝕜 mΩ _ μ _ m hm Y hY
  exact (hY.condExpL2_ae_eq_condExp (𝕜 := 𝕜) hm)

theorem indicatorIntegral : Specs.IndicatorIntegral := by
  intro Ω 𝕜 mΩ _ μ _ m hm Y hY
  exact ⟨integrable_condExp, stronglyMeasurable_condExp, fun _ hA =>
    setIntegral_condExp hm hY hA⟩

theorem uniqueness : Specs.Uniqueness := by
  intro Ω 𝕜 mΩ _ μ _ m hm Y Z hY hZ hZm hInt
  exact ae_eq_condExp_of_forall_setIntegral_eq hm hY
    (fun _ _ _ => hZ.integrableOn) (fun A hA _ => hInt A hA) hZm

theorem linearity : Specs.Linearity := by
  intro Ω 𝕜 mΩ _ μ _ m hm a b Y Z hY hZ
  exact (condExp_add (hY.smul a) (hZ.smul b) m).trans
    ((condExp_smul a Y m).add (condExp_smul b Z m))

theorem monotonicity : Specs.Monotonicity := by
  intro Ω mΩ μ _ m hm Y Z hY hZ h
  exact condExp_mono hY hZ h

theorem tower : Specs.Tower := by
  intro Ω 𝕜 mΩ _ μ _ m n hmn hn Y hY
  exact condExp_condExp_of_le hmn hn

theorem pullOut : Specs.PullOut := by
  intro Ω 𝕜 mΩ _ μ _ m hm Y Z hY hZ hBound
  obtain ⟨C, hC⟩ := hBound
  have hProd := hY.bdd_mul (hZ.mono hm) hC
  exact ⟨hProd, condExp_bilin_of_aestronglyMeasurable_left
    (ContinuousLinearMap.mul ℝ 𝕜) hZ hProd hY⟩

theorem normBound : Specs.NormBound := by
  intro Ω 𝕜 mΩ _ μ _ m hm Y hY
  exact norm_condExp_le Y

theorem l1Contraction : Specs.L1Contraction := by
  intro Ω 𝕜 mΩ _ μ _ m hm Y Z hY hZ
  have hEq := condExp_sub hY hZ m
  calc
    (∫ x, ‖μ[Y | m] x - μ[Z | m] x‖ ∂μ) = ∫ x, ‖μ[Y - Z | m] x‖ ∂μ :=
      integral_congr_ae (hEq.mono fun _ hx => congrArg norm hx.symm)
    _ ≤ ∫ x, ‖Y x - Z x‖ ∂μ := integral_norm_condExp_le (Y - Z)

theorem truncationExtension : Specs.TruncationExtension := by
  intro Ω 𝕜 mΩ _ μ _ m hm Y hY
  let _ : MeasurableSpace Ω := mΩ
  classical
  have hv (n : ℕ) : ∀ x,
      Specs.truncate Y n x = if ‖Y x‖ ≤ (n : ℝ) then Y x else 0 := by
    intro x
    rfl
  have hmeas (n : ℕ) : AEStronglyMeasurable (Specs.truncate Y n) μ :=
    hY.aestronglyMeasurable.indicator₀
      (nullMeasurableSet_le hY.aestronglyMeasurable.norm.aemeasurable aemeasurable_const)
  have htr (n : ℕ) : MemLp (Specs.truncate Y n) 2 μ := by
    apply MemLp.of_bound (hmeas n) (n : ℝ)
    exact Filter.Eventually.of_forall fun x => by
      rw [hv n x]
      split
      · assumption
      · simp
  refine ⟨htr, ?_⟩
  have hlim : Tendsto (fun n => ∫ x, ‖Specs.truncate Y n x - Y x‖ ∂μ) atTop (𝓝 0) := by
    simpa only [Pi.sub_apply, Pi.zero_apply, integral_zero] using
      (tendsto_integral_of_dominated_convergence (f := (0 : Ω → ℝ)) (fun x => ‖Y x‖)
        (fun n => ((hmeas n).sub hY.aestronglyMeasurable).norm) hY.norm
        (fun n => Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _), Pi.sub_apply, hv n x]
          split
          · simp
          · simp)
        (Filter.Eventually.of_forall fun x => by
          apply tendsto_const_nhds.congr'
          obtain ⟨N, hN⟩ := exists_nat_ge ‖Y x‖
          filter_upwards [eventually_ge_atTop N] with n hn
          rw [Pi.sub_apply, hv n x, ite_eq_left (hN.trans (by exact_mod_cast hn)),
            sub_self, norm_zero, Pi.zero_apply]))
  refine squeeze_zero ?_ ?_ hlim
  · intro n
    exact integral_nonneg fun _ => norm_nonneg _
  intro n
  have hp := projection m hm (Specs.truncate Y n) (htr n)
  calc
    _ = ∫ x, ‖μ[Specs.truncate Y n | m] x - μ[Y | m] x‖ ∂μ :=
      integral_congr_ae (hp.mono fun x hx => congrArg (fun y => ‖y - μ[Y | m] x‖) hx)
    _ ≤ _ := l1Contraction m hm _ Y ((htr n).integrable one_le_two) hY

private theorem integrable_pointwise_inner {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {μ : Measure Ω} {Y Z : Ω → 𝕜} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    Integrable (fun x => inner 𝕜 (Y x) (Z x)) μ := by
  refine (L2.integrable_inner (𝕜 := 𝕜) (hY.toLp Y) (hZ.toLp Z)).congr ?_
  filter_upwards [hY.coeFn_toLp, hZ.coeFn_toLp] with x hx hy
  rw [hx, hy]

theorem conditionalOrthogonality : Specs.ConditionalOrthogonality := by
  intro Ω 𝕜 mΩ _ μ _ k n hkn hn Y Z hY hZ hZm
  let _ : MeasurableSpace Ω := mΩ
  let W := Y - μ[Y | n]
  have hW : MemLp W 2 μ := hY.sub (hY.condExp one_le_two)
  have hW0 : μ[W | n] =ᵐ[μ] 0 := by
    refine (condExp_sub (hY.integrable one_le_two) integrable_condExp n).trans ?_
    rw [condExp_of_stronglyMeasurable hn stronglyMeasurable_condExp integrable_condExp, sub_self]
  have hProd : Integrable (fun x => conj (Z x) * W x) μ := by
    simpa only [RCLike.inner_apply'] using integrable_pointwise_inner hZ hW
  have hZconj : AEStronglyMeasurable[n] (fun x => conj (Z x)) μ :=
    RCLike.continuous_conj.comp_aestronglyMeasurable hZm
  have hz := condExp_bilin_of_aestronglyMeasurable_left
    (ContinuousLinearMap.mul ℝ 𝕜) hZconj hProd (hW.integrable one_le_two)
  have hn_zero : μ[(fun x => conj (Z x) * W x) | n] =ᵐ[μ] 0 := by
    refine hz.trans ?_
    filter_upwards [hW0] with x hx
    have hx' : μ[W | n] x = 0 := hx
    simp [hx']
  simp only [RCLike.inner_apply']
  exact (condExp_condExp_of_le hkn hn).symm.trans
    ((condExp_congr_ae hn_zero).trans (EventuallyEq.of_eq condExp_zero))

theorem conditionalPredictionError : Specs.ConditionalPredictionError := by
  intro Ω 𝕜 mΩ _ μ _ k n hkn hn Y Z hY hZ hZm
  let _ : MeasurableSpace Ω := mΩ
  let P := μ[Y | n]
  let U := Y - P
  let V := P - Z
  let A := fun x => ‖U x‖ ^ 2
  let B := fun x => ‖V x‖ ^ 2
  let I := fun x => inner 𝕜 (V x) (U x)
  let C := fun x => RCLike.re (I x)
  have hP : MemLp P 2 μ := hY.condExp one_le_two
  have hU : MemLp U 2 μ := hY.sub hP
  have hV : MemLp V 2 μ := hP.sub hZ
  have hA : Integrable A μ := hU.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hB : Integrable B μ := hV.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hI : Integrable I μ := integrable_pointwise_inner hV hU
  have hmV : AEStronglyMeasurable[n] V μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.sub hZm
  have hI0 : μ[I | k] =ᵐ[μ] 0 := conditionalOrthogonality k n hkn hn Y V hY hV hmV
  let T : 𝕜 →L[ℝ] ℝ := RCLike.reCLM
  have hC : Integrable C μ := T.integrable_comp hI
  have hC0 : μ[C | k] =ᵐ[μ] 0 := by
    refine (T.comp_condExp_comm (m := k) hI).symm.trans ?_
    filter_upwards [hI0] with x hx
    change T (μ[I | k] x) = 0
    rw [hx, Pi.zero_apply, map_zero]
  have hExpansion : (fun x => ‖Y x - Z x‖ ^ 2) = (A + B) + (2 : ℝ) • C := by
    funext x
    have hx : Y x - Z x = V x + U x := by
      dsimp [V, U]
      abel
    rw [hx, norm_add_sq (𝕜 := 𝕜)]
    change B x + 2 * C x + A x = A x + B x + 2 * C x
    ring
  rw [hExpansion]
  refine (condExp_add (hA.add hB) (hC.smul (2 : ℝ)) k).trans ?_
  filter_upwards [condExp_add hA hB k, condExp_smul (2 : ℝ) C k, hC0] with x hx hy hz
  change (μ[A + B | k] + μ[(2 : ℝ) • C | k]) x = (μ[A | k] + μ[B | k]) x
  rw [Pi.add_apply, hx, hy, Pi.smul_apply, hz, Pi.zero_apply, smul_zero, add_zero]

theorem conditionalPythagoras : Specs.ConditionalPythagoras := by
  intro Ω 𝕜 mΩ _ μ _ k m n hkm hmn hn Y hY
  let _ : MeasurableSpace Ω := mΩ
  have hZ := hY.condExp (m := m) one_le_two
  have hZm := stronglyMeasurable_condExp (m := m) (μ := μ) (f := Y)
  have hEq := conditionalPredictionError k n (hkm.trans hmn) hn Y (μ[Y | m])
    hY hZ (hZm.aestronglyMeasurable.mono hmn)
  filter_upwards [hEq] with x hx
  rw [Pi.add_apply] at hx
  exact sub_eq_iff_eq_add.mpr (hx.trans (add_comm _ _))

end OrdinaryV89.ApCondition
