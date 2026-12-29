import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U967.Projection
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.IntegralOperators.VolterraTraceCounterexample

/-! R057-D16-967. Projection onto constants on the full real L² space. -/
open MeasureTheory Set
open ExpandedFA.IntegralOperators.VolterraTraceCounterexample
open ExpandedFA.IntegralOperators.VolterraTraceCounterexample.Spec

namespace NotesR057.D16.U967

local notation "e₁" => Lp.const 2 intervalMeasure (1 : ℝ)

theorem unitConstant_norm : ‖e₁‖ = 1 := by
  rw [Lp.norm_const' 2 intervalMeasure (1 : ℝ) (by norm_num) (by norm_num)]
  simp [measureReal_def, intervalMeasure, Real.volume_Ioo]

private lemma inner_constant (f : Space ℝ) :
    inner ℝ e₁ f = ∫ t, f t ∂intervalMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 intervalMeasure (1 : ℝ)] with t ht
  rw [ht]
  simp

theorem volterra_projection (f : Space ℝ) :
    (VolterraValue ℝ + ContinuousLinearMap.adjoint (VolterraValue ℝ)) f =
      inner ℝ e₁ f • e₁ := by
  have hf : IntegrableOn (⇑f) (Ioc 0 1) volume := by
    rw [IntegrableOn, ← intervalMeasure_eq_Ioc]
    exact (Lp.memLp f).integrable (by norm_num)
  rw [add_apply, inner_constant]
  apply Lp.ext
  refine (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [integral_formula ℝ f, adjoint_formula ℝ f,
    Lp.coeFn_const 2 intervalMeasure (1 : ℝ),
    ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
    with x hv ha hc hx
  unfold volterra at ha
  simp only [Pi.add_apply, Pi.smul_apply, hv, hc, Function.const_apply,
    smul_eq_mul, mul_one]
  rw [ha, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    congrArg (fun μ : Measure ℝ => ∫ t, f t ∂μ) intervalMeasure_eq_Ioc]
  have hu := Ioc_union_Ioc_eq_Ioc hx.1.le hx.2.le
  rw [← hu] at hf ⊢
  exact (setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.mono_set subset_union_left) (hf.mono_set subset_union_right)).symm

theorem volterra_diagonal (f : Space ℝ) :
    2 * inner ℝ f (VolterraValue ℝ f) = |inner ℝ e₁ f| ^ 2 := by
  have h := congrArg (fun g : Space ℝ => inner ℝ f g) (volterra_projection f)
  rw [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm f (VolterraValue ℝ f), inner_smul_right, real_inner_comm e₁ f] at h
  rw [two_mul, sq_abs, sq]
  exact h

end NotesR057.D16.U967
