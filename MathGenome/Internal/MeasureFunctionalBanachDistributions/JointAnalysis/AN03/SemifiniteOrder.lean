import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.SemifiniteOrder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory D11.Ch20.PairingNormEndpoint
universe u
namespace JointAnalysis.AN03.SemifiniteOrder

/-- On a finite positive part of the strict violation set, the integrable
difference has positive integral because its support contains that part. -/
theorem ae_le_of_setIntegral_le :
    Specs.JointAnalysis.AN03.SemifiniteOrder.ae_le_of_setIntegral_le.{u} := by
  intro X _ μ hμ u v hu hv bu bv htest
  obtain ⟨C, hC⟩ := bu
  obtain ⟨D, hD⟩ := bv
  rw [ae_iff]
  simp only [not_le]
  by_contra h
  obtain ⟨E, hsub, hE, hpos, hfin⟩ :=
    exists_finite_positive_subset hμ (measurableSet_lt hv hu) (pos_iff_ne_zero.mpr h)
  have iu := IntegrableOn.of_bound hfin hu.aestronglyMeasurable C (ae_of_all _ hC)
  have iv := IntegrableOn.of_bound hfin hv.aestronglyMeasurable D (ae_of_all _ hD)
  have hnn : 0 ≤ᵐ[μ.restrict E] (fun x => u x - v x) :=
    (ae_restrict_mem hE).mono fun _ hx => sub_nonneg.mpr (le_of_lt (hsub hx))
  have hp : 0 < ∫ x in E, u x - v x ∂μ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hnn (iu.sub iv)).mpr
    exact hpos.trans_le (measure_mono fun _ hx => ⟨(sub_pos.mpr (hsub hx)).ne', hx⟩)
  rw [integral_sub iu iv] at hp
  exact (sub_pos.mp hp).not_ge (htest E hE hfin)

theorem ae_le_of_L1_tests :
    Specs.JointAnalysis.AN03.SemifiniteOrder.ae_le_of_L1_tests.{u} := by
  intro X _ μ hμ u v hu hv bu bv htest
  refine ae_le_of_setIntegral_le hμ hu hv bu bv ?_
  intro E hE hfin
  let f := indicatorConstLp 1 hE hfin.ne (1 : ℝ)
  have hf : ⇑f =ᵐ[μ] E.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x := by
    filter_upwards [hf] with x hx
    rw [hx]
    by_cases h : x ∈ E <;> simp [h]
  have pair (w : X → ℝ) : (∫ x, f x * w x ∂μ) = ∫ x in E, w x ∂μ := by
    rw [← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx]
    by_cases h : x ∈ E <;> simp [h]
  rw [← pair u, ← pair v]
  exact htest f hnonneg

end JointAnalysis.AN03.SemifiniteOrder
