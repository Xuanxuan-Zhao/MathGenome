import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_05
import MathGenome.Internal.RealAnalysis.D11.Ch15.RNSignedComplex

open MeasureTheory
universe u

namespace JointAnalysis.AN03.C03_05

private theorem unique_class {X : Type u} [MeasurableSpace X] {K : Type} [RCLike K]
    (μ : Measure X) (ν : VectorMeasure X K) (f : X → K) (hf : Integrable f μ)
    (hr : ∀ E, MeasurableSet E → ν E = ∫ x in E, f x ∂μ)
    (hv : ∀ E, MeasurableSet E → ν.variation E = ∫⁻ x in E, ENNReal.ofReal ‖f x‖ ∂μ)
    (hu : ∀ k : X → K, Integrable k μ →
      (∀ E, MeasurableSet E → ν E = ∫ x in E, k x ∂μ) → f =ᵐ[μ] k) :
    ∃! h : Lp K 1 μ, ∀ E, MeasurableSet E →
      (ν E = ∫ x in E, h x ∂μ) ∧
      (ν.variation E = ∫⁻ x in E, ENNReal.ofReal ‖h x‖ ∂μ) := by
  have hmem := memLp_one_iff_integrable.mpr hf
  refine ⟨hmem.toLp f, ?_, ?_⟩
  · intro E hE
    have he := ae_restrict_of_ae (s := E) hmem.coeFn_toLp.symm
    refine ⟨(hr E hE).trans (integral_congr_ae he), (hv E hE).trans ?_⟩
    apply lintegral_congr_ae
    exact he.mono fun x hx => congrArg (fun z : K => ENNReal.ofReal ‖z‖) hx
  · intro k hk
    have hi := memLp_one_iff_integrable.mp (Lp.memLp k)
    exact Lp.ext ((hu k hi fun E hE => (hk E hE).1).symm.trans hmem.coeFn_toLp.symm)

theorem rn_signed : Specs.JointAnalysis.AN03.C03_05.rn_signed := by
  intro X _ μ _ ν hac
  obtain ⟨f, _, hf, hr, hv, hu⟩ := D11.Ch15.RNSignedComplex.rn_signed μ ν hac
  exact unique_class μ ν f hf hr hv hu

theorem rn_complex : Specs.JointAnalysis.AN03.C03_05.rn_complex := by
  intro X _ μ _ ν hac
  obtain ⟨f, _, hf, hr, hv, hu⟩ := D11.Ch15.RNSignedComplex.rn_complex μ ν hac
  exact unique_class μ ν f hf hr hv hu

end JointAnalysis.AN03.C03_05
