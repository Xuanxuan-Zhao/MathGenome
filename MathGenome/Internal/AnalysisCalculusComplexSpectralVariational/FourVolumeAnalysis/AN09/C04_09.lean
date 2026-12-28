import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Momentum

open Set MeasureTheory ExpandedFA.Unbounded ExpandedFA.Unbounded.IntervalDerivative
open ExpandedFA.Sobolev.OneDimensional
namespace FourVolumeAnalysis.AN09
open BoundarySpec

private lemma identifyAC (u : H1) (f : ℝ → ℂ) (h : admissible (baseLp u) f) :
    PrimitiveRepresentative u f ∧ (u ∈ zeroBoundary ↔ f 0 = 0 ∧ f 1 = 0) := by
  have hc : ContinuousOn f (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using h.2.1.continuousOn
  have hi := IntervalAC.identify u f hc h.1
  exact ⟨hi.1, hi.2.2⟩

private lemma domainAC (v : L2) (P : H1 → Prop) (Q : (ℝ → ℂ) → Prop)
    (h : ∀ u f, admissible (baseLp u) f → (P u ↔ Q f)) :
    (∃ u : H1, baseLp u = v ∧ P u) ↔ ∃ f, admissible v f ∧ Q f := by
  constructor
  · rintro ⟨u,rfl,hu⟩
    obtain ⟨f,hf,hac,hd,_⟩ := IntervalAC.forward u
    exact ⟨f,⟨hf,hac,hd⟩,(h u f ⟨hf,hac,hd⟩).mp hu⟩
  · rintro ⟨f,hf,hq⟩
    obtain ⟨u,rfl,_⟩ := IntervalAC.converse v f hf.1 hf.2.1 hf.2.2
    exact ⟨u,rfl,(h u f hf).mpr hq⟩

theorem firstDerivative : BoundarySpec.firstDerivative := by
  refine ⟨IntervalAC.unique, Momentum.properties, Momentum.lines, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [domains.1]
    refine Iff.trans ?_ (domainAC v (fun u => u ∈ zeroBoundary)
      (fun f => f 0 = 0 ∧ f 1 = 0) fun u f hf => (identifyAC u f hf).2)
    exact ⟨fun ⟨u,hu,he⟩ => ⟨u,he,hu⟩, fun ⟨u,he,hu⟩ => ⟨u,hu,he⟩⟩
  · intro v
    rw [domains.2]
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨f,hf,hac,hd,_⟩ := IntervalAC.forward u
      exact ⟨f,hf,hac,hd⟩
    · rintro ⟨f,hf,hac,hd⟩
      obtain ⟨u,hu,_⟩ := IntervalAC.converse v f hf hac hd
      exact ⟨u,hu⟩
  · intro v w f hf hw
    obtain ⟨u,rfl,rfl⟩ := pair_of_graph (T := maximal) le_rfl hw
    have hd := representative_derivative u f (identifyAC u f hf).1
    have he : lineFunction (derivativeLp u) =ᵐ[volume.restrict (Ioo 0 1)] deriv f := by
      filter_upwards [hd] with t ht using ht.deriv.symm
    apply represents_lineFunction_ae
    filter_upwards [Lp.coeFn_smul (-Complex.I) (derivativeLp u),
      represents_of_lineFunction_ae _ he] with t ht h
    rw [ht, Pi.smul_apply, h, smul_eq_mul]
  · intro z hz
    refine ⟨phase_extension z, LinearPMap.domRestrict_le,
      ⟨phase_dense z, (phase_adjoint_equality z hz).symm⟩, ?_⟩
    intro v
    rw [phase_domain]
    apply domainAC
    intro u f hf
    obtain ⟨h₀,h₁⟩ := trace_rep u f (identifyAC u f hf).1
    rw [boundaryCondition_iff, h₀, h₁]
  · intro T
    constructor
    · intro h
      obtain ⟨θ,_,he⟩ := (classification T).mp h
      exact ⟨_,Complex.norm_exp_ofReal_mul_I θ,he⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨phase_extension z, phase_dense z, (phase_adjoint_equality z hz).symm⟩

end FourVolumeAnalysis.AN09
