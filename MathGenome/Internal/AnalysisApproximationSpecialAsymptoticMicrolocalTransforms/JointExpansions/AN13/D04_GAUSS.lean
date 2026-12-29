import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Quadrature
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D04_GAUSS
import MathGenome.Internal.NumericalAnalysis.NumAnalysis206.Quadrature.Gaussian

namespace JointExpansions.AN13.Quadrature

/-- Gaussian quadrature and optimality for the adaptive point information model. -/
theorem gaussian_quadrature : Spec.gaussianQuadrature := by
  intro μ _ n hn hm hs
  obtain ⟨hiff, hgauss⟩ := NumAnalysis206.Quadrature.gaussian_quadrature μ n hn hm
  have hG := hiff.mpr hs
  obtain ⟨π, hπ, huniq, x, hx, hprod, hroots, hsimple, hloc, hw, hex, hopt⟩ :=
    hgauss hG
  refine ⟨hG, ⟨π, hπ, huniq, x, hx, hprod, hroots, hsimple, hloc,
    fun i => (hw i).2, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hex p hp
  · intro q output h
    apply hopt q output
    intro p hp
    exact h _ ⟨p, hp, rfl⟩

end JointExpansions.AN13.Quadrature
