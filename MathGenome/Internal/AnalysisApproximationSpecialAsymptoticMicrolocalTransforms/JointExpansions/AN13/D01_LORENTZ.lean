import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_LORENTZ
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.BasisLorentz
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.StrongTail
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D01_HAAR_BASIS

namespace JointExpansions.AN13
open Grid
universe u v w

theorem nonlinearRates : Specs.JointExpansions.AN13.nonlinearRates.{u,v,w} :=
  ⟨basisLorentz, basisLorentzWeak, strongTail⟩

theorem haarNonlinearRates : Specs.JointExpansions.AN13.haarNonlinearRates := by
  intro α hα q
  obtain ⟨C, D, hC, hD, bounds⟩ := basisLorentz.{0,0,0} α hα q
  refine ⟨C, D, hC, hD, ?_⟩
  intro d 𝕜 inst
  letI : Countable (Cube d) :=
    Function.Surjective.countable (f := fun p : Σ j, Index d j => Cube.mk p.1 p.2)
      (fun x => ⟨⟨x.level, x.index⟩, rfl⟩)
  obtain ⟨b, hb, _⟩ := haarBasis d 𝕜
  refine ⟨b, hb, ?_⟩
  intro f
  refine ⟨exists_coeffRearrangement b f, ?_, ?_⟩
  · intro c hc
    exact ⟨bounds b f c hc, basisLorentzWeak α hα b f c hc⟩
  · intro τ hτ
    exact strongTail b f α τ hα hτ

end JointExpansions.AN13
