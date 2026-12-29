import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ZonalAverage
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.HarmonicBasis

open MeasureTheory Specs.JointExpansions.AN13
namespace JointExpansions.AN16.Funk.Expected

def funkMultipliers : Prop :=
  (∀ l, (legendre l).eval 1 = 1) ∧
  (∀ j, (legendre (2*j+1)).eval 0 = 0) ∧
  (∀ j, (legendre (2*j)).eval 0 = (-1 : ℝ)^j * (4^j)⁻¹ * ((2*j).choose j : ℝ)) ∧
  (∀ l, ∀ f ∈ sphericalHarmonics l, ∀ z, average f z = (Complex.ofReal ((legendre l).eval 0)) * f z) ∧
  ∃ F : H →L[ℂ] H, ‖F‖ ≤ 1 ∧
    (∀ u v, inner ℂ (F u) v = inner ℂ u (F v)) ∧
    (∀ (f : S → ℂ) (hf : MemLp f 2 sphereAreaProb),
      (∀ᵐ z ∂sphereAreaProb, Integrable (fun x => f (includePoint z x)) (arc z)) ∧
      ⇑(F (hf.toLp f)) =ᵐ[sphereAreaProb] average f) ∧
    (∀ l, ∀ u ∈ harmonicL2 l, F u = (Complex.ofReal ((legendre l).eval 0)) • u) ∧
    ∀ u : H, ∃ v : ℕ → H, (∀ l, v l ∈ harmonicL2 l) ∧ HasSum v u ∧
      HasSum (fun l => (Complex.ofReal ((legendre l).eval 0)) • v l) (F u)

end JointExpansions.AN16.Funk.Expected
