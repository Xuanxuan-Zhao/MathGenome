import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.WeightedModulus
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section
namespace JointExpansions.AN13
open Polynomial

def weightedPolyDerivative {𝕂 : Type*} [RCLike 𝕂] (r : ℕ) (P : 𝕂[X]) :
    C(SymmInterval, 𝕂) :=
  ⟨fun z => (endpointWeight z.val : 𝕂) ^ r *
    ((derivative^[r] P).eval (z.val : 𝕂)),
   ((RCLike.continuous_ofReal.comp
     (continuous_const.sub (continuous_subtype_val.pow 2)).sqrt).pow r).mul
     ((derivative^[r] P).continuous.comp
       (RCLike.continuous_ofReal.comp continuous_subtype_val))⟩

def Expected.weightedDifference : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
    ∀ {𝕂 : Type*} [RCLike 𝕂] (P : 𝕂[X]) (t : ℝ), 0 < t →
      weightedModulus r (intervalRestrict 𝕂 (-1) 1 P) t ≤
        C * t ^ r * ‖weightedPolyDerivative r P‖
end JointExpansions.AN13
