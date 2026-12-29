import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompactComposition
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CommutatorSquare

noncomputable section
namespace JointExpansions.AN19.SquareHamiltonExpansion.Expected
open Commutator RealPrincipal.Geometry

def expansion_two : Prop :=
  ∀ {n : ℕ} (p r : Sym n) (z : Phase n),
    CompactComposition.expansion p r 2 z = p z * r z + (-Complex.I) *
      ∑ i, fderiv ℝ p z (Y i) * fderiv ℝ r z (X i)

def hamilton_real : Prop :=
  ∀ {n : ℕ} {q a : Phase n → ℝ} {z : Phase n},
    DifferentiableAt ℝ q z → DifferentiableAt ℝ a z →
    hamilton (fun w => (q w : ℂ)) (fun w => (a w : ℂ)) z = (hamiltonAction q a z : ℂ)

end JointExpansions.AN19.SquareHamiltonExpansion.Expected
