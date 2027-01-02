import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.PositiveLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.LocalCoefficient

namespace IndexGeometry.AN10.C05.Spec
open TraceClass Star.Spec ExpandedFA.TraceIdeals.TraceClassDefinitions
open scoped ComplexOrder
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)}

/-- Positive values are real, so the scalar supremum uses the real order. -/
def preservesSuprema (φ : M →L[ℂ] ℂ) : Prop :=
  ∀ (ι : Type v) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] (A : ι → M),
    (∀ i, 0 ≤ (A i).val) → Monotone (fun i => (A i).val) →
    (∃ C : ℝ, ∀ i, ‖A i‖ ≤ C) →
    ∀ a : M, IsLUB (Set.range fun i => (A i).val) a.val →
      IsLUB (Set.range fun i => (φ (A i)).re) (φ a).re

def completelyAdditive (φ : M →L[ℂ] ℂ) : Prop :=
  ∀ (ι : Type v) (P : ι → M), (∀ i, IsStarProjection (P i)) →
    Pairwise (fun i j => P i * P j = 0) →
    ∀ a : M, IsLUB (Set.range fun F : Finset ι => (∑ i ∈ F, P i).val) a.val →
      HasSum (fun i => φ (P i)) (φ a)

/-- Include the algebra's own universe as well as any given index universe. -/
def normality : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ φ : M →L[ℂ] ℂ, (∀ x : M, 0 ≤ φ (star x * x)) →
    let N := isNormalFunctional H M φ.toLinearMap
    (N ↔ ∃ s : S₁ H, (op s).IsPositive ∧ ∀ x : M, φ x = trace (x.val * op s)) ∧
    (N ↔ preservesSuprema.{u,u} φ ∧ preservesSuprema.{u,v} φ) ∧
    (N ↔ completelyAdditive.{u,u} φ ∧ completelyAdditive.{u,v} φ)
end IndexGeometry.AN10.C05.Spec
