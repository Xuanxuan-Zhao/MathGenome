import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Bicommutant

namespace IndexGeometry.AN10.C05.Spec
open IndexGeometry.AN10.Star.Spec
universe u

def vectorPredicateType := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], Set (Operator H) → H → Prop

def Separating : vectorPredicateType.{u} :=
  fun _ _ _ _ S ξ => ∀ T ∈ S, T ξ = 0 → T = 0

def CyclicVector : vectorPredicateType.{u} :=
  fun _ _ _ _ S ξ => Dense ((fun T : Operator _ => T ξ) '' S)

def separatingIffCyclicCommutant : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M → ∀ ξ : H,
    Separating H M ξ ↔ CyclicVector H (Set.centralizer (M : Set (Operator H))) ξ

def cyclicIffSeparatingCommutant : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M → ∀ ξ : H,
    CyclicVector H M ξ ↔ Separating H (Set.centralizer (M : Set (Operator H))) ξ

end IndexGeometry.AN10.C05.Spec
