import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Reduced
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Reiter

namespace IndexGeometry.AN10.D02.Amenable.Spec
open MeasureTheory Covariance.Spec FullNorm.Spec RegularComparison.Spec
universe u v w z y
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

/-- Any canonical map whose image of each test function has the reduced
norm is isometric on the whole full completion. -/
def isometric : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ), Amenability.Spec.Amenable G →
    ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Star.Spec.Representation A H), Star.Spec.Nondegenerate A H π →
    Function.Injective π → ∀ {B : Type z} [NonUnitalCStarAlgebra B]
    (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B), IsFull α μ hμ j →
    ∀ {C : Type y} [NonUnitalCStarAlgebra C] (q : B →⋆ₙₐ[ℂ] C),
    (∀ f, ∀ T, Regular α μ hμ π f T → ‖q (j f)‖ = ‖T‖) → Isometry q

end IndexGeometry.AN10.D02.Amenable.Spec
