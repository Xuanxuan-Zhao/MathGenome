import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FullNorm

noncomputable section
namespace IndexGeometry.AN10.RecoverPair.Spec
open FullNorm.Spec MeasureTheory Covariance.Spec
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

def recovery : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ)
    {B : Type z} [NonUnitalCStarAlgebra B]
    (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B), IsFull α μ hμ j →
    ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (R : Star.Spec.Representation B H), Star.Spec.Nondegenerate B H R →
    ∃! p : CovariantPair α H, ∀ f x, R (j f) x = integrated μ hμ p f x

end IndexGeometry.AN10.RecoverPair.Spec
