import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Covariance

noncomputable section
namespace IndexGeometry.AN10.RegularPair.Spec
open MeasureTheory Covariance.Spec
universe u v w
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

def regular : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ) (π : Star.Spec.Representation A H),
    Star.Spec.Nondegenerate A H π →
    ∃ p : CovariantPair α (Lp H 2 μ),
      (∀ a ξ, ⇑(p.val.1 a ξ) =ᵐ[μ] fun s => π (α.val s⁻¹ a) (ξ s)) ∧
      (∀ t ξ, ⇑(p.val.2.val t ξ) =ᵐ[μ] fun s => ξ (t⁻¹ * s)) ∧
      (Function.Injective π → Function.Injective p.val.1 ∧
        Function.Injective (integrated μ hμ p))

end IndexGeometry.AN10.RegularPair.Spec
