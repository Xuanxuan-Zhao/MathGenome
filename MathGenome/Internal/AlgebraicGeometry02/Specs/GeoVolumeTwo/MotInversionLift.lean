import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotExtension

open CategoryTheory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.InversionLift
open Extension MotYonedaFree.Transport

/-- Extend a finite-colimit-preserving strong functor with its specified
restriction as the long edge of the composition triangle. -/
def Expected.lift : Prop :=
  ∀ (K C D : SM.{u}) (b : Vertex (strong K C)) (v : Vertex (strong K D)),
    StrongRestriction b D →
    (∃ f, Underlying v f ∧ FinitePreserving f) →
    ∃ (j : Vertex (strong C D)) (F : base C ⟶ base D),
      Underlying j F ∧ Relations.Preserves.{u+1,u} F ∧
      ∃ w : diagrams.{u} _⦋2⦌,
        diagrams.δ 2 w = SSet.yonedaEquiv (unname b.val.2) ∧
        diagrams.δ 0 w = SSet.yonedaEquiv (unname j.val.2) ∧
        diagrams.δ 1 w = SSet.yonedaEquiv (unname v.val.2)
end GeoVolumeTwo.Mot.InversionLift
