import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SliceRestriction

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

/-- The horizontal maps view a simplex with constant front face as a
slice simplex. The lower one also records the fixed vertex in X. -/
def RelativeMaps : Prop :=
  ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y),
    IsInnerFibration p → ∀ (x y : X _⦋0⦌),
    IsKanFibration (MapRPost x y p) ∧
    ∃ (i : MapR x y ⟶ Slice (SSet.const (X := Δ[0]) y))
      (j : MapR (p.app _ x) (p.app _ y) ⟶
        pullback p (SliceProjection (SSet.const (X := Δ[0]) y ≫ p))),
      (∀ t a, (i.app t a).val = (JoinSimplexIso t.unop ⦋0⦌).hom ≫ a.val) ∧
      j ≫ pullback.fst _ _ = SSet.const x ∧
      (∀ t a, ((j ≫ pullback.snd _ _).app t a).val =
        (JoinSimplexIso t.unop ⦋0⦌).hom ≫ a.val) ∧
      IsPullback i (MapRPost x y p) (SliceVertexComparison p (SSet.const y)) j ∧
      ∀ e : Δ[0] ⟶ MapR (p.app _ x) (p.app _ y),
        Nonempty (pullback (MapRPost x y p) e ≅
          pullback (SliceVertexComparison p (SSet.const y)) (e ≫ j))

end Specs.JointFoundations.FND08
