import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Slices
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Simplicial

/-! Simplicial joins, slices and the two mapping spaces of FND-08. -/
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace JointFoundations.FND08
universe u

abbrev Join := @Specs.JointFoundations.FND08.Join.{u}
abbrev JoinMap := @Specs.JointFoundations.FND08.JoinMap.{u}
abbrev JoinLeft := @Specs.JointFoundations.FND08.JoinLeft.{u}
abbrev JoinRight := @Specs.JointFoundations.FND08.JoinRight.{u}
abbrev JoinSimplexIso := @Specs.JointFoundations.FND08.JoinSimplexIso.{u}
abbrev Slice := @Specs.JointFoundations.FND08.Slice.{u}
abbrev SliceProjection := @Specs.JointFoundations.FND08.SliceProjection.{u}
abbrev SliceRestrict := @Specs.JointFoundations.FND08.SliceRestrict.{u}
abbrev SlicePost := @Specs.JointFoundations.FND08.SlicePost.{u}
abbrev DualSlice := @Specs.JointFoundations.FND08.DualSlice.{u}
abbrev DualSliceProjection := @Specs.JointFoundations.FND08.DualSliceProjection.{u}
abbrev DualSliceRestrict := @Specs.JointFoundations.FND08.DualSliceRestrict.{u}
abbrev DualSlicePost := @Specs.JointFoundations.FND08.DualSlicePost.{u}
abbrev MapR := @Specs.JointFoundations.FND08.MapR.{u}
abbrev MapRPost := @Specs.JointFoundations.FND08.MapRPost.{u}
abbrev WideMap := @Specs.JointFoundations.FND08.WideMap.{u}
abbrev WideMapPost := @Specs.JointFoundations.FND08.WideMapPost.{u}
abbrev Pinch := @Specs.JointFoundations.FND08.Pinch.{u}
abbrev RightPinch := @Specs.JointFoundations.FND08.RightPinch.{u}

open Specs.JointFoundations.FND08.Gluing
open Specs.JointFoundations.FND08.Gluing.Piece
variable {A B X Y : SSet.{u}}

/-- When the second factor is empty, only the front cells survive. -/
def joinEmptyRight (A B : SSet.{u}) (e : ∀ i, IsEmpty (B.obj i)) : A ≅ Join A B where
  hom := JoinLeft A B
  inv := {
    app i := TypeCat.ofHom (Quot.lift (fun z => match z with
      | front x => x
      | back y => (e _).elim y
      | pair _ y _ => (e _).elim y) (by
        intro a b h
        cases h <;> exact (e _).elim (by assumption)))
    naturality i j f := by
      apply ConcreteCategory.hom_ext; intro z
      refine Quot.inductionOn z ?_
      intro w
      cases w with
      | front _ => rfl
      | back y | pair _ y _ => exact (e _).elim y }
  hom_inv_id := rfl
  inv_hom_id := by
    apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
    refine Quot.inductionOn z ?_
    intro w
    cases w with
    | front _ => rfl
    | back y | pair _ y _ => exact (e _).elim y

/-- When the first factor is empty, only the back cells survive. -/
def joinEmptyLeft (A B : SSet.{u}) (e : ∀ i, IsEmpty (A.obj i)) : B ≅ Join A B where
  hom := JoinRight A B
  inv := {
    app i := TypeCat.ofHom (Quot.lift (fun z => match z with
      | back x => x
      | front y => (e _).elim y
      | pair y _ _ => (e _).elim y) (by
        intro a b h
        cases h <;> exact (e _).elim (by assumption)))
    naturality i j f := by
      apply ConcreteCategory.hom_ext; intro z
      refine Quot.inductionOn z ?_
      intro w
      cases w with
      | back _ => rfl
      | front y | pair y _ _ => exact (e _).elim y }
  hom_inv_id := rfl
  inv_hom_id := by
    apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
    refine Quot.inductionOn z ?_
    intro w
    cases w with
    | back _ => rfl
    | front y | pair y _ _ => exact (e _).elim y

/-- The comparison by pinching commutes with maps of the target. -/
theorem rightPinch_post (x y : X _⦋0⦌) (p : X ⟶ Y) :
    RightPinch x y ≫ WideMapPost x y p =
      MapRPost x y p ≫ RightPinch (p.app _ x) (p.app _ y) := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  apply Subtype.ext
  rfl

theorem sliceRestrict_projection (f : A ⟶ X) (g : B ⟶ A) :
    SliceRestrict f g ≫ SliceProjection (g ≫ f) = SliceProjection f := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  rfl

theorem dualSliceRestrict_projection (f : A ⟶ X) (g : B ⟶ A) :
    DualSliceRestrict f g ≫ DualSliceProjection (g ≫ f) = DualSliceProjection f := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  rfl

end JointFoundations.FND08
