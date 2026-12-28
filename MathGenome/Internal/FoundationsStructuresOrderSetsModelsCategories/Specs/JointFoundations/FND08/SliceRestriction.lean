import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Slices

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08
universe u
variable {A X Y : SSet.{u}}

def SliceBoundaryComparison (p : X ⟶ Y) (r : ℕ) (f : Δ[r] ⟶ X) :
    Slice f ⟶ pullback (SlicePost (∂Δ[r].ι ≫ f) p) (SliceRestrict (f ≫ p) ∂Δ[r].ι) :=
  pullback.lift (SliceRestrict f ∂Δ[r].ι) (SlicePost f p) (by
    apply NatTrans.ext
    funext t
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext; rfl)

def SliceBoundaryComparisonType : Prop :=
  ∀ {X Y : SSet.{u}} (p : X ⟶ Y), IsInnerFibration p →
    ∀ (r : ℕ) (f : Δ[r] ⟶ X), IsRightFibration (SliceBoundaryComparison p r f)

def SliceVertexComparison (p : X ⟶ Y) (f : Δ[0] ⟶ X) :
    Slice f ⟶ pullback (p) (SliceProjection (f ≫ p)) :=
  pullback.lift (SliceProjection f) (SlicePost f p) (by
    apply NatTrans.ext
    funext t
    apply ConcreteCategory.hom_ext
    intro z
    rfl)

def SliceVertexComparisonType : Prop :=
  ∀ {X Y : SSet.{u}} (p : X ⟶ Y), IsInnerFibration p →
    ∀ (f : Δ[0] ⟶ X), IsRightFibration (SliceVertexComparison p f)

def SliceProjectionRightType : Prop :=
  ∀ {A X : SSet.{u}}, IsQuasicategory X → ∀ (f : A ⟶ X),
    IsRightFibration (SliceProjection f)

def DualSliceBoundaryComparison (p : X ⟶ Y) (r : ℕ) (f : Δ[r] ⟶ X) :
    DualSlice f ⟶ pullback (DualSlicePost (∂Δ[r].ι ≫ f) p) (DualSliceRestrict (f ≫ p) ∂Δ[r].ι) :=
  pullback.lift (DualSliceRestrict f ∂Δ[r].ι) (DualSlicePost f p) (by
    apply NatTrans.ext
    funext t
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext; rfl)

def DualSliceBoundaryComparisonType : Prop :=
  ∀ {X Y : SSet.{u}} (p : X ⟶ Y), IsInnerFibration p →
    ∀ (r : ℕ) (f : Δ[r] ⟶ X), IsLeftFibration (DualSliceBoundaryComparison p r f)

def DualSliceVertexComparison (p : X ⟶ Y) (f : Δ[0] ⟶ X) :
    DualSlice f ⟶ pullback (p) (DualSliceProjection (f ≫ p)) :=
  pullback.lift (DualSliceProjection f) (DualSlicePost f p) (by
    apply NatTrans.ext
    funext t
    apply ConcreteCategory.hom_ext
    intro z
    rfl)

def DualSliceVertexComparisonType : Prop :=
  ∀ {X Y : SSet.{u}} (p : X ⟶ Y), IsInnerFibration p →
    ∀ (f : Δ[0] ⟶ X), IsLeftFibration (DualSliceVertexComparison p f)

def DualSliceProjectionLeftType : Prop :=
  ∀ {A X : SSet.{u}}, IsQuasicategory X → ∀ (f : A ⟶ X),
    IsLeftFibration (DualSliceProjection f)

end Specs.JointFoundations.FND08
