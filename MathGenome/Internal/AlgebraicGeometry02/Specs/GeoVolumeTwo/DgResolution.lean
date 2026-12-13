import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgModels

open CategoryTheory CategoryTheory.Limits
open DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine.TensorResolutionComparison
open Specs.DerivedFormalization.Affine.Tensor (dgCat)
open Specs.DerivedFormalization.Affine.DerivedTensor (TensorResolution)
open Specs.DerivedFormalization.DG.Derived (HomotopyCategoryLaws)
open Specs.GeoVolumeTwo.DgModels

universe u v t

namespace Specs.GeoVolumeTwo.DgResolution

noncomputable section

def resolutionExists : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B : CDGA.{u,v} k}
    (f : A ⟶ B), Nonempty (SemifreeResolution f)

def lifting : Prop :=
  Specs.DerivedFormalization.Affine.SemifreeLifting.Lifting.{u,v}

def flatness : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B : CDGA.{u,v} k}
    (f : A ⟶ B), SemifreeExtension f → (signedTensor k).KFlat (underlying f)

def modelLaws : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k],
    let T := signedTensor.{u,v} k
    (∀ {A B : CommDGAlgebra.{u,v} k} (f : A ⟶ B) (N : B.Module), T.Formulas f N) ∧
    (∀ {A B : CommDGAlgebra.{u,v} k} (f : A ⟶ B) (M : A.Module), T.SecondVariable f M) ∧
    (∀ {A : CommDGAlgebra.{u,v} k} (N : A.Module), T.PreservesQuasiIsomorphisms N) ∧
    T.Comparisons ∧ T.AlgebraCoproducts ∧
    (∀ {A B C : CDGA.{u,v} k} (f : A ⟶ B) (g : A ⟶ C),
      Nonempty (IsColimit ((coproduct k).cofan f g))) ∧
    (∀ {A B C B' C' : CDGA.{u,v} k}
      {f : A ⟶ B} {g : A ⟶ C} {f' : A ⟶ B'} {g' : A ⟶ C'}
      (b : B ⟶ B') (c : C ⟶ C') (hb : f ≫ b = f') (hc : g ≫ c = g'),
      (coproduct k).Induced b c (comparisonMap b c hb hc) ∧
      (coproduct k).base f g ≫ comparisonMap b c hb hc = (coproduct k).base f' g')

def enlargement : Prop :=
  Specs.DerivedFormalization.Affine.DerivedTensor.LiftNonpositive.{u,v,t} ∧
  Specs.DerivedFormalization.Affine.DerivedTensor.CoefficientTensor.{u,v,t} ∧
  Specs.DerivedFormalization.Affine.DerivedTensor.CoefficientDerived.{u,v,t} ∧
  ∀ {k : Type u} [Field k] [CharZero k] (A : CommDGAlgebra.{u,v} k),
    let I := DerivedTensor.ambientInput.{u,v,t} A
    Nonempty (DerivedTensor.derivedTensor A ⋙ I ≅
      I.prod I ⋙ DerivedTensor.derivedTensor (DerivedTensor.liftAlgebra.{u,v,t} A))

def comparisons : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k],
    let S := coproduct.{u,v} k
    AugmentationComparisons S ∧ ResolutionComparisons S ∧ ModelZigzags S ∧ AffineDiagrams S

def computes : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] (A : CDGA.{u,v} k),
    HomotopyCategoryLaws (dgCat A.toCommDGAlgebra) ∧
    ∀ h : HomotopyCategoryLaws (dgCat A.toCommDGAlgebra),
      ∃ R : TensorResolution (signedTensor k) A.toCommDGAlgebra h,
        ModuleComputations (coproduct k) h R

-- Taking either augmentation to be the identity includes the one-sided models.
def projections : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {A B C P Q : CDGA.{u,v} k}
    (a : A ⟶ P) (b : A ⟶ Q) (p : P ⟶ B) (q : Q ⟶ C),
    NonpositiveCDGA.IsQuasiIso p → NonpositiveCDGA.IsQuasiIso q →
    let X := spec k
    let Z := X.obj (Opposite.op (algebraTensor a b))
    ∃ (l : Z ⟶ X.obj (Opposite.op B)) (r : Z ⟶ X.obj (Opposite.op C)),
      l ≫ X.map p.op = X.map ((coproduct k).inl a b).op ∧
      r ≫ X.map q.op = X.map ((coproduct k).inr a b).op ∧
      l ≫ X.map (a ≫ p).op = r ≫ X.map (b ≫ q).op

-- For either inclusion, a comparison respecting augmentations preserves
-- the corresponding localized projection.
def projectionNaturality : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {B P P' Z Z' : CDGA.{u,v} k}
    (p : P ⟶ B) (p' : P' ⟶ B) (i : P ⟶ Z) (i' : P' ⟶ Z')
    (b : P ⟶ P') (s : Z ⟶ Z'),
    NonpositiveCDGA.IsQuasiIso p → b ≫ p' = p → i ≫ s = b ≫ i' →
    let X := spec k
    ∀ (l : X.obj (Opposite.op Z) ⟶ X.obj (Opposite.op B))
      (l' : X.obj (Opposite.op Z') ⟶ X.obj (Opposite.op B)),
      l ≫ X.map p.op = X.map i.op → l' ≫ X.map p'.op = X.map i'.op →
      X.map s.op ≫ l = l'

end

end Specs.GeoVolumeTwo.DgResolution
