import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgCotensor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DAG01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgCotangent
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.CotangentBaseChange

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedFormalization DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine.CotangentBaseChange
open Specs.DerivedFormalization.Affine.Tensor (restrict regular restrictFunctor dgCat pure)
open Specs.DerivedFormalization.Affine.TensorResolutionComparison (underlying)
open Specs.GeoVolumeTwo.DgModels
open Specs.GeoVolumeTwo.DgCotangent
open Specs.GeoVolumeTwo.DgCotensor
open Specs.GeoVolumeTwo.DAG01
open private represented quasiIsoIso from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor
open private underlyingMap underlyingMap_quasiIso tensorMap_quasiIso tensorMap_induced from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.TensorResolutionComparison
open private presentationBaseChange differentialComparisons identityModels flatComparisons
  flatComparisonOfAugmentation pushoutTensor_surjective from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.CotangentBaseChange
open private tensorIsPushout from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedAffineBaseChange
open private localized input from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgTor

universe u v
namespace GeoVolumeTwo.DgCotensor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

variable {k : Type u} [Field k] [CharZero k]

private def transport {P B : CDGA.{u,v} k} (π : P ⟶ B)
    (hπ : Affine.NonpositiveCDGA.IsQuasiIso π) (M : P.Module) (hM : Tensor.KFlat M) :
    represented M ≅ represented (restrict π ((Tensor.baseChange π).obj M)) := by
  let b := underlyingMap π (Category.id_comp π)
  have hb := underlyingMap_quasiIso π (Category.id_comp π) hπ
  let e := Tensor.restrictTensorIso (𝟙 P.toCommDGAlgebra) π M (regular B.toCommDGAlgebra)
  rw [Category.id_comp] at e
  exact (localized (Tensor.baseChangeId M)).symm ≪≫
    quasiIsoIso (Tensor.mapSecond (𝟙 P.toCommDGAlgebra) M b)
      (Tensor.KFlat.map_quasiIso_second M hM b hb) ≪≫ (localized e).symm

theorem derived : Specs.GeoVolumeTwo.DgCotensor.derived.{u,v} := by
  intro k _ _ A B C Q f R a p q H M L U
  have hM := DerivedTensor.semiFree_kFlat (DgCotangent.semifree R.base R.semifree).1
  let e := transport R.augmentation R.quasiIso M hM
  obtain ⟨V, ⟨E⟩⟩ := R.semifree
  obtain ⟨E', _, _⟩ := presentationBaseChange H V E
  have hs : SemifreeExtension q := ⟨V, ⟨E'⟩⟩
  obtain ⟨d, _, _⟩ := differentialComparisons (k := k)
    (fun {_ _ _ _ _ _ _ _} => presentationBaseChange) H R.semifree
  obtain ⟨i, _⟩ := identityModels q hs
  exact ⟨⟨DerivedTensor.extensionOnFlat R.augmentation hM⟩, ⟨e⟩, hs,
    ⟨(DerivedTensor.derivedExtension p).mapIso e.symm ≪≫
      DerivedTensor.extensionOnFlat p hM ≪≫ localized (d ≪≫ i.symm)⟩⟩

private def ordinaryIso {A B C : CDGA.{u,v} k} {f : A ⟶ B}
    (R : SemifreeResolution f) {a : A ⟶ C} {X : PushoutCocone R.base a}
    {Y : PushoutCocone f a} (F : FlatComparison (signedTensor k) omega R.augmentation X Y) :
    (DerivedTensor.derivedExtension Y.inl).obj (represented (cotangent R)) ≅
      represented (F.model.module (signedTensor k)) :=
  DerivedTensor.extensionOnFlat Y.inl (DerivedTensor.semiFree_kFlat
    ((DgCotangent.semifree R.base R.semifree).2 R.augmentation)) ≪≫ localized F.iso

theorem flat : Specs.GeoVolumeTwo.DgCotensor.flat.{u,v} := by
  intro k _ _ A B C f R a ha X Y hx hy
  obtain ⟨F⟩ := flatComparisons R.augmentation R.commutes R.semifree R.surjective
    R.quasiIso ha X Y hx hy
  exact ⟨F, ⟨ordinaryIso R F⟩⟩

-- A commuting square with vertical isomorphisms transports quasi-isomorphisms.
private lemma across {A : Affine.CommDGAlgebra.{u,v} k} {M N X Y : A.Module}
    (e : M ≅ X) (d : N ≅ Y) (f : M ⟶ N) (g : X ⟶ Y)
    (h : f ≫ d.hom = e.hom ≫ g) (hf : RightDGModule.IsQuasiIso f) :
    RightDGModule.IsQuasiIso g := by
  rintro ⟨⟩
  let E := RightDGModuleModel.eval (A := dgCat A) ()
  exact (quasiIso_iff_of_arrow_mk_iso (E.map f) (E.map g)
    (Arrow.isoMk (E.mapIso e) (E.mapIso d) (by
      simpa using congrArg E.map h.symm))).1 (hf ())

private lemma swapMap {A B : Affine.CommDGAlgebra.{u,v} k} (f : A ⟶ B)
    {X Y : A.Module} (g : X ⟶ Y)
    (h : RightDGModule.IsQuasiIso ((Tensor.baseChange f).map g)) :
    RightDGModule.IsQuasiIso (Tensor.mapSecond (𝟙 A) (restrict f (regular B)) g) := by
  let U := restrict f (regular B)
  have h' : RightDGModule.IsQuasiIso ((Tensor.baseChange (𝟙 A ≫ f)).map g) := by
    rwa [Category.id_comp]
  have h'' : RightDGModule.IsQuasiIso ((Tensor.extension (𝟙 A) U).map g) := by
    rintro ⟨⟩
    exact h' ()
  refine across (Tensor.swap X U) (Tensor.swap Y U) _ _ ?_ h''
  apply RightDGModuleModel.hom_ext
  rintro ⟨⟩
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply Tensor.pure_ext (f := 𝟙 A) (M := X) (N := U)
  intro i j hij x y
  change ((Tensor.swap Y U).hom.app ()).f n
    ((((Tensor.extension (𝟙 A) U).map g).app ()).f n (pure (𝟙 A) i j n hij x y)) =
      ((Tensor.mapSecond (𝟙 A) U g).app ()).f n
        (((Tensor.swap X U).hom.app ()).f n (pure (𝟙 A) i j n hij x y))
  rw [Tensor.map_first_pure, Tensor.swap_pure, Tensor.swap_pure, Units.smul_def,
    Units.smul_def, map_zsmul, Tensor.map_second_pure]

private lemma compareFlat {A : Affine.CommDGAlgebra.{u,v} k} {P B X C : A.Module}
    (p : P ⟶ B) (g : X ⟶ C) (hp : RightDGModule.IsQuasiIso p)
    (hg : RightDGModule.IsQuasiIso g) (hP : Tensor.KFlat P) (hX : Tensor.KFlat X)
    (h : RightDGModule.IsQuasiIso (Tensor.mapSecond (𝟙 A) B g)) :
    RightDGModule.IsQuasiIso ((Tensor.extension (𝟙 A) C).map p) := by
  rintro ⟨⟩
  have e := congrArg (fun m => m.app ()) (Tensor.map_tensor_comm (𝟙 A) p g)
  change ((Tensor.extension (𝟙 A) X).map p).app () ≫ (Tensor.mapSecond (𝟙 A) B g).app () =
    (Tensor.mapSecond (𝟙 A) P g).app () ≫ ((Tensor.extension (𝟙 A) C).map p).app () at e
  have t := quasiIso_comp _ _ (hφ := hX.map_quasiIso p hp ()) (hφ' := h ())
  exact (quasiIso_iff_comp_left _ _ (hφ := Tensor.KFlat.map_quasiIso_second P hP g hg ())).1
    (e ▸ t)

open Specs.GeoVolumeTwo.DgTor
open Specs.DerivedFormalization.Affine.OrdinaryStalkComparison (Comparison)
open private changeRing from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgTor
open private stalkIso from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DAG01

private lemma changeQuasiIso {A B : Type v} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (E : Comparison.{u,v,0} k A) (G : Comparison.{u,v,0} k B)
    {X Y : CochainComplex (ModuleCat.{v} A) ℤ} (p : X ⟶ Y)
    (h : _root_.QuasiIso (((left A B).mapHomologicalComplex (.up ℤ)).map p)) :
    RightDGModule.IsQuasiIso ((Tensor.baseChange (stalkMap k A B)).map
      (E.strict.functor.map p)) := by
  let b := Functor.mapHomologicalComplexCompIso (changeRing A B).symm (.up ℤ)
  have he : _root_.QuasiIso ((Specs.DerivedFormalization.Descent.PerfectHomBaseChange.extend.{v,v,v} A B).map p) := by
    apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars (algebraMap A B))).1
    exact (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (b.symm.app X) (b.symm.app Y) (b.symm.hom.naturality p).symm)).1 h
  obtain ⟨d⟩ := OrdinaryDGTensorComparison.scalarExtension.{u,v,0}
    (input E) (input G) (Tensor.moduleTensorModel k) (Tensor.moduleTensor_formulas (stalkMap k A B) _)
  exact across (d.iso.app X) (d.iso.app Y) _ _ (d.iso.hom.naturality p)
    ((G.quasiIso _).mp he)

private lemma comparisonOfTensor {A B C : CDGA.{u,v} k} {f : A ⟶ B}
    (R : SemifreeResolution f) (a : A ⟶ C)
    (h : RightDGModule.IsQuasiIso ((Tensor.extension (𝟙 A.toCommDGAlgebra)
      (underlying a)).map (underlyingMap R.augmentation R.commutes))) :
    Nonempty (FlatComparison (signedTensor k) omega R.augmentation
      (square R.base a) (square f a)) := by
  let m := comparisonMap R.augmentation (𝟙 C) R.commutes (Category.comp_id a)
  have hm := tensorMap_induced R.augmentation (𝟙 C) R.commutes (Category.comp_id a)
  refine flatComparisonOfAugmentation R.augmentation (square R.base a) (square f a) m
    hm.inl (hm.inr.trans (Category.id_comp _)) (tensorIsPushout (coproduct k) R.base a)
    R.semifree (pushoutTensor_surjective R.augmentation R.commutes R.surjective) ?_
  refine tensorMap_quasiIso R.augmentation (𝟙 C) R.commutes (Category.comp_id a) h ?_
  change RightDGModule.IsQuasiIso
    ((Tensor.secondFunctor (𝟙 A.toCommDGAlgebra) (underlying f)).map (𝟙 (underlying a)))
  rw [CategoryTheory.Functor.map_id]
  intro i
  rw [RightDGModuleModel.id_app]
  infer_instance

theorem ordinary : Specs.GeoVolumeTwo.DgCotensor.ordinary.{u,v} := by
  intro k _ _ A B C _ _ _ _ _ _ _ _ _ _ h R a Y
  obtain ⟨E⟩ := OrdinaryStalkComparison.comparison.{u,v,0} k A
  obtain ⟨G⟩ := OrdinaryStalkComparison.comparison.{u,v,0} k B
  obtain ⟨H⟩ := OrdinaryStalkComparison.comparison.{u,v,0} k C
  let P := projectiveResolution (ModuleCat.of A C)
  let p := extendMap P.π ComplexShape.embeddingDownNat
  have hp : _root_.QuasiIso p := (quasiIso_extendMap_iff _ _).2 P.quasiIso
  have hb := changeQuasiIso E G p ((DgTor.calculation A B C P).2 h)
  let c := stalkIso (input E) (input H) ≪≫ E.strict.functor.mapIso
    (extendSingleIso ComplexShape.embeddingDownNat (ModuleCat.of A C) 0 0 rfl).symm
  have hx := DerivedTensor.kProjective_kFlat ((E.projective (co P.complex)).mp
    (by unfold Specs.DerivedFormalization.CochainModels.isKProjectiveValue co; infer_instance))
  let g := E.strict.functor.map p ≫ c.inv
  have hg : RightDGModule.IsQuasiIso g :=
    across (Iso.refl _) c.symm _ _ (Category.id_comp _).symm ((E.quasiIso p).mp hp)
  have ht : RightDGModule.IsQuasiIso ((Tensor.baseChange (stalkMap k A B)).map g) := by
    unfold g
    rw [Functor.map_comp]
    exact across (Iso.refl _) ((Tensor.baseChange (stalkMap k A B)).mapIso c.symm)
      _ _ (Category.id_comp _).symm hb
  have w := compareFlat (underlyingMap R.augmentation R.commutes) g
    (underlyingMap_quasiIso _ _ R.quasiIso) hg (DgResolution.flatness R.base R.semifree)
    hx (swapMap (stalkMap k A B) g ht)
  obtain ⟨F⟩ := comparisonOfTensor R a w
  exact ⟨F, ⟨ordinaryIso R F⟩⟩

end
end GeoVolumeTwo.DgCotensor
