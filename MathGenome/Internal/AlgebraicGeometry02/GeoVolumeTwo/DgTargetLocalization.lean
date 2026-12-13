import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgTargetLocalization
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgTransitivity
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgCotensor
import Mathlib.RingTheory.Flat.Localization
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.FlatCotangentAmitsurDiagram

open CategoryTheory CategoryTheory.Limits DerivedFormalization DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DAG01 Specs.GeoVolumeTwo.DgCotangent
open Specs.DerivedFormalization.Affine.CotangentComplex
open Specs.DerivedFormalization.Affine.CotangentDiagramComparison (Chain)
open Specs.DerivedFormalization.Affine.CotangentBaseChange (OrdinaryFlat)
open Specs.DerivedFormalization.DG.DerivedKProjective (derivedCategoryInstance)
open private represented from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor
open private moduleClass_comp from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.CotangentComplex
open private concentratedHom_ext stalkConcentrated readStalk atZero ordinaryFlat_of_flat from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.FlatCotangentAmitsurDiagram
open private tensorIsPushout from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedAffineBaseChange
open private localized from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgTor

universe u v
namespace GeoVolumeTwo.DgTargetLocalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type u} [Field k] [CharZero k]

private lemma stalkEpi (k : Type u) [Field k] [CharZero k] {B C : Type v}
    [CommRing B] [CommRing C] [Algebra k B] [Algebra k C] [Algebra B C]
    [IsScalarTower k B C] (S : Submonoid B) [IsLocalization S C] :
    Epi (stalkMap k B C) := by
  constructor
  intro D l r h
  have e : (readStalk.{u,v,0} l).toRingHom = (readStalk.{u,v,0} r).toRingHom :=
    IsLocalization.ringHom_ext S (RingHom.ext fun x =>
      congrArg (fun f => atZero f (ULift.up x)) h)
  apply concentratedHom_ext (stalkConcentrated.{u,v,0} C)
  intro x
  exact DFunLike.congr_fun e x.down

private lemma identityEnd {B : CDGA.{u,v} k} (R : Model (𝟙 B)) :
    Subsingleton (represented (R.module (signedTensor k)) ⟶
      represented (R.module (signedTensor k))) := by
  obtain ⟨C⟩ := DgCotangent.comparison (𝟙 B)
  let p : Lift R R := ⟨R.augmentation ≫ R.base,
    by rw [← Category.assoc, R.triangle, Category.id_comp],
    by rw [Category.assoc, R.triangle, Category.comp_id]⟩
  let M := R.module (signedTensor k)
  have absorb (g : M ⟶ M) : C.map p ≫ g = C.map p := by
    apply C.unique
    intro i j n e x a
    rw [RightDGModuleModel.comp_app, HomologicalComplex.comp_f, ModuleCat.comp_apply,
      C.induced p i j n e x a]
    have hz : Kahler.value R.differentials.symbol i i (add_zero i)
        (p.hom.chainMap.f i x) = 0 :=
      R.differentials.symbol.property.relative i i (add_zero i) (R.augmentation.chainMap.f i x)
    rw [hz]
    simp only [Specs.DerivedFormalization.Affine.Tensor.ModuleTensor.tmul, ← Tensor.pair_apply,
      map_zero, LinearMap.zero_apply]
  have hp : RightDGModule.IsKProjective M := (C.properties R).1
  have eq (f : represented M ⟶ represented M) : f = 𝟙 _ := by
    obtain ⟨g, rfl⟩ := (hp.localizationMap_bijective (N := M)).surjective f
    obtain ⟨g, rfl⟩ := RightDGModule.homotopyClass_surjective g
    rw [← CategoryTheory.Functor.map_id]
    apply congrArg
    letI := Specs.DerivedFormalization.DG.Derived.homotopyCategory (oneObject B) (laws B)
    let := C.iso p
    apply (cancel_epi (comparisonClass (laws B) (C.map p))).mp
    rw [Category.comp_id]
    exact (moduleClass_comp (B := B) (laws B) (C.map p) g).symm.trans
      (congrArg (moduleClass (B := B) (laws B)) (absorb g))
  exact ⟨fun f g => (eq f).trans (eq g).symm⟩


private lemma relativeEnd {A B : CDGA.{u,v} k} {f : A ⟶ B}
    [Epi f] (hf : OrdinaryFlat f) (R : SemifreeResolution f) :
    Subsingleton (represented (cotangent R) ⟶ represented (cotangent R)) := by
  obtain ⟨F, ⟨e⟩⟩ := DgCotensor.flat R f hf (Specs.GeoVolumeTwo.DgCotensor.square R.base f)
    (PushoutCocone.mk (𝟙 B) (𝟙 B) rfl)
    ⟨(tensorIsPushout (coproduct k) R.base f).isColimit⟩ ⟨PushoutCocone.isColimitMkIdId f⟩
  have h := DerivedTensor.semiFree_kFlat ((DgCotangent.semifree R.base R.semifree).2 R.augmentation)
  let i : represented (cotangent R) ≅ represented (F.model.module (signedTensor k)) :=
    (localized (Tensor.baseChangeId (cotangent R))).symm ≪≫
      (DerivedTensor.extensionOnFlat (𝟙 B.toCommDGAlgebra) h).symm ≪≫ e
  have := identityEnd (B := B) F.model
  exact ⟨fun _ _ => (i.homCongr i).injective (@Subsingleton.elim _ this _ _)⟩

private def fromIso {D : Type*} [Category D] {U V : D} {f : U ⟶ V} (h : IsIso f) : U ≅ V := asIso f

private theorem compare (X : Chain.{u,v} k) [Epi X.second] (hf : OrdinaryFlat X.second)
    (P : SemifreeResolution X.first) (Q : SemifreeResolution (X.first ≫ X.second)) :
    Nonempty ((DerivedTensor.derivedExtension X.second).obj (represented (cotangent P)) ≅
      represented (cotangent Q)) := by
  obtain ⟨K, E, N, H⟩ := DgTransitivity.transitivity.{u,v} (k := k)
  obtain ⟨⟨R⟩, hR⟩ := H X
  obtain ⟨S⟩ := DgResolution.resolutionExists X.second
  let := derivedCategoryInstance (oneObject X.B) (laws X.B)
  let := derivedCategoryInstance (oneObject X.C) (laws X.C)
  let := (K X.C).shiftD
  let := (K X.C).addD
  let := (K X.C).zeroD
  let := (K X.C).addShiftD
  let := (K X.C).trianglesD
  obtain ⟨ht, hc⟩ := hR R
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := hc P Q S
  obtain ⟨δ, hd, _⟩ := ht
  have := relativeEnd hf S
  have z : IsZero (localizedModel (laws X.C) (model S) (signedTensor k)) :=
    (IsZero.iff_id_eq_zero _).2 (@Subsingleton.elim _ this _ _)
  have iso := (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hd).mp (z.of_iso c)
  obtain ⟨D⟩ := DgCotangent.comparison X.first
  have hp := (D.properties (model P)).1
  exact ⟨DerivedTensor.extensionOnFlat X.second (DerivedTensor.kProjective_kFlat hp) ≪≫
    ((E X.second).onProjective _ hp).symm ≪≫ a.symm ≪≫ fromIso iso ≪≫ b⟩

theorem localization : Specs.GeoVolumeTwo.DgTargetLocalization.TargetLocalization.{u,v} := by
  intro k _ _ A B C _ _ _ _ _ _ _ _ _ _ _ _ _ S _ R T
  have h : stalkMap k A B ≫ stalkMap k B C = stalkMap k A C := by
    apply concentratedHom_ext (stalkConcentrated.{u,v,0} A)
    intro x
    exact congrArg ULift.up (IsScalarTower.algebraMap_apply A B C x.down).symm
  have := stalkEpi k (C := C) S
  have := IsLocalization.flat C S
  have hf : OrdinaryFlat (stalkMap k B C) := ordinaryFlat_of_flat.{u,v,0}
  revert T
  rw [← h]
  exact compare ⟨_, _, _, stalkMap k A B, stalkMap k B C⟩ hf R

end
end GeoVolumeTwo.DgTargetLocalization
