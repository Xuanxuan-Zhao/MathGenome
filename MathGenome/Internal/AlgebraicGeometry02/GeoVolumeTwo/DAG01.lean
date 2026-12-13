import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DAG01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgTor
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedAffineBaseChange

open CategoryTheory HomologicalComplex
open DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine.TensorResolutionComparison
open Specs.DerivedFormalization.Affine.OrdinaryDGTensorComparison
open Specs.DerivedFormalization.Affine.OrdinaryStalkComparison (Comparison)
open Specs.DerivedFormalization.Affine.Tensor (term act)
open Specs.GeoVolumeTwo.DAG01
open Specs.GeoVolumeTwo.DgTor
open Specs.GeoVolumeTwo.DgModels
open private represented quasiIsoIso from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor
open private underlyingMap underlyingMap_quasiIso from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.TensorResolutionComparison
open private input localized from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgTor
open private dgIsoOfTerms termEquiv termEquiv_action transported_eq_zero transportedMap_scalar
  transported_mul_scalar from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.OrdinaryDGTensorComparison

universe u v
namespace GeoVolumeTwo.DAG01
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem baseChange : Specs.GeoVolumeTwo.DAG01.baseChange.{u,v} :=
  ⟨DgResolution.resolutionExists, DgResolution.computes, DgResolution.comparisons,
   DgResolution.projections, DgResolution.projectionNaturality,
   fun k _ _ => DerivedAffineBaseChange.derivedAffineBaseChange.2 (coproduct k)⟩

section
variable {k : Type u} [Field k] [CharZero k] {A C : Type v} [CommRing A] [CommRing C]
  [Algebra k A] [Algebra k C] [Algebra A C] [IsScalarTower k A C]
  (E : StrictComparison.{u,v,0} k A) (G : StrictComparison.{u,v,0} k C)

private abbrev point (A C : Type v) [CommRing A] [CommRing C] [Algebra A C] :=
  (single (ModuleCat.{v} A) (.up ℤ) 0).obj (ModuleCat.of A C)

local instance degreeRing : CommRing (transported.{u,v,0} k A).DegreeZero :=
  CommDGAlgebra.instCommRingDegreeZero _
local instance degreeAlgebra : Algebra k (transported.{u,v,0} k A).DegreeZero :=
  CommDGAlgebra.instAlgebraDegreeZero _

omit [Algebra k C] [IsScalarTower k A C] in
private lemma off (i : ℤ) (hi : i ≠ 0) (x : term (E.strict.obj (point A C)) i) : x = 0 := by
  obtain ⟨(y : (point A C).X i), rfl⟩ := (termEquiv E (point A C) i).surjective x
  have hy := (ModuleCat.subsingleton_of_isZero
    (isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of A C) i hi)).elim y 0
  rw [hy]
  exact map_zero _

private def terms (i : ℤ) :
    term (underlying (stalkMap k A C)) i ≃ₗ[k] term (E.strict.obj (point A C)) i := by
  by_cases h : i = 0
  · subst i
    let e : C ≃ₗ[k] ((restriction.{u,v,0} k A).obj (point A C)).X 0 :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => (IsScalarTower.algebraMap_smul (M := C) A r x).symm }
    exact G.scalar.toLinearEquiv.symm.trans (e.trans (termEquiv E (point A C) 0))
  · exact { toFun := fun _ => 0
            invFun := fun _ => 0
            left_inv := fun x => (transported_eq_zero i h x).symm
            right_inv := fun x => (off E i h x).symm
            map_add' := by simp
            map_smul' := by simp }

private lemma terms_zero (x : C) :
    terms E G 0 (G.scalar x) = termEquiv E (point A C) 0 x := by
  unfold terms
  rw [dite_eq_left rfl, LinearEquiv.trans_apply]
  exact congrArg (fun z : C => termEquiv E (point A C) 0 z) (G.scalar.symm_apply_apply x)

private def stalkIso :
    underlying (stalkMap k A C) ≅ E.strict.obj (point A C) := by
  refine dgIsoOfTerms (terms E G) ?_ ?_
  · intro n x
    by_cases hn : n + 1 = 0
    · rw [transported_eq_zero n (by omega) x, map_zero, map_zero, map_zero, map_zero]
    · exact (off E _ hn _).trans (off E _ hn _).symm
  · intro i j n h x a
    by_cases hj : j = 0
    · subst j
      by_cases hi : i = 0
      · subst i
        subst n
        obtain ⟨s, rfl⟩ := G.scalar.surjective x
        obtain ⟨r, rfl⟩ := E.scalar.surjective a
        change terms E G 0 ((transported.{u,v,0} k C).mul 0 0 0 rfl (G.scalar s)
          ((scalarMap.{u,v,0} k A C).chainMap.f 0 (E.scalar r))) = _
        rw [transportedMap_scalar E G (IsScalarTower.toAlgHom k A C), transported_mul_scalar,
          terms_zero, terms_zero]
        refine Eq.trans ?_ (termEquiv_action E (point A C) 0 r s).symm
        exact congrArg (fun z : C => termEquiv E (point A C) 0 z)
          ((mul_comm s ((IsScalarTower.toAlgHom k A C) r)).trans (Algebra.smul_def r s).symm)
      · exact (off E n (by omega) _).trans (off E n (by omega) _).symm
    · rw [transported_eq_zero j hj a, map_zero, map_zero, map_zero]
end

private def modelIso {k : Type u} [Field k] [CharZero k] {A B C : CDGA.{u,v} k}
    {f : A ⟶ B} (P : Resolution f) (g : A ⟶ C) :
    (DerivedTensor.derivedTensor A.toCommDGAlgebra).obj
      (represented (underlying f), represented (underlying g)) ≅
      represented (underlying ((coproduct k).base P.base g)) := by
  let e := quasiIsoIso (underlyingMap P.augmentation P.commutes)
    (underlyingMap_quasiIso _ _ P.quasiIso)
  exact (DerivedTensor.derivedTensor A.toCommDGAlgebra).mapIso
      (e.symm.prod (Iso.refl (represented (underlying g)))) ≪≫
    DerivedTensor.onFlatLeft (DgResolution.flatness P.base P.semifree) (underlying g) ≪≫
    localized (Tensor.baseAlgebraModuleIso P.base g)

set_option maxHeartbeats 800000 in
theorem ordinary : Specs.GeoVolumeTwo.DAG01.ordinary.{u,v} := by
  intro k _ _ A B C _ _ _ _ _ _ _ _ _ _
  obtain ⟨E, h⟩ := DgTor.comparison k A B C
  obtain ⟨G⟩ := OrdinaryStalkComparison.comparison.{u,v,0} k C
  let Q := projectiveResolution (ModuleCat.of A C)
  obtain ⟨e⟩ := h Q
  refine ⟨E, fun P => ⟨_, ?_, (DgTor.calculation A B C Q).1⟩⟩
  let c := stalkIso (input E) (input G) ≪≫ E.strict.functor.mapIso
    (extendSingleIso ComplexShape.embeddingDownNat (ModuleCat.of A C) 0 0 rfl).symm
  exact ⟨(modelIso P (stalkMap k A C)).symm ≪≫
    (DerivedTensor.derivedTensor (transported.{u,v,0} k A)).mapIso
      ((Iso.refl (represented (underlying (stalkMap k A B)))).prod (localized c)) ≪≫ e⟩

end
end GeoVolumeTwo.DAG01
