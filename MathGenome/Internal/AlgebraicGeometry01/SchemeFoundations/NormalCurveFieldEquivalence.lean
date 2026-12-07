import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalCurveFieldEquivalence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurveExtension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteProjectiveLineModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurvesOverPerfectFields

open AlgebraicGeometry CategoryTheory Opposite
open SchemeFoundations.IntegralCurves
open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)
open Specs.SchemeFoundations.NormalCurveFieldEquivalence

namespace SchemeFoundations.NormalCurveFieldEquivalence

universe u

private theorem existsFiniteModel (k : Type u) [Field k] (K : FieldExtension k) :
    ∃ (Y : NormalProperCurve k) (f : Y.scheme ⟶ (projectiveSpace (Spec (.of k)) 1).left),
      IsFinite f ∧ f ≫ (projectiveSpace (Spec (.of k)) 1).hom = Y.structureMap ∧
      Nonempty ((functionFieldFunctor k).obj (op Y) ≅ K) := by
  obtain ⟨_, _, _, Y, f, _, hf, hbase, he, _⟩ := FiniteProjectiveLineModel.finiteModel k K
  let := functionFieldAlgebra Y.structureMap
  obtain ⟨e⟩ := he
  refine ⟨Y, f, hf, hbase, ⟨?_⟩⟩
  exact
    { hom := e.toAlgHom
      inv := e.symm.toAlgHom
      hom_inv_id := AlgHom.ext e.symm_apply_apply
      inv_hom_id := AlgHom.ext e.apply_symm_apply }

/-- Full faithfulness and the finite models make the canonical functor an equivalence. -/
theorem functionFieldFunctor_isEquivalence (k : Type u) [Field k] :
    (functionFieldFunctor k).IsEquivalence := by
  obtain ⟨h⟩ := NormalCurveExtension.functionFieldFunctor_fullyFaithful k
  refine ⟨h.faithful, h.full, ⟨fun K ↦ ?_⟩⟩
  obtain ⟨Y, _, _, _, hY⟩ := existsFiniteModel k K
  exact ⟨op Y, hY⟩

theorem antiEquivalence : antiEquivalenceType.{u} := by
  intro k _
  let := functionFieldFunctor_isEquivalence k
  refine ⟨(functionFieldFunctor k).asEquivalence, ?_, ?_⟩
  · intro X
    exact ⟨_, _, rfl⟩
  · intro X Y f
    rfl

theorem projective : projectiveType.{u} := by
  intro k _ X
  obtain ⟨Y, f, hf, hbase, ⟨e⟩⟩ := existsFiniteModel k (functionField X)
  obtain ⟨h⟩ := NormalCurveExtension.functionFieldFunctor_fullyFaithful k
  let a : X ≅ Y := (h.preimageIso (Y := op X) e).unop
  let i : X.scheme ≅ Y.scheme :=
    { hom := a.hom.val
      inv := a.inv.val
      hom_inv_id := congrArg (fun g : X ⟶ X ↦ g.val) a.hom_inv_id
      inv_hom_id := congrArg (fun g : Y ⟶ Y ↦ g.val) a.inv_hom_id }
  have hi : i.hom ≫ Y.structureMap = X.structureMap := a.hom.property.1
  obtain ⟨_, _, _, _, _, _, _, hY⟩ := FinitePullbackAmple.projectiveSpaceModel k 1 Y.scheme f
  rw [hbase] at hY
  obtain ⟨n, j, hj⟩ := hY
  refine ⟨n, Over.homMk (i.hom ≫ j.left) ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·) (Over.w j)).trans hi)
  · change IsClosedImmersion (i.hom ≫ j.left)
    let : IsIso i.hom := i.isIso_hom
    exact IsClosedImmersion.comp i.hom j.left

theorem smooth : smoothType.{u} := by
  intro k _ _ X
  exact NormalCurvesOverPerfectFields.smooth X.structureMap X.isCurve X.normal

end SchemeFoundations.NormalCurveFieldEquivalence
