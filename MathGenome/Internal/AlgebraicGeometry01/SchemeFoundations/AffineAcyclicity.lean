import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineAcyclicity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.AffineAcyclicity

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.AffineAcyclicity

universe u

namespace SchemeFoundations.AffineAcyclicity

theorem affineAcyclicity : affineAcyclicityType.{u} := by
  intro X _ F _ q hq
  exact LinearAlgebraicGroups.Cohomology.affineAcyclicity X F q hq

/-- If a presheaf of modules is zero on the affine basis, its sheafification is zero. -/
private theorem isZero_sheafify_of_affine {Y : Scheme.{u}} (P : Y.PresheafOfModules)
    (hP : ∀ V : Y.Opens, IsAffineOpen V → IsZero (P.obj (op V))) :
    IsZero ((sheafify Y).obj P) := by
  rw [IsZero.iff_id_eq_zero]
  apply (PresheafOfModules.sheafificationHomEquiv (𝟙 Y.ringCatSheaf.obj)).injective
  suffices ∀ (N : Y.Modules) (g : P ⟶
      (PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).obj N.val), g = 0 by
    exact (this _ _).trans (this _ _).symm
  intro N g
  apply PresheafOfModules.hom_ext
  intro U
  ext s
  change g.app U s = 0
  let S := (SheafOfModules.toSheaf Y.ringCatSheaf).obj N
  apply TopCat.Presheaf.IsSheaf.section_ext S.property
  intro y hy
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy U.unop.isOpen
  have hle : V ≤ U.unop := hVU
  refine ⟨V, hle, hyV, ?_⟩
  have happ : g.app (op V) = 0 := (hP V hV).eq_of_src _ _
  have hn := PresheafOfModules.naturality_apply g (homOfLE hle).op s
  rw [happ] at hn
  have hzero : S.obj.map (homOfLE hle).op 0 = 0 :=
    (S.obj.map (homOfLE hle).op).hom.map_zero
  exact hn.symm.trans hzero.symm

theorem affinePushforwardAcyclicity : affinePushforwardAcyclicityType.{u} := by
  intro X Y f _ F _ q hq
  refine (isZero_sheafify_of_affine ((localCohomology f q).obj F) ?_).of_iso
    ((localSheafificationIso f q).app F).symm
  intro U hU
  have hvanish : IsZero ((cohomology (f ⁻¹ᵁ U) q).obj F) :=
    (LinearAlgebraicGroups.Cohomology.affineOpenAcyclicity X (f ⁻¹ᵁ U)
      (hU.preimage f) F q hq).1
  exact ((inverseImageScalars f U).map_isZero hvanish).of_iso
    ((localEvaluationIso f U q).app F)

end SchemeFoundations.AffineAcyclicity
