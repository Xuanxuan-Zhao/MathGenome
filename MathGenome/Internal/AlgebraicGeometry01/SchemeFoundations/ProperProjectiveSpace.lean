import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! Properness of relative projective space. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations
open Specs.SchemeFoundations.RelativeProjectiveSpace

namespace SchemeFoundations.ProperProjectiveSpace

universe u

private theorem projStructureMapIsProper {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.FiniteType R B] (G : ℕ → Submodule R B) [GradedAlgebra G]
    (h : Function.Bijective (ProjAffineBaseChange.scalarToZero G)) :
    IsProper (ProjAffineBaseChange.structureMap G) := by
  let c := ProjAffineBaseChange.scalarToZero G
  let e := RingEquiv.ofBijective c h
  have : IsIso (CommRingCat.ofHom c) := e.toCommRingCatIso.isIso_hom
  have hfinite : ((algebraMap (G 0) B).comp c).FiniteType := by
    change (algebraMap R B).FiniteType
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : Algebra.FiniteType (G 0) B :=
    RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_comp_finiteType hfinite)
  change IsProper (Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom c))
  infer_instance

/-- The projection is proper by checking the polynomial Proj model on every
affine open of the base. -/
theorem isProper :
    Specs.SchemeFoundations.ProperProjectiveSpace.ProperStatement.{u} := by
  intro S n
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts S n
  let P := projectiveSpace S n
  change IsProper P.hom
  let cover := S.openCoverOfIsOpenCover (fun U : S.affineOpens => U.1)
    (iSup_affineOpens_eq_top S)
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) cover).mpr ?_
  intro U
  have hU := C.gluing.isPullback U
  let B := (Classical.choice C.pieces).algebra
  have : Algebra.FiniteType Γ(S, U.1) (B.ring U.1) := by
    apply RingHom.finiteType_algebraMap.mp
    change (MvPolynomial.C : Γ(S, U.1) →+* MvPolynomial (Fin (n + 1)) Γ(S, U.1)).FiniteType
    exact RingHom.finiteType_algebraMap.mpr
      (inferInstance : Algebra.FiniteType Γ(S, U.1) (MvPolynomial (Fin (n + 1)) Γ(S, U.1)))
  have hproper : IsProper (B.chartBase U) := by
    have := projStructureMapIsProper (B.grading U.1) (B.zero_bijective U.1)
    change IsProper (ProjAffineBaseChange.structureMap (B.grading U.1) ≫ U.2.isoSpec.inv)
    infer_instance
  let e := hU.flip.isoPullback
  change IsProper (pullback.snd P.hom U.1.ι)
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) e.hom _).mp
  change IsProper (hU.flip.isoPullback.hom ≫ _)
  rw [hU.flip.isoPullback_hom_snd]
  exact hproper

end SchemeFoundations.ProperProjectiveSpace
