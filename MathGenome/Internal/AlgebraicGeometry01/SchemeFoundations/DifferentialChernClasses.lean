import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DifferentialChernClassAssembly
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DifferentialChernClassInterface
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DifferentialChernClassConstruction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DifferentialChernRestriction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineDifferentialCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineDualTwistFrames
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.DifferentialChernClasses
open Specs.SchemeFoundations.DifferentialChernClassAssembly
open Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentials)
open _root_.SchemeFoundations.LineBundleSpecs (picClass)

universe u

namespace SchemeFoundations.DifferentialChernClasses

set_option backward.isDefEq.respectTransparency false in
private theorem restrictDlogTwice {X S : Scheme.{u}} (p : X ⟶ S) {U V W : X.Opens}
    (h : V ≤ U) (i : W ≤ V) (j : W ⟶ U) (a : Γ(X, U)ˣ) :
    (relativeDifferentials p).presheaf.map (homOfLE i).op
      (dlog p V (Units.map (X.presheaf.map (homOfLE h).op).hom a)) =
      dlog p W (Units.map (X.presheaf.map j.op).hom a) := by
  rw [(DifferentialChernClassInterface.dlogRules p).2.2.2]
  apply congrArg (dlog p W)
  apply Units.ext
  change X.presheaf.map (homOfLE i).op
      (X.presheaf.map (homOfLE h).op (a : Γ(X, U))) = X.presheaf.map j.op (a : Γ(X, U))
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveLineNormalization (c : ChernFamily.{u}) (hc : IsChernFamily c) :
    ProjectiveLineNormalization c := by
  intro k _
  obtain ⟨hs, hf, hq, C, M, hM, F, hF, g, hg, hgF⟩ :=
    ProjectiveLineDualTwistFrames.dualTwistFrames k
  obtain ⟨A, hCmp, _, hInverse⟩ :=
    ProjectiveLineDifferentialCohomology.projectiveLineForms k C
  let _ := hs
  let _ := hf
  let _ := hq
  let p := lineStructure k
  obtain ⟨comparison, _, hComparison⟩ := hCmp
  let hqc := QuasiCoherentDifferentials.quasicoherent p
  let E := comparison (relativeDifferentials p) hqc
  have hE : IsDifferentialComparison p (lineOpens C) E :=
    hComparison (relativeDifferentials p) hqc
  refine ⟨hs, hf, hq, C, M, A, E, hM, hE, ?_⟩
  cases F with
  | mk opens hAff hCover frame hFrame transition hTransition =>
    change opens = lineOpens C at hF
    subst opens
    let F : AffineFrames M.val (ULift.{u} (Fin 2)) :=
      ⟨lineOpens C, hAff, hCover, frame, hFrame, transition, hTransition⟩
    obtain ⟨z, hz, hRep⟩ := (hc p).1 M F
    rw [hRep E hE, A.cechResidue_apply]
    have hOverlap : lineOverlapComponent C ((lineCech C).iCycles 1 z) =
        dlog p (lineOverlap C) g⁻¹ := by
      rw [lineOverlapComponent, hz]
      unfold orderedTransition
      change (relativeDifferentials p).presheaf.map (homOfLE (linePair_open C).ge).op
        (dlog p _ (Units.map ((projectiveLine k).presheaf.map (homOfLE (linePair_open C).le).op).hom
          (transition (ULift.up 0) (ULift.up 1)))) = _
      rw [restrictDlogTwice p _ _ (𝟙 (lineOverlap C))]
      have hTransition' : transition (ULift.up 0) (ULift.up 1) = g⁻¹ := by
        simpa using hgF
      simpa using congrArg (dlog p (lineOverlap C)) hTransition'
    rw [hOverlap]
    exact (hInverse g hg).2.2

/-- The logarithmic class on Picard groups, with closed restriction and the
Laurent residue normalization for the dual twisting line. -/
theorem differentialChernClass : DifferentialChernClassStatement.{u} := by
  obtain ⟨c, hc⟩ := DifferentialChernClassConstruction.exists_chernFamily
  exact ⟨DifferentialChernClassConstruction.coverChernClass_independent,
    ProjectiveLineDifferentialCohomology.laurentResidue_exact,
    ProjectiveLineDifferentialCohomology.quotientLaurentForms_exact,
    c, hc, DifferentialChernRestriction.closedRestriction c hc,
    projectiveLineNormalization c hc⟩

end SchemeFoundations.DifferentialChernClasses
