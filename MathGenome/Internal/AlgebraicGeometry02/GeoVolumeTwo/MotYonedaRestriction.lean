import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaRestriction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaPointEvaluation
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaRelativeStep
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaDescent

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaPointEvaluation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaRelativeStep
open CategoryTheory

namespace GeoVolumeTwo.MotYonedaFree
namespace Restriction
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion
universe u v

/-- The comparison on each representable is induced by the triangles of the
given cocone. Descent applies to the diagram obtained by restricting `p`
to the full image, independently of how `p` was extended. -/
theorem reduction (total : TotalComparison.{max (u+1) v})
    (point : PointPreservation.{u,v}) (descent : ObjectDescent.{max (u+1) v}) :
    Expected.restrictionTest.{u,v} := by
  intro B _ hB j hj _ _ E hE _ p _ J hJ f c hc D
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (presheaves B).Quasicategory := MotMappingCore.exponentials.2 B.op Spaces
  have := (Change.up.{u+1,v} (presheaves B)).quasi
  exact descent _ f c D (fun a => componentWeak D a
    (preservesRepresentable total point hB j hj hJ f c hc a)) (inclusion j ≫ p)

theorem reductionOfPointAndDescent (point : PointPreservation.{u,v})
    (descent : ObjectDescent.{max (u+1) v}) : Expected.restrictionTest.{u,v} :=
  reduction Descent.totalComparison point descent

theorem reductionOfPointAndSections (point : PointPreservation.{u,v})
    (test : Objects.SectionTest.{max (u+1) v}) : Expected.restrictionTest.{u,v} :=
  reductionOfPointAndDescent point (Objects.objectDescent test)

theorem reductionOfPointAndStep (point : PointPreservation.{u,v})
    (step : Transformations.RelativeStep.{max (u+1) v}) : Expected.restrictionTest.{u,v} :=
  reductionOfPointAndDescent point (objectDescentOfStep step)

end Restriction

/-- Restriction on transformation spaces into every constant diagram,
conditional on point evaluation and the relative simplex step. -/
theorem restrictionTest_conditional.{u,v}
    (point : PointEvaluationSpec.pointPreservation.{u,v})
    (step : RelativeStepSpec.relativeStep.{max (u+1) v}) :
    Expected.restrictionTest.{u,v} :=
  Restriction.reductionOfPointAndStep.{u,v} point step

end GeoVolumeTwo.MotYonedaFree

universe v8_closure_233253cf4559ca3a_u0 v8_closure_233253cf4559ca3a_u1
theorem _root_.«GeoVolumeTwo».«MotYonedaFree».«restrictionTest» : _root_.«GeoVolumeTwo».«MotYonedaFree».«Expected».«restrictionTest».{v8_closure_233253cf4559ca3a_u0, v8_closure_233253cf4559ca3a_u1} :=
  @_root_.«GeoVolumeTwo».«MotYonedaFree».«restrictionTest_conditional».{v8_closure_233253cf4559ca3a_u0, v8_closure_233253cf4559ca3a_u1} (@_root_.«GeoVolumeTwo».«MotYonedaFree».«Restriction».«pointPreservation».{v8_closure_233253cf4559ca3a_u0, v8_closure_233253cf4559ca3a_u1}) (@_root_.«GeoVolumeTwo».«MotYonedaFree».«Restriction».«Transformations».«relativeStep».{(max (v8_closure_233253cf4559ca3a_u0 + 1) v8_closure_233253cf4559ca3a_u1)})
