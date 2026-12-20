import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0103
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0201
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Tensors

set_option autoImplicit false

namespace Geo0702

open SmoothManifolds (differential differential_exists differential_spec)
open SmoothManifolds.Tensors (localDiffeomorphismDifferential
  localDiffeomorphismDifferential_spec)
open Specs.Geo0702.Core.Metric

universe u

abbrev RiemannianMetric := @P202.MetricData.RiemannianMetric
abbrev pairing := @P202.MetricData.pairing
noncomputable abbrev tangentNorm := @P202.MetricData.tangentNorm

abbrev IsLeviCivita := @P202.LeviCivitaData.IsLeviCivita

theorem leviCivita_exists_unique : LeviCivitaExistsUnique.{u} :=
  Geo0701.C0103.exists_unique

noncomputable abbrev curvature := @P202.CurvatureData.curvature
abbrev CurvatureTensor := @P202.CurvatureData.CurvatureTensor
abbrev RepresentsCurvature := @P202.CurvatureData.RepresentsCurvature

theorem curvature_exists_unique : CurvatureExistsUnique.{u} :=
  Geo0701.C0201.curvature_and_commutators.{u}.2.1

noncomputable abbrev sectionalCurvature := @P202.CurvatureData.sectionalCurvature
noncomputable abbrev ricci := @P202.RicciData.ricci
noncomputable abbrev scalarCurvature := @P202.RicciData.scalarCurvature
noncomputable abbrev laplacian := @P202.ScalarData.laplacian

abbrev IsLocalIsometry := @P202.MetricData.IsLocalIsometry

/-- A smooth diffeomorphism preserving the tangent pairings by its differential. -/
def IsRiemannianIsometry : IsometryType.{u} := isometryValue

theorem localIsometry_differential : LocalIsometryDifferential.{u} := by
  intro n m a b M N _ _ S T g h f hf
  obtain ⟨hlocal, L, hL, hpres⟩ := hf
  let e := localDiffeomorphismDifferential S T f hlocal
  have he p := localDiffeomorphismDifferential_spec S T f hlocal p
  refine ⟨e, he, ?_⟩
  intro p v w
  obtain ⟨K, _, hK⟩ := differential_exists S T f hlocal.1 p
  have hEq : (e p).toLinearMap = L p :=
    (hK _ (he p)).trans (hK _ (hL p)).symm
  simpa only [hEq] using hpres p v w

theorem isometry_isLocal : IsometryIsLocal.{u} := by
  intro n m a b M N _ _ S T g h F hF
  refine ⟨⟨F.contDiff_toFun, ?_⟩,
    differential S T F.toEquiv F.contDiff_toFun,
    differential_spec S T F.toEquiv F.contDiff_toFun, hF⟩
  intro p
  refine ⟨F.toEquiv.symm, F.contDiff_invFun _, F.toEquiv.symm_apply_apply p, ?_, ?_⟩
  · exact Filter.Eventually.of_forall F.toEquiv.symm_apply_apply
  · exact Filter.Eventually.of_forall F.toEquiv.apply_symm_apply

end Geo0702
