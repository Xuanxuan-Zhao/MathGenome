import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.C0605Line
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.FundamentalData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section

namespace Geo0702.Immersion.C0605Line

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData SmoothManifolds.SectionExtensionData
  SmoothManifolds.ConstantRankData SmoothManifolds.PartitionData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.TorsionMetricData
  P202.InducedConnectionData
open P202.Geometry
open InducedConnections (mixedUnit_coefficient mixedUnitConnection_rule mixedUnitGenerator_apply)
open ConnectionForms (section_ext scalarDerivative_global scalarDerivative_representative
  section_zero_apply)
open Specs.Geo0702.Immersion.C0605
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.FundamentalData
open Filter Set
open scoped Topology

universe u

variable {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}

private theorem section_sub_apply {r : ℕ} {ι : Type*} {E : M → Type*}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {W : SmoothVectorBundle S r ι E} (s t : Section W) (p : M) :
    (s - t).val p = s.val p - t.val p := rfl

abbrev line := @Specs.Geo0702.Immersion.C0605Line.line
abbrev lineBundle := @Specs.Geo0702.Immersion.C0605Line.lineBundle
abbrev lineTopology := @Specs.Geo0702.Immersion.C0605Line.lineTopology
abbrev scalar := @Specs.Geo0702.Immersion.C0605Line.scalar
abbrev lineConnection := @Specs.Geo0702.Immersion.C0605Line.lineConnection
abbrev lineUnit := @Specs.Geo0702.Immersion.C0605Line.lineUnit
abbrev coefficient := @Specs.Geo0702.Immersion.C0605Line.coefficient
abbrev lineMetric := @Specs.Geo0702.Immersion.C0605Line.lineMetric
abbrev normalData := @Specs.Geo0702.Immersion.C0605Line.normalData

attribute [local instance] lineTopology

local notation "B" => lineBundle S
local notation "D" => lineConnection S
local notation "e" => lineUnit S

theorem coefficient_apply (s : Section B) (p : M) :
    (coefficient s).val p = scalar (S := S) p (s.val p) :=
  mixedUnit_coefficient (tangentBundle S) s _ p

theorem cov_coefficient (X : Field S) (s : Section B) :
    coefficient ((D).cov X s) = act S X (coefficient s) := by
  apply Subtype.ext
  funext p
  rw [coefficient_apply]
  exact (mixedUnitConnection_rule (tangentBundle S) X s p).trans
    ((scalarDerivative_representative _ (coefficient s) p
      (Eventually.of_forall (coefficient_apply s)) (X.val p)).trans
        (ConnectionForms.act_apply X (coefficient s) p).symm)

theorem scalar_smooth (s : Section B) (p : M) :
    VectorSmoothAt S.smoothStructure.val (fun q => scalar (S := S) q (s.val q)) p :=
  VectorSmoothAt.congr
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp (coefficient s).property p))
    (Eventually.of_forall (coefficient_apply s))

theorem smooth_on_coordinate_column
    {r : ℕ} {ι : Type*} {E : M → Type*}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (W : SmoothVectorBundle S r ι E) (f : ∀ p, E p → ℝ)
    (hf : ∀ (s : Section W) (p : M),
      VectorSmoothAt S.smoothStructure.val (fun q => f q (s.val q)) p)
    (i : ι) (j : Fin r) (p : M) (hp : p ∈ W.baseSet i) :
    VectorSmoothAt S.smoothStructure.val
      (fun q => f q ((W.trivialization i).symm q (Pi.single j 1))) p :=
  Specs.Geo0702.Immersion.C0605Line.smooth_on_coordinate_column W f hf i j p hp

theorem lineMetric_compatible : MetricCompatible B D lineMetric :=
  Specs.Geo0702.Immersion.C0605Line.lineMetric_compatible

variable {g : RiemannianMetric S}

open Specs.Geo0702.Immersion.C0605Line (scalarSecond)

theorem form_scalar (A : ShapeField g) (p : M) (x y : TangentSpace S p) :
    scalar (S := S) p ((normalData A).form p x y) = pairing g p (A.linear p x) y :=
  (scalar (S := S) p).apply_symm_apply _

theorem shape_scalar (A : ShapeField g) (p : M)
    (ξ : ⋀[ℝ]^0 (TangentSpace S p)) (x : TangentSpace S p) :
    shapeValue g (normalData A) p ξ x = scalar (S := S) p ξ • A.linear p x := by
  apply (P202.ScalarData.musical g p).injective
  ext y
  change pairing g p (shapeValue g (normalData A) p ξ x) y =
    pairing g p (scalar (S := S) p ξ • A.linear p x) y
  rw [Geo0702.Immersion.FundamentalData.shape_pairing]
  change scalar (S := S) p ((normalData A).form p x y) * scalar (S := S) p ξ = _
  rw [form_scalar, map_smul]
  exact mul_comm _ _

theorem unit_scalar (p : M) : scalar (S := S) p ((e).val p) = (1 : ℝ) := by
  rw [mixedUnitGenerator_apply, LinearEquiv.apply_symm_apply]

theorem cov_unit (X : Field S) : (D).cov X e = 0 := by
  have he : coefficient e = 1 := by
    apply Subtype.ext
    funext p
    exact (coefficient_apply _ _).trans (unit_scalar p)
  apply section_ext
  intro p
  apply (scalar (S := S) p).injective
  rw [← coefficient_apply, cov_coefficient, he, ConnectionForms.act_one, section_zero_apply, map_zero]
  rfl

/-- In the scalar coordinate, curvature is the commutator identity for vector fields. -/
theorem line_flat (X Y : Field S) (ξ : Section B) (p : M) :
    (P202.CurvatureEquationsData.bundleCurvature D X Y ξ).val p = 0 := by
  apply (scalar (S := S) p).injective
  simp only [P202.CurvatureEquationsData.bundleCurvature, section_sub_apply, map_sub, map_zero]
  simp only [← coefficient_apply, cov_coefficient]
  rw [← scalarDerivative_global (coefficient ξ) (bracket X Y) p,
    TorsionAndMetric.bracket_act, sub_self]

private theorem covariant_form_scalar (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (A : ShapeField g) (X Y Z : Field S) (p : M) :
    scalar (S := S) p ((covariantBValue C (normalData A) X Y Z).val p) =
      pairing g p ((C.cov X (applyField A Y)).val p -
        A.linear p ((C.cov X Y).val p)) (Z.val p) := by
  have hcoef : coefficient (secondSection (normalData A) Y Z) = scalarSecond A Y Z := by
    apply Subtype.ext
    funext q
    exact (coefficient_apply _ _).trans (form_scalar A q _ _)
  have hm := hC.2 X (applyField A Y) Z p
  change scalarDerivative S (scalarSecond A Y Z).val p (X.val p) = _ at hm
  rw [scalarDerivative_global (scalarSecond A Y Z)] at hm
  simp only [covariantBValue, section_sub_apply, map_sub]
  change scalar (S := S) p (((D).cov X (secondSection (normalData A) Y Z)).val p) - _ - _ = _
  rw [← coefficient_apply, cov_coefficient, hcoef, hm]
  change _ - scalar (S := S) p ((normalData A).form p ((C.cov X Y).val p) (Z.val p)) -
    scalar (S := S) p ((normalData A).form p (Y.val p) ((C.cov X Z).val p)) = _
  rw [form_scalar, form_scalar, LeviCivita.tangent_sub_as_add, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul]
  change _ + pairing g p (A.linear p (Y.val p)) ((C.cov X Z).val p) - _ - _ = _
  rw [add_sub_right_comm, add_sub_cancel_right, sub_eq_add_neg]

private theorem shape_commutes (A : ShapeField g) (p : M)
    (ξ η : ⋀[ℝ]^0 (TangentSpace S p)) (x : TangentSpace S p) :
    shapeValue g (normalData A) p ξ (shapeValue g (normalData A) p η x) =
      shapeValue g (normalData A) p η (shapeValue g (normalData A) p ξ x) := by
  simp only [shape_scalar, map_smul, smul_smul]
  rw [mul_comm (scalar (S := S) p ξ) (scalar (S := S) p η)]

/-- The surface Gauss and Codazzi assumptions give all three equations for the normal data. -/
theorem equations (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (A : ShapeField g) (hg : Gauss C A) (hc : Codazzi C A) :
    equationsValue g C hC (normalData A) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z p
    simpa only [zero_smul, zero_add, shape_scalar, form_scalar] using hg X Y Z p
  · intro X Y Z p
    apply (scalar (S := S) p).injective
    rw [covariant_form_scalar C hC, covariant_form_scalar C hC, hc X Y p]
  · intro X Y ξ η p
    change (lineMetric (S := S)).form p ((P202.CurvatureEquationsData.bundleCurvature D X Y ξ).val p)
      (η.val p) = _
    rw [line_flat, shape_commutes, LeviCivita.tangent_sub_as_add, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul, add_neg_cancel]
    simp only [map_zero, LinearMap.zero_apply]

end Geo0702.Immersion.C0605Line
