import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.C0605Rigidity
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.C0605Line
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.EuclideanRigidity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section

namespace Geo0702.Immersion.C0605Rigidity

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData SmoothManifolds.SectionExtensionData
  SmoothManifolds.ConstantRankData SmoothManifolds.PartitionData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.TorsionMetricData
open P202.Geometry
open ConnectionForms (section_ext section_zero_apply)
open Specs.Geo0702.Immersion.C0605 (ShapeField MarkedImmersion)
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.FundamentalData
open Geo0702.Immersion.C0605Line
open scoped Topology

attribute [local instance] lineTopology

section Rigidity

open SmoothManifolds.MetricSplittingData P202.Geometry.EuclideanSphericalModels
open Specs.Geo0702.Immersion.EuclideanRigidity

variable {P : Type} [TopologicalSpace P] {S₀ : SmoothManifold 2 .euclidean P}
  {h : RiemannianMetric S₀} {A : ShapeField h} (F : MarkedImmersion A)

private abbrev immersionNormalSpace (F : MarkedImmersion A) :=
  normalSpace F.immersion F.geometry.ambientMetric F.geometry.splitting

local notation "N" => immersionNormalSpace F
local instance normalTopology : TopologicalSpace
    (Bundle.TotalSpace (Euclidean (3 - 2))
      (fun p => NormalFiber F.immersion F.geometry.ambientMetric p)) := (N).topology

private def normalLineMap (p : P) :
    ⋀[ℝ]^0 (TangentSpace S₀ p) →ₗ[ℝ] NormalFiber F.immersion F.geometry.ambientMetric p :=
  ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (F.normal.val p)).comp (scalar (S := S₀) p).toLinearMap

private theorem normalLineMap_apply (p : P) (x : ⋀[ℝ]^0 (TangentSpace S₀ p)) :
    normalLineMap F p x = scalar (S := S₀) p x • F.normal.val p := rfl

private theorem normalLineMap_isometry (p : P) (x y : ⋀[ℝ]^0 (TangentSpace S₀ p)) :
    F.geometry.normalMetric.form p (normalLineMap F p x) (normalLineMap F p y) =
      (lineMetric (S := S₀)).form p x y := by
  simp only [normalLineMap_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, F.unit, mul_one]
  exact mul_comm _ _

private def normalLineEquiv (p : P) :
    ⋀[ℝ]^0 (TangentSpace S₀ p) ≃ₗ[ℝ] NormalFiber F.immersion F.geometry.ambientMetric p := by
  apply LinearEquiv.ofBijective (normalLineMap F p)
  have inj : Function.Injective (normalLineMap F p) := by
    intro x y he
    apply (scalar (S := S₀) p).injective
    have hf := congrArg (fun v => F.geometry.normalMetric.form p v (F.normal.val p)) he
    simpa only [normalLineMap_apply, map_smul, LinearMap.smul_apply, F.unit, smul_eq_mul, mul_one] using hf
  letI := SmoothManifolds.ConstantRankBundles.finite_fiber (line S₀).bundle p
  letI := SmoothManifolds.ConstantRankBundles.finite_fiber (N).bundle p
  refine ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  rw [SmoothManifolds.ConstantRankBundles.finrank_fiber (line S₀).bundle p,
    SmoothManifolds.ConstantRankBundles.finrank_fiber (N).bundle p]
  rfl

private theorem normalLine_smooth :
    IsSmoothMap (line S₀).bundle.totalManifold (N).bundle.totalManifold
      (fun q => (⟨q.proj, normalLineMap F q.proj q.snd⟩ :
        Bundle.TotalSpace (Euclidean 1) (fun p => NormalFiber F.immersion F.geometry.ambientMetric p))) := by
  apply SmoothManifolds.MetricSplittings.smooth_of_columns
    (line S₀).bundle (N).bundle (normalLineMap F)
  intro p
  obtain ⟨i, hi⟩ := (line S₀).bundle.covers p
  obtain ⟨j, hj⟩ := (N).bundle.covers p
  refine ⟨i, j, hi, hj, fun l => ?_⟩
  have hf := smooth_on_coordinate_column (lineBundle S₀) (fun q x => scalar (S := S₀) q x)
    scalar_smooth i l p hi
  let v : P → Euclidean 1 := fun q => (((N).bundle.trivialization j) ⟨q, F.normal.val q⟩).2
  have hn : VectorSmoothAt S₀.smoothStructure.val v p :=
    SmoothManifolds.SectionExtension.coordinates_smoothAt (N).bundle j hj (F.normal.property p)
  have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × Euclidean 1 => z.1 • z.2) :=
    contDiff_fst.smul contDiff_snd
  refine ((hf.prod hn).postcomp hmul).congr ?_
  have hjO : IsOpen ((N).bundle.baseSet j) :=
    (N).bundle.trivialization_baseSet j ▸ ((N).bundle.trivialization j).open_baseSet
  filter_upwards [hjO.mem_nhds hj] with q hqj
  let x := ((lineBundle S₀).trivialization i).symm q (Pi.single l 1)
  change scalar (S := S₀) q x • v q =
    (((N).bundle.trivialization j) ⟨q, normalLineMap F q x⟩).2
  rw [normalLineMap_apply]
  exact (((N).bundle.fiberCoordinates j q hqj).map_smul
    (scalar (S := S₀) q x) (F.normal.val q)).symm

private def normalLineIso : SmoothBundleIso (line S₀).bundle (N).bundle :=
  ⟨normalLineEquiv F, normalLine_smooth F,
    SmoothManifolds.MetricSplittings.inverse_smooth (line S₀).bundle (N).bundle
      (normalLineEquiv F) (normalLine_smooth F)⟩

-- The differentiated squared norm vanishes, and the normal fiber is a line.
private theorem unit_parallel (X : Field S₀) : F.geometry.normalConnection.cov X F.normal = 0 := by
  have hm := F.geometry.normalMetricCompatible X F.normal F.normal
  apply section_ext
  intro p
  let w := (F.geometry.normalConnection.cov X F.normal).val p
  obtain ⟨x, hx⟩ := (normalLineEquiv F p).surjective w
  change normalLineMap F p x = w at hx
  have hd : scalarDerivative S₀ (fun q => F.geometry.normalMetric.form q (F.normal.val q) (F.normal.val q))
      p (X.val p) = 0 := by
    rw [funext F.unit]
    exact scalarDerivative_const S₀ 1 p (X.val p)
  have hr : 0 = F.geometry.normalMetric.form p w (F.normal.val p) +
      F.geometry.normalMetric.form p (F.normal.val p) w :=
    hd.symm.trans (hm p)
  rw [← hx, normalLineMap_apply, map_smul, map_smul, LinearMap.smul_apply, F.unit,
    smul_eq_mul, mul_one] at hr
  have hz : scalar (S := S₀) p x = 0 := by linarith
  rw [section_zero_apply]
  change w = 0
  rw [← hx, normalLineMap_apply, hz, zero_smul]

private theorem map_normalSection (t : Section (line S₀).bundle) :
    Geo0702.BundleData.mapBundleSection (isoMorphism (G := F.geometry) (normalLineIso F)) t =
      mulSection (coefficient t) F.normal := by
  apply section_ext
  intro p
  change scalar (S := S₀) p (t.val p) • F.normal.val p = (coefficient t).val p • F.normal.val p
  rw [coefficient_apply]

private theorem normal_intertwines (X : Field S₀) (s : Section (line S₀).bundle) :
    let L := isoMorphism (G := F.geometry) (normalLineIso F)
    F.geometry.normalConnection.cov X (Geo0702.BundleData.mapBundleSection L s) =
      Geo0702.BundleData.mapBundleSection L ((lineConnection S₀).cov X s) := by
  dsimp only
  let C := F.geometry.normalConnection
  have hz : mulSection (coefficient s) (0 : Section (N).bundle) = 0 := by
    apply section_ext
    intro p
    simp only [ConnectionForms.mulSection_apply, section_zero_apply, smul_zero]
  have hp : mulSection (coefficient s) (C.cov X F.normal) = 0 :=
    (congrArg (fun t : Section (N).bundle => mulSection (coefficient s) t)
      (unit_parallel F X)).trans hz
  let a : Section (N).bundle := mulSection (act S₀ X (coefficient s)) F.normal
  calc
    _ = C.cov X (mulSection (coefficient s) F.normal) :=
      congrArg (C.cov X) (map_normalSection F s)
    _ = a + mulSection (coefficient s) (C.cov X F.normal) :=
      C.leibniz X (coefficient s) F.normal
    _ = a + 0 := congrArg (fun t : Section (N).bundle => a + t) hp
    _ = a := add_zero a
    _ = mulSection (coefficient ((lineConnection S₀).cov X s)) F.normal :=
      congrArg (fun k : GlobalSmooth S₀ => mulSection k F.normal) (cov_coefficient X s).symm
    _ = _ := (map_normalSection F ((lineConnection S₀).cov X s)).symm

private theorem normal_preservesForm (p : P) (x y : TangentSpace S₀ p) :
    normalLineMap F p ((normalData A).form p x y) = F.geometry.secondFundamental p x y := by
  let yN := F.geometry.secondFundamental p x y
  obtain ⟨z, hz⟩ := (normalLineEquiv F p).surjective yN
  change normalLineMap F p z = yN at hz
  have hs := F.geometry.shape_pairing p (F.normal.val p) x y
  rw [DFunLike.congr_fun (F.shape p) x] at hs
  change pairing h p (A.linear p x) y =
    F.geometry.normalMetric.form p yN (F.normal.val p) at hs
  rw [← hz, normalLineMap_apply, map_smul, LinearMap.smul_apply, F.unit, smul_eq_mul, mul_one] at hs
  change normalLineMap F p ((normalData A).form p x y) = yN
  rw [← hz, normalLineMap_apply, form_scalar, hs, normalLineMap_apply]

private def toRealization (A : ShapeField h) (F : MarkedImmersion A) :
    Realization h (euclideanModel 3).metric (normalData A) where
  map := F.f
  immersion := F.immersion
  geometry := F.geometry
  normalIso := normalLineIso F
  isometricNormal := normalLineMap_isometry F
  intertwines := normal_intertwines F
  preservesForm := normal_preservesForm F

private theorem trivialization_unit (p : P) :
    trivializationValue (toRealization A F) p (0, (lineUnit S₀).val p) =
      F.cartesianNormal p := by
  change (euclideanModel 3).coordinates (F.f p) (F.immersion.differential p 0 +
    (normalLineMap F p ((lineUnit S₀).val p)).val) = _
  rw [map_zero, zero_add, normalLineMap_apply, unit_scalar, one_smul]
  rfl

theorem uniqueness : Specs.Geo0702.Immersion.C0605.Uniqueness := by
  intro P _ _ S₀ h A F G
  obtain ⟨⟨L, b, hL, hf, hn⟩, _⟩ :=
    EuclideanRigidity.euclidean_rigidity («B» := lineBundle S₀) (toRealization A F) (toRealization A G)
  refine ⟨L, b, hL, hf, fun p => ?_⟩
  exact (trivialization_unit G p).symm.trans
    ((hn p (0, (lineUnit S₀).val p)).trans (congrArg L (trivialization_unit F p)))

end Rigidity
end Geo0702.Immersion.C0605Rigidity
