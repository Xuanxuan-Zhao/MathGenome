import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.GlobalReflections
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Normal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Reflection
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteLocalIsometry

set_option autoImplicit false

noncomputable section

namespace Geo0702

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open P202.GeodesicData P202.ExponentialData P202.ExponentialJacobiData
open P202.Geometry.CompleteLocalIsometry (mapPhase localIsometry_geodesic)
open P202.Geometry.GeodesicIVP (affineInterval overlap_unique)
open Specs.Geo0702.Holonomy.GlobalReflections

universe u

abbrev scaleMetric := @scaleMetricValue

private theorem phase_cast {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {x y : M} (h : x = y) (v : TangentSpace S y) :
    (⟨x, (castTangent S h).symm v⟩ : Phase S) = ⟨y, v⟩ := by
  subst y
  rfl

theorem isometricReflection_reversesGeodesic : IsometricReflectionReversesGeodesic.{u} := by
  intro n M _ S g p s hiso hcenter I q hzero hbase hq
  subst p
  obtain ⟨hfix, hdiff⟩ := hcenter
  have hi := isometry_isLocal hiso
  let C := leviCivitaConnection g
  have hC := leviCivitaConnection_spec g
  have hmap := localIsometry_geodesic g g s.toEquiv hi C C hC hC hq
  let J := affineInterval I (-1) 0 (neg_ne_zero.mpr one_ne_zero)
  have hrev : IsGeodesicOn S C J.carrier (affineCurve S q (-1) 0) :=
    isAffineGeodesicOn_reparam S C I.carrier q (-1) 0 hq
  have hJ (t : ℝ) : t ∈ J.carrier ↔ -t ∈ I.carrier := by
    change (-1 : ℝ) * t + 0 ∈ I.carrier ↔ _
    rw [add_zero, neg_one_mul]
  have hinit : mapPhase g g s.toEquiv hi q 0 = affineCurve S q (-1) 0 0 := by
    obtain ⟨L, _, hL⟩ :=
      SmoothManifolds.differential_exists S S s.toEquiv hi.1.1 (q 0).1
    have heq := (hL _ (SmoothManifolds.differential_spec S S s.toEquiv hi.1.1 _)).trans
      (hL _ hdiff).symm
    unfold mapPhase affineCurve
    rw [heq]
    have hz : (-1 : ℝ) * 0 + 0 = 0 := by rw [mul_zero, add_zero]
    exact (phase_cast hfix ((-1 : ℝ) • (q 0).2)).trans
      (congrArg (fun t => (⟨(q t).1, (-1 : ℝ) • (q t).2⟩ : Phase S)) hz.symm)
  have hagree := overlap_unique S C I J (mapPhase g g s.toEquiv hi q)
    (affineCurve S q (-1) 0) hmap hrev 0 ⟨hzero, (hJ 0).mpr (by simpa using hzero)⟩ hinit
  intro t ht hneg
  have hpos := congrArg Sigma.fst (hagree (show t ∈ I.carrier ∩ J.carrier from
    ⟨ht, (hJ t).mpr hneg⟩))
  simpa only [mapPhase, affineCurve, add_zero, neg_one_mul] using hpos

private theorem isometricReflection_exponential {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S} {p : M}
    {s : Diffeomorph S.smoothStructure.val S.smoothStructure.val}
    (hiso : IsRiemannianIsometry g g s) (hcenter : HasReflectionCenter (S := S) s.toEquiv p)
    {v : TangentSpace S p}
    (hv : (⟨p, v⟩ : Phase S) ∈ exponentialDomain (riemannianGeodesicFamily g))
    (hneg : (⟨p, -v⟩ : Phase S) ∈ exponentialDomain (riemannianGeodesicFamily g)) :
    s.toEquiv (fiberExponential (riemannianGeodesicFamily g) p v) =
      fiberExponential (riemannianGeodesicFamily g) p (-v) := by
  let F := riemannianGeodesicFamily g
  let w : Phase S := ⟨p, v⟩
  have hF := riemannianGeodesicFamily_spec g w
  obtain ⟨hdom, hradial⟩ := riemannianExponential_radial g p v (-1)
  have hsmul : (-1 : ℝ) • v = -v := neg_one_smul ℝ v
  have hscaled : (⟨p, (-1 : ℝ) • v⟩ : Phase S) ∈ exponentialDomain F := by
    rw [hsmul]
    exact hneg
  have hnegativeTime := hdom.mpr hscaled
  have hexp : fiberExponential F p (-v) = (F.curve w (-1)).1 := by
    simpa only [Specs.Geo0702.Core.Geodesics.exponentialAtValue, hsmul] using
      hradial hscaled
  rw [hexp]
  exact isometricReflection_reversesGeodesic hiso hcenter (F.interval w) (F.curve w)
    hF.1 (congrArg Sigma.fst hF.2.1) hF.2.2.1 1 hv hnegativeTime

theorem isometricReflection_onNormalBall : IsometricReflectionOnNormalBall.{u} := by
  intro n M _ S g p s hiso hcenter E r c hc q hq
  let F := riemannianGeodesicFamily g
  let v := E.symm (c q).val
  have ht := c.map_source hq
  rw [hc.2.2.2.2.1] at ht
  have hnorm : tangentNorm g p v < r := ht
  obtain ⟨hv, hexp⟩ := hc.2.2.2.2.2 (c q) hnorm
  have hneg := (geodesicReflection_exponential hc v hnorm).1
  have hqexp : fiberExponential F p v = q := hexp.trans (c.left_inv hq)
  change s.toEquiv q = fiberExponential F p (-v)
  rw [← hqexp]
  exact isometricReflection_exponential hiso hcenter hv hneg

theorem globalIsometricReflection_iff_center : GlobalIsometricReflectionIffCenter.{u} := by
  intro n M _ S g p s
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hiso, hcenter⟩
    obtain ⟨r, U, E, c, hE, hc, _⟩ := normalBall_exists g p
    exact ⟨hiso, hcenter, E, r, c, hE, hc, isometricReflection_onNormalBall hiso hcenter hc⟩

theorem isometry_scaleMetric : IsometryScaleMetric.{u} := by
  intro n M _ S g a ha s
  let L := SmoothManifolds.differential S S s.toEquiv s.contDiff_toFun
  change (∀ p v w, a * pairing g (s.toEquiv p) (L p v) (L p w) = a * pairing g p v w) ↔
    (∀ p v w, pairing g (s.toEquiv p) (L p v) (L p w) = pairing g p v w)
  exact ⟨fun h p v w => mul_left_cancel₀ ha.ne' (h p v w),
    fun h p v w => congrArg (a * ·) (h p v w)⟩

theorem globalReflection_scaleMetric : GlobalReflectionScaleMetric.{u} := by
  intro n M _ S g a ha p s
  have h : IsGlobalIsometricReflection (scaleMetric g a ha) p s ↔
      IsGlobalIsometricReflection g p s := by
    exact (globalIsometricReflection_iff_center (scaleMetric g a ha) p s).trans
      ((and_congr_left' (isometry_scaleMetric g a ha s)).trans
        (globalIsometricReflection_iff_center g p s).symm)
  exact ⟨h, and_congr_left' h⟩

end Geo0702
