import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0503
import MathGenome.Internal.RiemannianGeometry01.Geo0701.VolumeRatioEquality
import MathGenome.Internal.RiemannianGeometry01.Geo0701.DensityEquality
import MathGenome.Internal.RiemannianGeometry01.Geo0701.FullRegularBall
import MathGenome.Internal.RiemannianGeometry01.Geo0701.TracePolarRigidity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PolarIsometry
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PolarVolumeConverse

set_option autoImplicit false

open scoped ENNReal Topology

namespace Geo0701.C0503

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.CompletenessData P202.GeodesicData P202.PolarComparisonData P202.PolarIntegrationData
  P202.BishopGromovData P202.SpaceFormData P202.HyperboloidData P202.ModelPolarData
  P202.ConstantCurvaturePolarData P202.ExponentialData P202.CutTimeData
  P202.CompleteExponentialData P202.PolarVolumeData
open _root_.Specs.Geo0701.C0503
open _root_.Specs.Geo0701.LocalScalar (laplacianValue)
open Set Filter

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem polar_metric_of_volume (g : RiemannianMetric S) (hn : 2 ≤ n)
    (hc : LengthMetricComplete g) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (Rm : CurvatureTensor S) (hRm : RepresentsCurvature C Rm)
    (k : ℝ) (hk : RicciLowerBound g Rm k)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F) (p : M)
    {r : ℝ} (hr : 0 < r) (hb : ENNReal.ofReal r < rho k)
    (hvol : ballVolume g p r =
      omega n * ENNReal.ofReal (∫ t in (0 : ℝ)..r, s k t ^ (n - 1))) :
    _root_.Specs.Geo0701.PolarIsometry.SourceBall g F p r k := by
  have hae := DensityEquality.ae_truncatedDensity_eq S g hn hc C hC Rm hRm k hk F hF p r hr hb hvol
  obtain ⟨hcut, hdensity⟩ :=
    FullRegularBall.full_regular_ball S g hn hc C hC Rm hRm F hF p k r hr hb hae
  refine ⟨hcut, ?_⟩
  have hlap (v : UnitDirection g p) (t : ℝ) (ht : 0 < t) (htr : t < r) :
      laplacianValue g C (lengthDistance g p) (fiberExponential F p (t • v.val)) =
        ((n - 1 : ℕ) : ℝ) * ModelFunctions.comparisonCotangent k t := by
    have hrad := (ENNReal.ofReal_lt_ofReal_iff hr).mpr htr
    have hmodel := (ModelFunctions.mem_comparisonInterval k t).2 ⟨ht, hrad.trans hb⟩
    have hpre : ENNReal.ofReal t < Geo0701Specs.RadialData.cutTime g F p v := by
      rw [C0401.completeCutTime g hc C hC F hF p v]
      exact hrad.trans_le (hcut v)
    have hdom := (PrecutSegment.precut_minimizing g C hC F hF p v ht hpre).2.1
    obtain ⟨_, hexp⟩ := RadialData.radialIdentity hF p v t hdom
    obtain ⟨D, hD⟩ := C0401.normalSystem g C hC Rm hRm F hF p v
    obtain ⟨_, _, hlog, htrace⟩ := C0401.density g C hC Rm hRm F hF p v D hD t ht hpre
    have hmodelLog := ((ModelIdentities.hasDerivAt_s k t).log
      (ModelIdentities.s_pos hmodel).ne').const_mul ((n - 1 : ℕ) : ℝ)
    have heq : (fun x => ((n - 1 : ℕ) : ℝ) * Real.log (s k x)) =ᶠ[𝓝 t]
        (fun x => Real.log (Geo0701Specs.RadialData.radialDensity g F p v x)) := by
      filter_upwards [Ioo_mem_nhds ht htr] with x hx
      change ((n - 1 : ℕ) : ℝ) * Real.log (s k x) =
        Real.log (P202.PolarVolumeData.radialDensity g F p (x, v))
      rw [hdensity x hx v, Real.log_pow]
      rfl
    rw [hexp, ← htrace]
    exact hlog.unique (hmodelLog.congr_of_eventuallyEq heq.symm)
  intro t w ht htr hw
  have hw' : tangentNorm g p w = 1 := by
    rw [tangentNorm, hw, Real.sqrt_one]
  exact TracePolarRigidity.polar_metric g hn hc C hC Rm hRm F hF p k r hk hr hb.le
    hcut hlap ⟨w, hw'⟩ t ht htr

private theorem centered_isometry_of_identification
    {X : Type v} [TopologicalSpace X] [ConnectedSpace X]
    {T : SmoothManifold n .euclidean X}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {C : Connection (tangentBundle S)} {D : Connection (tangentBundle T)}
    {F : CurveFamily (Phase S)} {G : CurveFamily (Phase T)}
    {p : M} {o : X} {r : ℝ}
    (hC : IsLeviCivita g C) (hD : IsLeviCivita h D)
    (hF : IsMaximalFamily S C F) (hG : IsMaximalFamily T D G)
    (hi : _root_.Specs.Geo0701.PolarIsometry.BallIdentification g h F G p o r) :
    HasCenteredPolarIsometry g h p o r := by
  obtain ⟨⟨A, hA⟩, hall⟩ := hi
  obtain ⟨f, j, hiso, hp, _, hpolar, _⟩ := hall A hA
  exact ⟨F, G, f, j, hiso, hp, ⟨C, hC, hF⟩, ⟨D, hD, hG⟩, A, hA, hpolar⟩

private theorem isometric_to_model (g : RiemannianMetric S) (hn : 2 ≤ n)
    (hc : LengthMetricComplete g) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F) (p : M)
    {k r : ℝ} (hr : 0 < r) (hb : ENNReal.ofReal r < rho k)
    (hp : _root_.Specs.Geo0701.PolarIsometry.SourceBall g F p r k)
    {V : ℝ → ℝ≥0∞} (hV : IsModelVolume n k V) :
    IsometricToModelBall g p r k V := by
  rcases hV with ⟨rfl, B, hB, o, rfl⟩ | ⟨a, ha, rfl, A, B, hB, o, rfl⟩ |
    ⟨a, ha, rfl, T, h, D, hchart, hind, hD, hcomplete, o, rfl⟩
  · let : ConnectedSpace (E n) := hB.1
    obtain ⟨G, hG⟩ := P202.Geometry.ExponentialNormalCoordinates.family_exists B.manifold B.connection
    have hi := PolarIsometry.euclidean g hn hc C hC F hF p r hr hp B hB G hG o
    exact Or.inl ⟨rfl, B, hB, o, rfl,
      centered_isometry_of_identification hC B.leviCivita hF hG hi⟩
  · let : ConnectedSpace (Sphere n a) := hB.1
    have hpos : 0 < (a ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos ha)
    have hscale : (Real.sqrt ((a ^ 2)⁻¹))⁻¹ = a := by
      rw [Real.sqrt_inv, Real.sqrt_sq ha.le, inv_inv]
    obtain ⟨G, hG⟩ := P202.Geometry.ExponentialNormalCoordinates.family_exists B.manifold B.connection
    have hiso := PolarIsometry.spherical g hn hc C hC F hF p r ((a ^ 2)⁻¹) hr hpos hb.le hp
    rw [hscale] at hiso
    exact Or.inr (Or.inl ⟨a, ha, rfl, A, B, hB, o, rfl,
      centered_isometry_of_identification hC B.leviCivita hF hG (hiso A B hB G hG o)⟩)
  · have hneg : -(a ^ 2)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_pos ha))
    have hscale : (Real.sqrt (-(-(a ^ 2)⁻¹)))⁻¹ = a := by
      rw [neg_neg, Real.sqrt_inv, Real.sqrt_sq ha.le, inv_inv]
    obtain ⟨hconnected, hsimply⟩ := P202.Geometry.HyperbolicHalfSpace.models.2.2.1 n a ha
    let : ConnectedSpace (Hyperboloid n a) := hconnected
    obtain ⟨G, hG⟩ := P202.Geometry.ExponentialNormalCoordinates.family_exists T D
    have hiso := @PolarIsometry.hyperbolic n M _ _ S g hn hc C hC F hF p r
      (-(a ^ 2)⁻¹) hr hneg hp
    rw [hscale] at hiso
    exact Or.inr (Or.inr ⟨a, ha, rfl, T, h, D, hchart, hind, hD, hcomplete,
      hconnected, o, hsimply, rfl, centered_isometry_of_identification hC hD hF hG
        (hiso T h hchart hind hcomplete D hD G hG o)⟩)

private theorem subball_volume_eq (g : RiemannianMetric S) (hn : 2 ≤ n)
    (hc : LengthMetricComplete g) (p : M) {r k : ℝ} (hr : 0 < r)
    (hb : ENNReal.ofReal r < rho k) {V : ℝ → ℝ≥0∞}
    (hi : IsometricToModelBall g p r k V) {x : ℝ} (hx : 0 < x) (hxr : x ≤ r) :
    ballVolume g p x = V x := by
  obtain ⟨hflat, hround, hhyper⟩ := PolarVolumeConverse.volume_converse S g hn hc p r hr
  rcases hi with ⟨rfl, B, hB, o, rfl, F, G, f, j, hf⟩ |
    ⟨a, ha, rfl, A, B, hB, o, rfl, F, G, f, j, hf⟩ |
    ⟨a, ha, rfl, T, h, D, hchart, hind, hD, hcomplete, hX, o, _, rfl, F, G, f, j, hf⟩
  · exact (hflat B hB o F G f j hf x hx hxr).1
  · exact (hround a ha hb A B hB o F G f j hf x hx hxr).1
  · let : ConnectedSpace (Hyperboloid n a) := hX
    exact (hhyper a ha T h D hchart hind hD hcomplete o F G f j hf x hx hxr).1

theorem volume_rigidity : volume_rigidityType.{u} := by
  intro n M _ _ S g hn hc C hC Rm hRm k hk p r hr hb V hV
  have hmem := (ModelFunctions.mem_comparisonInterval k r).2 ⟨hr, hb⟩
  have hformula := P202.Geometry.BishopGromov.model_ball_formula
    P202.Geometry.PolarVolumeIntegration.model_volume hn hV r hr (fun h => (hmem.2 h).le)
  have hforward (hvol : ballVolume g p r =
      omega n * ENNReal.ofReal (∫ t in (0 : ℝ)..r, s k t ^ (n - 1))) :
      IsometricToModelBall g p r k V := by
    obtain ⟨F, hF⟩ := P202.Geometry.ExponentialNormalCoordinates.family_exists S C
    exact isometric_to_model g hn hc C hC F hF p hr hb
      (polar_metric_of_volume g hn hc C hC Rm hRm k hk F hF p hr hb hvol) hV
  have hratiOne (hi : IsometricToModelBall g p r k V) (x : ℝ) (hx : 0 < x) (hxr : x ≤ r) :
      volumeRatio g p V x = 1 := by
    have hm := C0511.model_volume_formula hn hV x hx (fun h => hxr.trans (hmem.2 h).le)
    unfold volumeRatio
    rw [subball_volume_eq g hn hc p hr hb hi hx hxr, div_self hm.2.1.ne']
  refine ⟨⟨hforward, fun hi => (subball_volume_eq g hn hc p hr hb hi hr le_rfl).trans hformula⟩,
    ⟨?_, ?_⟩⟩
  · intro hvol
    have hi := hforward hvol
    refine ⟨r / 2, by linarith, by linarith, ?_⟩
    rw [hratiOne hi (r / 2) (by linarith) (by linarith), hratiOne hi r hr le_rfl]
  · rintro ⟨r₀, hr₀, hlt, heq⟩
    exact (volumeRatioEquality S g hn hc C hC Rm hRm k hk V hV p r₀ r hr₀ hlt hmem heq).trans hformula

end Geo0701.C0503
