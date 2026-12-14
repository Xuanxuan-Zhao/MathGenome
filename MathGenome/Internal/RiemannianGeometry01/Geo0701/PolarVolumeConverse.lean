import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PolarVolumeConverse
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RegularPolarChart
import MathGenome.Internal.RiemannianGeometry01.Geo0701.OpenIsometryDerivative
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelRadius
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0511

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section
open scoped ENNReal Topology

namespace Geo0701.PolarVolumeConverse

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CompletenessData P202.GeodesicData P202.PolarIntegrationData
  P202.CompleteExponentialData P202.CutTimeData P202.SpaceFormData P202.HyperboloidData
  P202.ModelPolarData P202.ConnectionData P202.LeviCivitaData P202.ExponentialData
  P202.VolumeData
open P202.Geometry
open Geo0701.Specs.OpenIsometry (CenteredPolarIsometryValue)
open Set Filter MeasureTheory

universe u v

private theorem cut_bound {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)}
    (hn : 2 ≤ n) (hc : LengthMetricComplete g) (hC : IsLeviCivita g C)
    (hF : IsMaximalFamily S C F) (p : M) {r : ℝ} (hr : 0 < r)
    (hrad : ∀ w, tangentNorm g p w < r →
      lengthDistance g p (fiberExponential F p w) = tangentNorm g p w) :
    ∀ v : UnitDirection g p, ENNReal.ofReal r ≤ cutTime g F p v := by
  intro v
  by_contra! hlt
  have hfin : cutTime g F p v ≠ ⊤ := ne_of_lt (hlt.trans_le le_top)
  have htr : (cutTime g F p v).toReal < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp
    (by simpa only [ENNReal.ofReal_toReal hfin] using hlt)
  let t := ((cutTime g F p v).toReal + r) / 2
  have ht : 0 < t := by dsimp [t]; linarith [ENNReal.toReal_nonneg (a := cutTime g F p v)]
  have htn : tangentNorm g p (t • v.val) = t := by
    rw [SmoothMetrics.tangentNorm_smul, abs_of_pos ht, v.property, mul_one]
  have htm : t ∈ minimizingTimes g F p v :=
    ⟨ht.le, (hrad _ (by rw [htn]; dsimp [t]; linarith)).trans htn⟩
  have hle := ((Geo0701.C0210Fixed.minimizing_interval S g
    (by omega) hc C hC F hF p v).2.2.2.1 t).mp htm
  rw [← ENNReal.ofReal_toReal hfin] at hle
  have := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle.2
  dsimp [t] at this
  linarith

private theorem chart_volume {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val) :
    P202.CutNullData.volume g c.source =
      ∫⁻ x, chartLIntegrand g (c.source.indicator 1)
        (tangentStructure S).fiberCoordinates c hc x := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hreg, hfin, hint, hchart⟩ := RiemannianVolume.measure_chart_exists g
  have heq : μ = P202.CutNullData.volume g :=
    (RiemannianVolume.measure_representation_exists g).choose_spec.2 μ ⟨hreg, hfin, hint⟩
  rw [← heq, ← lintegral_indicator_one c.open_source.measurableSet]
  exact (hchart _ c hc).1 _ (measurable_const.indicator c.open_source.measurableSet)
    support_indicator_subset

private theorem paired_chart_volume {n : ℕ} {M : Type u} {X : Type v}
    [TopologicalSpace M] [TopologicalSpace X]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean X}
    (g : RiemannianMetric S) (h : RiemannianMetric T) (f : M → X)
    (c : ModelChart n .euclidean M) (d : ModelChart n .euclidean X)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (htarget : c.target = d.target)
    (hcoord : ∀ y ∈ c.source, f y ∈ d.source ∧ (c y).val = (d (f y)).val)
    (hiso : ∀ y ∈ c.source, ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f y ∧
      ∃ L : TangentSpace S y →ₗ[ℝ] TangentSpace T (f y),
        P202.Geometry.KillingHopf.Transport.CrossDifferential S T f y L ∧
        ∀ a b, pairing h (f y) (L a) (L b) = pairing g y a b) :
    P202.CutNullData.volume g c.source = P202.CutNullData.volume h d.source := by
  rw [chart_volume g c hc, chart_volume h d hd]
  apply lintegral_congr
  intro x
  have hx : x ∈ modelSet n .euclidean := by simp [modelSet]
  let z : ModelSpace n .euclidean := ⟨x, hx⟩
  by_cases hz : (⟨x, hx⟩ : ModelSpace n .euclidean) ∈ c.target
  · have hzd : (⟨x, hx⟩ : ModelSpace n .euclidean) ∈ d.target := htarget ▸ hz
    have hy := c.map_target hz
    obtain ⟨hf, L, hL, hpair⟩ := hiso (c.symm z) hy
    obtain ⟨hfy, _⟩ := hcoord (c.symm z) hy
    have hpoint : f (c.symm z) = d.symm z := by
      have hcd := (hcoord (c.symm z) hy).2
      rw [c.right_inv hz] at hcd
      have he : d (f (c.symm z)) = z := Subtype.ext hcd.symm
      exact (d.left_inv hfy).symm.trans (congrArg d.symm he)
    let K := (tangentStructure S).fiberCoordinates
    let J := (tangentStructure T).fiberCoordinates
    let B := K.equiv c hc (c.symm z) hy
    let D := J.equiv d hd (f (c.symm z)) hfy
    have hderiv (w : TangentSpace S (c.symm z)) : D (L w) = B w := by
      have hevent : (fun y => id (c y).val) =ᶠ[𝓝 (c.symm z)] (fun y => (d (f y)).val) := by
        filter_upwards [c.open_source.mem_nhds hy] with y hys
        exact (hcoord y hys).2
      have he := Geo0701.crossDifferentialAt_jacobian f (c.symm z) hf
        L hL c d hc hd hy hfy B D (K.isCoordinates c hc _ hy) (J.isCoordinates d hd _ hfy)
        univ id isOpen_univ (mem_univ _) contDiff_id.contDiffOn hevent w
      simpa using he
    have hgram (q : d.source) (hq : f (c.symm z) = q.val) :
        gramMatrix g K c hc ⟨c.symm z, hy⟩ = gramMatrix h J d hd q := by
      rcases q with ⟨q, hqsource⟩
      dsimp at hq
      subst q
      ext i j
      change pairing g (c.symm z) (B.symm _) (B.symm _) =
        pairing h (f (c.symm z)) (D.symm _) (D.symm _)
      have hvec (a : Euclidean n) : L (B.symm a) = D.symm a :=
        D.injective (by rw [hderiv, B.apply_symm_apply, D.apply_symm_apply])
      rw [← hvec, ← hvec, hpair]
    have hG := hgram ⟨d.symm z, d.map_target hzd⟩ hpoint
    simp only [chartLIntegrand, dite_eq_left hx, dite_eq_left hz, dite_eq_left hzd,
      indicator_of_mem hy, indicator_of_mem (d.map_target hzd), Pi.one_apply, one_mul]
    rw [hG]
  · have hzd : (⟨x, hx⟩ : ModelSpace n .euclidean) ∉ d.target := htarget ▸ hz
    simp only [chartLIntegrand, dite_eq_left hx, dite_eq_right hz, dite_eq_right hzd]

private theorem volumes_of_radial_model {n : ℕ} {M : Type u} {X : Type v}
    [TopologicalSpace M] [TopologicalSpace X] [ConnectedSpace M] [ConnectedSpace X]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean X}
    (g : RiemannianMetric S) (h : RiemannianMetric T) (hn : 2 ≤ n)
    (hc : LengthMetricComplete g) (hhc : LengthMetricComplete h)
    (p : M) (o : X) {r : ℝ} (hr : 0 < r)
    (F : CurveFamily (Phase S)) (G : CurveFamily (Phase T)) (f : M → X) (j : X → M)
    (hiso : CenteredPolarIsometryValue g h F G p o r f j)
    (hrad : ∀ w, tangentNorm h o w < r →
      lengthDistance h o (fiberExponential G o w) = tangentNorm h o w) :
    ∀ s : ℝ, 0 < s → s ≤ r → ballVolume g p s = modelVolume h o s := by
  obtain ⟨⟨_, _, _, _, _, _, hmetric, _⟩, _, ⟨C, hC, hF⟩, ⟨D, hD, hG⟩, A, hA, hpolar⟩ :=
    hiso
  have hnorm (w : TangentSpace S p) : tangentNorm h o (A w) = tangentNorm g p w := by
    change Real.sqrt (pairing h o (A w) (A w)) = Real.sqrt (pairing g p w w)
    rw [hA]
  have htcut := cut_bound hn hhc hD hG o hr hrad
  obtain ⟨E, hE⟩ := ExponentialNormalCoordinates.orthonormal_exists T h o
  obtain ⟨d, hd, _⟩ :=
    (RegularPolarChart.normal_chart_of_le_cut_time T h hn hhc D hD G hG o r hr htcut).2 E hE
  have htinj : Set.InjOn (fiberExponential G o) {w | tangentNorm h o w < r} := by
    intro w hw w' hw' he
    let x : ModelSpace n .euclidean := ⟨E w, by simp [modelSet]⟩
    let x' : ModelSpace n .euclidean := ⟨E w', by simp [modelSet]⟩
    have hx : tangentNorm h o (E.symm x.val) < r := by simpa [x] using hw
    have hx' : tangentNorm h o (E.symm x'.val) < r := by simpa [x'] using hw'
    have ht : x ∈ d.target := hd.2.2.2.2.1.symm ▸ hx
    have ht' : x' ∈ d.target := hd.2.2.2.2.1.symm ▸ hx'
    have he' : d.symm x = d.symm x' := by
      simpa only [← (hd.2.2.2.2.2 x hx).2, ← (hd.2.2.2.2.2 x' hx').2,
        x, x', LinearEquiv.symm_apply_apply] using he
    exact E.injective (congrArg Subtype.val (d.symm.injOn ht ht' he'))
  have hfull := HopfRinow.full_exponential_of_geodesicallyComplete C
    ((HopfRinow.hopf_rinow S g C hC).1.mp hc) F hF p
  have hsrc (w : TangentSpace S p) (hw : tangentNorm g p w < r) :
      lengthDistance g p (fiberExponential F p w) = tangentNorm g p w := by
    have hmem := (CompleteExponentialMinimizers.distance_exponential_le_norm
      g C hC F hF p hfull w).trans_lt hw
    obtain ⟨z, hz, hzd⟩ := Geo0701.C0301.minimizingInitialVectorExists
      g C hC hc F hF p (fiberExponential F p w)
    have hzr := hzd.trans_lt hmem
    have he := ((hpolar z hzr).2.2.symm.trans (congrArg f hz)).trans (hpolar w hw).2.2
    have hzw := A.injective (htinj (by rw [mem_setOf_eq, hnorm]; exact hzr)
      (by rw [mem_setOf_eq, hnorm]; exact hw) he)
    simpa only [hzw] using hzd.symm
  have hscut := cut_bound hn hc hC hF p hr hsrc
  let B := A.trans E
  have hnorm' (x : Euclidean n) :
      tangentNorm g p (B.symm x) = tangentNorm h o (E.symm x) := by
    simpa [B] using (hnorm (A.symm (E.symm x))).symm
  have hB : IsOrthonormalCoordinates g p B := by
    intro i j
    rw [← hA]
    simpa [B] using hE i j
  intro s hs hsr
  obtain ⟨c, hcn, hcs⟩ :=
    (RegularPolarChart.normal_chart_of_le_cut_time S g hn hc C hC F hF p s hs
      (fun v => (ENNReal.ofReal_le_ofReal hsr).trans (hscut v))).2 B hB
  obtain ⟨e, hen, hes⟩ :=
    (RegularPolarChart.normal_chart_of_le_cut_time T h hn hhc D hD G hG o s hs
      (fun v => (ENNReal.ofReal_le_ofReal hsr).trans (htcut v))).2 E hE
  obtain ⟨_, hc', _, _, hct, hce⟩ := hcn
  obtain ⟨_, he', _, _, het, hee⟩ := hen
  have hsame : c.target = e.target := by
    rw [hct, het]
    ext x
    simp only [mem_setOf_eq, hnorm']
  have hcoord (y : M) (hy : y ∈ c.source) : f y ∈ e.source ∧ (c y).val = (e (f y)).val := by
    have hcy := c.map_source hy
    have hcy' : c y ∈ e.target := hsame ▸ hcy
    have hw : tangentNorm g p (B.symm (c y).val) < s := by rwa [hct] at hcy
    have hw' : tangentNorm h o (E.symm (c y).val) < s := by rwa [het] at hcy'
    have h1 := (hce (c y) hw).2.trans (c.left_inv hy)
    have h2 := (hee (c y) hw').2
    have hfy : f y = e.symm (c y) := by
      have hp := (hpolar (B.symm (c y).val) (hw.trans_le hsr)).2.2
      rw [h1] at hp
      exact (by simpa [B] using hp : f y = fiberExponential G o (E.symm (c y).val)).trans h2
    exact ⟨hfy ▸ e.map_target hcy', congrArg Subtype.val
      ((e.right_inv hcy').symm.trans (congrArg e hfy.symm))⟩
  have hsub : c.source ⊆ metricBall g p r := by
    rw [hcs]
    exact fun _ hy => lt_of_lt_of_le hy hsr
  have hv := paired_chart_volume g h f c e hc' he' hsame hcoord
    (fun y hy => hmetric y (hsub hy))
  simpa only [hcs, hes, ballVolume, modelVolume] using hv


private theorem sphere_radius {a : ℝ} (ha : 0 < a) :
    Real.pi / Real.sqrt ((a ^ 2)⁻¹) = Real.pi * a := by
  rw [Real.sqrt_inv, Real.sqrt_sq ha.le, div_inv_eq_mul]

theorem volume_converse : Specs.Geo0701.PolarVolumeConverse.volume_converseType.{u} := by
  intro n M _ _ S g hn hg p r hr
  refine ⟨?_, ?_, ?_⟩
  · intro L hL o F G f j hiso s hs hsr
    let : ConnectedSpace (E n) := hL.1
    obtain ⟨D, hD, hG⟩ := hiso.2.2.2.1
    have he := LeviCivita.uniqueness L.metric D L.connection hD L.leviCivita
    subst D
    obtain ⟨_, _, _, _, _, _, _, hrad, _, _⟩ :=
      ModelRadius.euclidean n hn L hL G hG o
    have hv := volumes_of_radial_model g L.metric hn hg hL.2.2.1 p o hr F G f j hiso
      (fun w _ => (hrad w).2.2) s hs hsr
    have hm : P202.BishopGromovData.IsModelVolume n 0 (modelVolume L.metric o) :=
      Or.inl ⟨rfl, L, hL, o, rfl⟩
    refine ⟨hv, ?_⟩
    rw [hv]
    exact (C0511.model_volume_formula hn hm s hs (fun hk => (lt_irrefl _ hk).elim)).1
  · intro a ha hb L B hB o F G f j hiso s hs hsr
    let : ConnectedSpace (Sphere n a) := hB.1
    have hk : 0 < (a ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos ha)
    have hr' : r < Real.pi * a := by
      rw [rho, ite_eq_left hk, sphere_radius ha] at hb
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos Real.pi_pos ha)).mp hb
    obtain ⟨D, hD, hG⟩ := hiso.2.2.2.1
    have he := LeviCivita.uniqueness B.metric D B.connection hD B.leviCivita
    subst D
    obtain ⟨_, hrad⟩ := (ModelRadius.spherical n hn a ha L B hB).1.2 G hG o
    have hv := volumes_of_radial_model g B.metric hn hg hB.2.2.1 p o hr F G f j hiso
      (fun w hw => (hrad w).2 (hw.trans hr').le) s hs hsr
    have hm : P202.BishopGromovData.IsModelVolume n ((a ^ 2)⁻¹) (modelVolume B.metric o) :=
      Or.inr (Or.inl ⟨a, ha, rfl, L, B, hB, o, rfl⟩)
    refine ⟨hv, ?_⟩
    rw [hv]
    exact (C0511.model_volume_formula hn hm s hs
      (fun _ => by rw [sphere_radius ha]; exact hsr.trans hr'.le)).1
  · intro a ha T h D hproj hind hD hhc _ o F G f j hiso s hs hsr
    obtain ⟨D', hD', hG⟩ := hiso.2.2.2.1
    have he := LeviCivita.uniqueness h D' D hD' hD
    subst D'
    obtain ⟨_, _, _, _, _, _, _, hrad, _, _⟩ :=
      (ModelRadius.hyperbolic n hn a ha T h D hproj hind hD).1 G hG o
    have hv := volumes_of_radial_model g h hn hg hhc p o hr F G f j hiso
      (fun w _ => (hrad w).2.2) s hs hsr
    have hm : P202.BishopGromovData.IsModelVolume n (-(a ^ 2)⁻¹) (modelVolume h o) :=
      Or.inr (Or.inr ⟨a, ha, rfl, T, h, D, hproj, hind, hD, hhc, o, rfl⟩)
    refine ⟨hv, ?_⟩
    rw [hv]
    exact (C0511.model_volume_formula hn hm s hs
      (fun hk => ((not_lt_of_ge (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg a)))) hk).elim)).1

end Geo0701.PolarVolumeConverse
