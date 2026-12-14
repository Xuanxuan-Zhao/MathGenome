import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PolarIsometry
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RegularPolarChart
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelRadius
import MathGenome.Internal.RiemannianGeometry01.Geo0701.OpenIsometryDerivative
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0211
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.NormalMinimality

set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable section

namespace Geo0701.PolarIsometry

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.CompleteExponentialData P202.ExponentialData
  P202.ExponentialJacobiData P202.CutTimeData P202.CurvatureData
  P202.PolarIntegrationData P202.ConstantCurvaturePolarData P202.SpaceFormData
  P202.ModelPolarData
open P202.Geometry.SmoothMetrics
open P202.Geometry.ExponentialNormalCoordinates (orthonormal_coordinates_exist
  zero_section_at normal_chart_coordinates)
open P202.Geometry.NormalMinimality (normal_chart_exp normal_chart_inverse)
open P202.Geometry.PolarVolumeIntegration (positive_curvature_radius negative_curvature_radius)
open Geo0701.Specs.OpenIsometry
open _root_.Specs.Geo0701.PolarIsometry
open Set Filter
open scoped ENNReal Topology

universe u v
variable {n : ℕ} {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean X}
  {g : RiemannianMetric S} {h : RiemannianMetric T} {p : M} {o : X}
  {F : CurveFamily (Phase S)} {G : CurveFamily (Phase T)} {r k : ℝ}

private theorem center_identification
    (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) (K : TangentSpace T o ≃ₗ[ℝ] Euclidean n)
    (hE : IsOrthonormalCoordinates g p E) (hK : IsOrthonormalCoordinates h o K) :
    ∀ a b, pairing h o ((E.trans K.symm) a) ((E.trans K.symm) b) = pairing g p a b := by
  intro a b
  have hE' (i j : Fin n) : (g.form p) (E.symm (Pi.single i 1)) (E.symm (Pi.single j 1)) =
      if i = j then 1 else 0 := hE i j
  have hK' (i j : Fin n) : (h.form o) (K.symm (Pi.single i 1)) (K.symm (Pi.single j 1)) =
      if i = j then 1 else 0 := hK i j
  change (h.form o) (K.symm (E a)) (K.symm (E b)) = (g.form p) a b
  rw [bilinear_coordinates K (h.form o), bilinear_coordinates E (g.form p)]
  simp only [LinearEquiv.apply_symm_apply, hE', hK']

private theorem identification_norm
    (A : TangentSpace S p ≃ₗ[ℝ] TangentSpace T o)
    (hA : ∀ a b, pairing h o (A a) (A b) = pairing g p a b)
    (w : TangentSpace S p) : tangentNorm h o (A w) = tangentNorm g p w :=
  congrArg Real.sqrt (hA w w)

private theorem radial_decomposition (t : ℝ) (ht : t ≠ 0) (v : TangentSpace S p)
    (hv : pairing g p v v = 1) (x : TangentSpace S p) :
    ∃ (a : ℝ) (w : TangentSpace S p), pairing g p w v = 0 ∧ a • v + t • w = x := by
  let a := pairing g p x v
  let w := t⁻¹ • (x - a • v)
  refine ⟨a, w, ?_, ?_⟩
  · simp only [w, pairing, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.sub_left]
    change t⁻¹ * (a - a * pairing g p v v) = 0
    rw [hv, mul_one, sub_self, mul_zero]
  · rw [show t • w = x - a • v by
      dsimp [w]
      rw [smul_smul, mul_inv_cancel₀ ht, one_smul]]
    abel

/-- The fiber derivative expressed using the actual chart coordinates
at the exponential endpoint. This also holds at zero. -/
private theorem chart_fiberDifferential
    {C : Connection (tangentBundle S)} (hF : IsMaximalFamily S C F)
    {E : TangentSpace S p ≃ₗ[ℝ] Euclidean n} {c : ModelChart n .euclidean M}
    (hc : IsNormalChart g F p E r c)
    (w : TangentSpace S p) (hw : tangentNorm g p w < r)
    (q : M) (hq : q ∈ c.source) (heq : fiberExponential F p w = q) :
    ∀ x y, pairing g q
      (((tangentStructure S).fiberCoordinates.equiv c hc.2.1 q hq).symm (E x))
      (((tangentStructure S).fiberCoordinates.equiv c hc.2.1 q hq).symm (E y)) =
        pairing g (fiberExponential F p w)
          (fiberDifferential S F p w x) (fiberDifferential S F p w y) := by
  subst q
  intro x y
  let K := (tangentStructure S).fiberCoordinates.equiv c hc.2.1 p hc.2.2.1
  let D := (tangentStructure S).fiberCoordinates.equiv c hc.2.1
    (fiberExponential F p w) hq
  let L := (K.symm.trans E).toContinuousLinearEquiv
  have hnear : ∀ᶠ y in 𝓝 (K w), tangentNorm g p (K.symm y) < r := by
    apply (P202.Geometry.NormalMinimality.coordinateNorm_continuous g p K).continuousAt.eventually_lt_const
    simpa only [LinearEquiv.symm_apply_apply] using hw
  have hderiv : HasFDerivAt (fun y : Euclidean n =>
      (c (fiberExponential F p (K.symm y))).val) L.toContinuousLinearMap (K w) := by
    apply L.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [hnear] with y hy
    exact (normal_chart_exp g F p E r c hc _ hy).2.2
  have hd' (x : TangentSpace S p) : D (fiberDifferential S F p w x) = E x := by
    have hd := P202.Geometry.ExponentialJacobi.differential_coordinates
      S C F hF p w (normal_chart_exp g F p E r c hc w hw).1
      c c hc.2.1 hc.2.1 hc.2.2.1 hq x
    change D (fiberDifferential S F p w x) =
      fderiv ℝ (fun y : Euclidean n => (c (fiberExponential F p (K.symm y))).val)
        (K w) (K x) at hd
    rw [hderiv.fderiv] at hd
    change D (fiberDifferential S F p w x) = E (K.symm (K x)) at hd
    rwa [LinearEquiv.symm_apply_apply] at hd
  rw [← hd' x, ← hd' y, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]


private theorem punctured_pullback
    (hg : HasPolarMetric g F p r k) (hh : HasPolarMetric h G o r k)
    (A : TangentSpace S p ≃ₗ[ℝ] TangentSpace T o)
    (hA : ∀ a b, pairing h o (A a) (A b) = pairing g p a b)
    (w : TangentSpace S p) (hw : tangentNorm g p w < r) (hw₀ : w ≠ 0)
    (x y : TangentSpace S p) :
    pairing h (fiberExponential G o (A w))
      (fiberDifferential T G o (A w) (A x)) (fiberDifferential T G o (A w) (A y)) =
    pairing g (fiberExponential F p w)
      (fiberDifferential S F p w x) (fiberDifferential S F p w y) := by
  let t := tangentNorm g p w
  have ht : 0 < t := lt_of_le_of_ne (tangentNorm_nonneg g p w)
    (Ne.symm fun hz => hw₀ ((tangentNorm_eq_zero_iff g p w).mp hz))
  let v := t⁻¹ • w
  have hv : pairing g p v v = 1 := by
    have hnv : tangentNorm g p v = 1 := by
      rw [show v = t⁻¹ • w from rfl, tangentNorm_smul, abs_inv,
        abs_of_pos ht, inv_mul_cancel₀ ht.ne']
    rw [← tangentNorm_sq, hnv, one_pow]
  have hvw : t • v = w := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  obtain ⟨a, u, hu, hux⟩ := radial_decomposition t ht.ne' v hv x
  obtain ⟨b, z, hz, hzy⟩ := radial_decomposition t ht.ne' v hv y
  have hmodel := hh t (A v) ht hw (by rw [hA, hv])
    a b (A u) (A z) (by rwa [hA]) (by rwa [hA])
  have hsource := hg t v ht hw hv a b u z hu hz
  unfold polarDifferential at hsource hmodel
  simp only [← A.map_smul, ← A.map_add, hux, hzy, hA] at hmodel
  rw [← A.map_smul t v, hvw] at hmodel
  rw [hvw, hux, hzy] at hsource
  exact hmodel.trans hsource.symm

private theorem center_chart_pairing
    {C : Connection (tangentBundle S)} (hF : IsMaximalFamily S C F)
    {E : TangentSpace S p ≃ₗ[ℝ] Euclidean n} {c : ModelChart n .euclidean M}
    (hc : IsNormalChart g F p E r c) (q : M) (hq : q ∈ c.source) (heq : q = p)
    (x y : TangentSpace S p) :
    pairing g q
      (((tangentStructure S).fiberCoordinates.equiv c hc.2.1 q hq).symm (E x))
      (((tangentStructure S).fiberCoordinates.equiv c hc.2.1 q hq).symm (E y)) =
    pairing g p x y := by
  subst q
  rw [← normal_chart_coordinates C F hF g p E r c hc x,
    ← normal_chart_coordinates C F hF g p E r c hc y,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

private theorem model_coordinates
    {E : TangentSpace S p ≃ₗ[ℝ] Euclidean n} {c : ModelChart n .euclidean M}
    {K : TangentSpace T o ≃ₗ[ℝ] Euclidean n} {d : ModelChart n .euclidean X}
    (hc : IsNormalChart g F p E r c) (hd : IsNormalChart h G o K r d)
    (hnorm : ∀ ξ, tangentNorm h o (K.symm ξ) = tangentNorm g p (E.symm ξ))
    {q : M} (hq : q ∈ c.source) :
    let f := fun q => fiberExponential G o (K.symm (c q).val)
    f q ∈ d.source ∧ (d (f q)).val = (c q).val := by
  let ξ := (c q).val
  have hw := (normal_chart_inverse g F p E r c hc q hq).1
  have hnorm' : tangentNorm h o (K.symm ξ) < r := (hnorm ξ).trans_lt hw
  have h := normal_chart_exp h G o K r d hd (K.symm ξ) hnorm'
  exact ⟨h.2.1, h.2.2.trans (K.apply_symm_apply ξ)⟩

open private crossDifferential_linearChart from MathGenome.Internal.RiemannianGeometry01.Geo0701.OpenIsometryDerivative

private theorem smooth_metric_map
    {C : Connection (tangentBundle S)} {D : Connection (tangentBundle T)}
    (hF : IsMaximalFamily S C F) (hG : IsMaximalFamily T D G)
    (hg : HasPolarMetric g F p r k) (hh : HasPolarMetric h G o r k)
    (A : TangentSpace S p ≃ₗ[ℝ] TangentSpace T o)
    (hA : ∀ x y, pairing h o (A x) (A y) = pairing g p x y)
    {E : TangentSpace S p ≃ₗ[ℝ] Euclidean n} {c : ModelChart n .euclidean M}
    {K : TangentSpace T o ≃ₗ[ℝ] Euclidean n} {d : ModelChart n .euclidean X}
    (hc : IsNormalChart g F p E r c) (hd : IsNormalChart h G o K r d)
    (hmatch : ∀ ξ, K.symm ξ = A (E.symm ξ))
    (q : M) (hq : q ∈ c.source) :
    let f := fun q => fiberExponential G o (K.symm (c q).val)
    ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f q ∧
    ∃ L : TangentSpace S q →ₗ[ℝ] TangentSpace T (f q),
      P202.Geometry.KillingHopf.Transport.CrossDifferential S T f q L ∧
      ∀ a b, pairing h (f q) (L a) (L b) = pairing g q a b := by
  dsimp only
  let f := fun q => fiberExponential G o (K.symm (c q).val)
  have hn (ξ : Euclidean n) : tangentNorm h o (K.symm ξ) = tangentNorm g p (E.symm ξ) := by
    rw [hmatch, identification_norm A hA]
  have hfq : f q ∈ d.source := (model_coordinates hc hd hn hq).1
  let P := (tangentStructure S).fiberCoordinates.equiv c hc.2.1 q hq
  let Q := (tangentStructure T).fiberCoordinates.equiv d hd.2.1 (f q) hfq
  have hnear : ∀ᶠ y in 𝓝 q, y ∈ c.source := c.open_source.mem_nhds hq
  obtain ⟨hs, hL⟩ := crossDifferential_linearChart f q (f q) rfl c d hc.2.1 hd.2.1 hq hfq P Q
    ((tangentStructure S).fiberCoordinates.isCoordinates c hc.2.1 q hq)
    ((tangentStructure T).fiberCoordinates.isCoordinates d hd.2.1 (f q) hfq)
    (LinearMap.id : Euclidean n →ₗ[ℝ] Euclidean n)
    (hnear.mono fun y hy =>
      let hrep := model_coordinates hc hd hn hy
      ⟨hrep.1, hrep.2.symm⟩)
  refine ⟨hs, Q.symm.toLinearMap.comp P.toLinearMap, ?_, ?_⟩
  · simpa only [LinearMap.id_comp, cast_eq] using hL
  intro a b
  change pairing h (f q) (Q.symm (P a)) (Q.symm (P b)) = pairing g q a b
  let w := E.symm (c q).val
  let x := E.symm (P a)
  let y := E.symm (P b)
  have hx : E x = P a := E.apply_symm_apply _
  have hy : E y = P b := E.apply_symm_apply _
  have hK (z : TangentSpace S p) : K (A z) = E z := by
    rw [← E.symm_apply_apply z, ← hmatch, K.apply_symm_apply, E.apply_symm_apply]
  have hw : tangentNorm g p w < r ∧ fiberExponential F p w = q :=
    normal_chart_inverse g F p E r c hc q hq
  have hAw : tangentNorm h o (A w) < r := (identification_norm A hA w).trans_lt hw.1
  have htarget : fiberExponential G o (A w) = f q := by
    change fiberExponential G o (A w) = fiberExponential G o (K.symm (c q).val)
    rw [hmatch]
  have hsourcePair := chart_fiberDifferential hF hc w hw.1 q hq hw.2 x y
  have htargetPair := chart_fiberDifferential hG hd (A w) hAw (f q) hfq htarget (A x) (A y)
  change pairing g q (P.symm (E x)) (P.symm (E y)) = _ at hsourcePair
  change pairing h (f q) (Q.symm (K (A x))) (Q.symm (K (A y))) = _ at htargetPair
  rw [hx, hy, P.symm_apply_apply, P.symm_apply_apply] at hsourcePair
  rw [hK, hK, hx, hy] at htargetPair
  by_cases hw₀ : w = 0
  · have hqp : q = p := hw.2.symm.trans (by rw [hw₀, (zero_section_at C F hF p).2])
    have hfo : f q = o := htarget.symm.trans (by rw [hw₀, map_zero, (zero_section_at D G hG o).2])
    have hs₀ := center_chart_pairing hF hc q hq hqp x y
    have ht₀ := center_chart_pairing hG hd (f q) hfq hfo (A x) (A y)
    change pairing g q (P.symm (E x)) (P.symm (E y)) = _ at hs₀
    change pairing h (f q) (Q.symm (K (A x))) (Q.symm (K (A y))) = _ at ht₀
    rw [hx, hy, P.symm_apply_apply, P.symm_apply_apply] at hs₀
    rw [hK, hK, hx, hy] at ht₀
    exact ht₀.trans ((hA x y).trans hs₀.symm)
  · exact htargetPair.trans ((punctured_pullback hg hh A hA w hw.1 hw₀ x y).trans hsourcePair.symm)


theorem comparison : _root_.Specs.Geo0701.PolarIsometry.comparisonType.{u, v} := by
  intro n M X _ _ _ _ S T g h hn hgcomplete hhcomplete C D hC hD F G hF hG
    p o r k hr ⟨hgcut, hgpolar⟩ hhcut ⟨R, hR, hcurv⟩
  obtain ⟨E, hE⟩ := orthonormal_coordinates_exist g p
  obtain ⟨J, hJ⟩ := orthonormal_coordinates_exist h o
  refine ⟨⟨E.trans J.symm, center_identification E J hE hJ⟩, ?_⟩
  intro A hA
  let K := A.symm.trans E
  have hmatch (ξ : Euclidean n) : K.symm ξ = A (E.symm ξ) := rfl
  have hmatch' (ξ : Euclidean n) : E.symm ξ = A.symm (K.symm ξ) := by
    rw [hmatch, A.symm_apply_apply]
  have hAinv (a b : TangentSpace T o) :
      pairing g p (A.symm a) (A.symm b) = pairing h o a b := by
    rw [← hA, A.apply_symm_apply, A.apply_symm_apply]
  have hK : IsOrthonormalCoordinates h o K := by
    intro i j
    rw [hmatch, hmatch, hA, hE]
  obtain ⟨c, hc, hcball⟩ := (RegularPolarChart.normal_chart_of_le_cut_time S g hn
    hgcomplete C hC F hF p r hr hgcut).2 E hE
  obtain ⟨d, hd, hdball⟩ := (RegularPolarChart.normal_chart_of_le_cut_time T h hn
    hhcomplete D hD G hG o r hr hhcut).2 K hK
  have hhpolar : HasPolarMetric h G o r k := by
    intro t v ht htr hv a b w z hw hz
    have hvnorm : tangentNorm h o v = 1 := by
      change Real.sqrt (pairing h o v v) = 1
      rw [hv, Real.sqrt_one]
    have htv : tangentNorm h o (t • v) < r := by
      rwa [tangentNorm_smul, abs_of_pos ht, hvnorm, mul_one]
    have hdom := (normal_chart_exp h G o K r d hd _ htv).1
    exact C0211.polarMetric T h D hD R hR k hcurv G hG o t v ht.ne' hv hdom a b w z hw hz
  let f := fun q => fiberExponential G o (K.symm (c q).val)
  let j := fun q => fiberExponential F p (E.symm (d q).val)
  have hef (ξ : Euclidean n) : tangentNorm h o (K.symm ξ) = tangentNorm g p (E.symm ξ) := by
    rw [hmatch, identification_norm A hA]
  have hf {q : M} (hq : q ∈ c.source) : f q ∈ d.source ∧ (d (f q)).val = (c q).val :=
    model_coordinates hc hd hef hq
  have hj {q : X} (hq : q ∈ d.source) : j q ∈ c.source ∧ (c (j q)).val = (d q).val :=
    model_coordinates hd hc (fun ξ => (hef ξ).symm) hq
  refine ⟨f, j, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcball, ← hdball]
    refine ⟨c.open_source, d.open_source, fun _ hq => (hf hq).1, fun _ hq => (hj hq).1,
      ?_, ?_, ?_, ?_⟩
    · intro q hq
      change fiberExponential F p (E.symm (d (f q)).val) = q
      rw [(hf hq).2]
      exact (normal_chart_inverse g F p E r c hc q hq).2
    · intro q hq
      change fiberExponential G o (K.symm (c (j q)).val) = q
      rw [(hj hq).2]
      exact (normal_chart_inverse h G o K r d hd q hq).2
    · exact smooth_metric_map hF hG hgpolar hhpolar A hA hc hd hmatch
    · exact smooth_metric_map hG hF hhpolar hgpolar A.symm hAinv hd hc hmatch'
  · change fiberExponential G o (K.symm (c p).val) = o
    rw [hc.2.2.2.1, map_zero, (zero_section_at D G hG o).2]
  · change fiberExponential F p (E.symm (d o).val) = p
    rw [hd.2.2.2.1, map_zero, (zero_section_at C F hF p).2]
  · intro w hw
    have hnorm : tangentNorm h o (A w) < r := (identification_norm A hA w).trans_lt hw
    obtain ⟨hwdom, _, hwcoord⟩ := normal_chart_exp g F p E r c hc w hw
    refine ⟨hwdom, (normal_chart_exp h G o K r d hd (A w) hnorm).1, ?_⟩
    change fiberExponential G o (K.symm (c (fiberExponential F p w)).val) = _
    rw [hwcoord, hmatch, E.symm_apply_apply]
  · intro w hw
    have hnorm : tangentNorm g p (A.symm w) < r := (identification_norm A.symm hAinv w).trans_lt hw
    obtain ⟨hwdom, _, hwcoord⟩ := normal_chart_exp h G o K r d hd w hw
    refine ⟨hwdom, (normal_chart_exp g F p E r c hc (A.symm w) hnorm).1, ?_⟩
    change fiberExponential F p (E.symm (d (fiberExponential G o w)).val) = _
    rw [hwcoord, hmatch', K.symm_apply_apply]

private theorem cut_bound_of_radial_distance
    (hr : 0 < r)
    (hrad : ∀ v : UnitDirection g p, lengthDistance g p (fiberExponential F p (r • v.val)) = r) :
    ∀ v : UnitDirection g p, ENNReal.ofReal r ≤ cutTime g F p v := by
  intro v
  exact le_sSup ⟨r, ⟨hr.le, hrad v⟩, rfl⟩

private theorem cut_bound_of_global_geometry
    {C : Connection (tangentBundle S)}
    (hgeom : GlobalNormalGeometry g C) (hF : IsMaximalFamily S C F) (hr : 0 < r) :
    ∀ v : UnitDirection g p, ENNReal.ofReal r ≤ cutTime g F p v := by
  apply cut_bound_of_radial_distance hr
  intro v
  obtain ⟨E, c, _, _, _, _, _, hrad, _⟩ := hgeom F hF p
  simpa only [tangentNorm_smul, abs_of_pos hr, v.property, mul_one] using (hrad (r • v.val)).2.2

theorem euclidean : _root_.Specs.Geo0701.PolarIsometry.euclideanType.{u} := by
  intro n M _ _ S g hn hc C hC F hF p r hr hs B hB G hG o
  let : ConnectedSpace (P202.SpaceFormData.E n) := hB.1
  exact comparison g B.metric hn hc hB.2.2.1 C B.connection hC B.leviCivita F G hF hG p o r 0 hr hs
    (cut_bound_of_global_geometry (ModelRadius.euclidean n hn B hB) hG hr) hB.2.2.2.1

theorem spherical : _root_.Specs.Geo0701.PolarIsometry.sphericalType.{u} := by
  intro n M _ _ S g hn hc C hC F hF p r k hr hk hrk hs a B₀ B hB G hG o
  let : ConnectedSpace (Sphere n a) := hB.1
  obtain ⟨ha, hcurv, hradius⟩ := positive_curvature_radius k hk
  have hle : r ≤ Real.pi * a := by
    have h : ENNReal.ofReal r ≤ ENNReal.ofReal (Real.pi * a) := by
      rw [hradius]
      simpa only [_root_.Specs.Geo0701.ModelFunctions.bValue, rho, ite_eq_left hk] using hrk
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg Real.pi_pos.le ha.le)).mp h
  obtain ⟨hgeom, _⟩ := ModelRadius.spherical n hn a ha B₀ B hB
  have hcut : ∀ v : UnitDirection B.metric o, ENNReal.ofReal r ≤ cutTime B.metric G o v := by
    apply cut_bound_of_radial_distance hr
    intro v
    have hv : tangentNorm B.metric o (r • v.val) = r := by
      rw [tangentNorm_smul, abs_of_pos hr, v.property, mul_one]
    have hrad := ((hgeom.2 G hG o).2 (r • v.val)).mpr (hv.trans_le hle)
    exact hrad.trans hv
  obtain ⟨R, hR, hK⟩ := hB.2.2.2.1
  refine comparison g B.metric hn hc hB.2.2.1 C B.connection hC B.leviCivita F G hF hG
    p o r k hr hs hcut ⟨R, hR, ?_⟩
  intro x v w hvw
  exact (hK x v w hvw).trans hcurv

theorem hyperbolic : _root_.Specs.Geo0701.PolarIsometry.hyperbolicType.{u} := by
  intro n M _ _ S g hn hc C hC F hF p r k hr hk hs a _ T h hproj hind hcomplete D hD G hG o
  obtain ⟨ha, hcurv⟩ := negative_curvature_radius k hk
  obtain ⟨hgeom, _, R, hR, hK⟩ := ModelRadius.hyperbolic n hn a ha T h D hproj hind hD
  refine comparison g h hn hc hcomplete C D hC hD F G hF hG p o r k hr hs
    (cut_bound_of_global_geometry hgeom hG hr) ⟨R, hR, ?_⟩
  intro x v w hvw
  exact (hK x v w hvw).trans hcurv

end Geo0701.PolarIsometry
