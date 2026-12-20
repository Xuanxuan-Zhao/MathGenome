import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ChordIntegral
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.PseudoGauss
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AuxiliaryLength
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option autoImplicit false

namespace Geo0702.Causal.ChordIntegral

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.MaximalFlowData
  SmoothManifolds.ProductData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.CompleteExponentialData
  P202.ExponentialJacobiData P202.CurveData P202.ConvexNormalData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.ChordIntegral
open Specs.Geo0702.Causal.NormalData
open _root_.Geo0701.PseudoMetricData.Specs (PseudoMetric)
open Set Filter MeasureTheory
open scoped BigOperators Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}
  {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)}

private noncomputable def coordinates (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val) (p : M) (v : TangentSpace S p) : Euclidean n := by
  classical
  exact if hp : p ∈ e.source then (tangentStructure S).fiberCoordinates.equiv e he p hp v else 0

private theorem coordinates_eq (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val) {p : M} (hp : p ∈ e.source) (v : TangentSpace S p) :
    coordinates e he p v = (tangentStructure S).fiberCoordinates.equiv e he p hp v := by
  simp [coordinates, hp]

/-- The logarithm agrees to first order with the coordinate displacement, with
an error controlled by the displacement even as the base point moves. -/
private theorem log_error {U : Set M} (N : ConvexNormalNeighborhood C F U)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val) {p : M}
    (hp : p ∈ U ∩ e.source) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : M × M in 𝓝 (p, p),
      ‖coordinates e he z.1 (N.log z.1 z.2) -
        ((e z.2).val - (e z.1).val)‖ ≤
        ε * ‖(e z.2).val - (e z.1).val‖ := by
  let B := tangentStructure S
  let A := B.productCoordinates.linearEquiv
  let a := productChart B.productCoordinates e e
  let b := B.chart e he
  let f : M × M → Phase S := fun z => ⟨z.1, N.log z.1 z.2⟩
  let x := (e p).val
  have ha : a ∈ endpointAtlas S := ⟨e, he, e, he, rfl⟩
  have hb : b ∈ (phaseManifold S).smoothStructure.val :=
    SmoothManifolds.TangentBundle.chart_mem S B e he
  have hap : (p, p) ∈ a.source := by
    rw [SmoothManifolds.productChart_source]
    exact ⟨hp.2, hp.2⟩
  have hbp : f (p, p) ∈ b.source := by
    simpa only [b, B.chart_source, mem_preimage, projection, f] using hp.2
  obtain ⟨W, hW, hxW, K, hK, hgerm⟩ :=
    (N.logSmooth (p, p) ⟨hp.1, hp.1⟩).2 a ha b hb hap hbp
  let L : Euclidean n × Euclidean n → Euclidean n := fun z => (A.symm (K (A z))).2
  have hL : ContDiffAt ℝ (⊤ : ℕ∞) L (x, x) := by
    have hKA := (hK.contDiffAt (hW.mem_nhds hxW)).comp (x, x) A.contDiff.contDiffAt
    exact contDiff_snd.contDiffAt.comp (x, x) (A.symm.contDiff.contDiffAt.comp (x, x) hKA)
  let chartPair : M × M → Euclidean n × Euclidean n := fun z => ((e z.1).val, (e z.2).val)
  have hchart : ContinuousAt chartPair (p, p) := by
    have h : ContinuousAt (fun q => (e q).val) p :=
      continuous_subtype_val.continuousAt.comp (e.continuousAt hp.2)
    exact (h.comp (continuousAt_fst (p := (p, p)))).prodMk
      (h.comp (continuousAt_snd (p := (p, p))))
  have hg : ∀ᶠ z in 𝓝 (p, p), L (chartPair z) =
      coordinates e he z.1 (N.log z.1 z.2) := by
    filter_upwards [hgerm, continuousAt_fst (e.open_source.mem_nhds hp.2)] with z hz hs
    change K (A (chartPair z)) = (b (f z)).val at hz
    rw [show L (chartPair z) = (A.symm (K (A (chartPair z)))).2 from rfl, hz,
      B.chart_apply e he (f z) hs, A.symm_apply_apply, coordinates_eq e he hs]
  let D := B.fiberCoordinates.equiv e he p hp.2
  let H := selectedCoordinates S p
  have hdiag := Geo0702.Causal.PseudoGauss.log_differential_at_center N
    ⟨p, hp.1⟩ e he hp.2
  let inv : Euclidean n → M := fun y => e.symm ⟨y, mem_univ y⟩
  have hinvx : inv x = p := e.left_inv hp.2
  have htarget : e p ∈ e.target := e.map_source hp.2
  have hinv : ContinuousAt inv x := by
    have hi : ContinuousAt (fun y : Euclidean n => (⟨y, mem_univ y⟩ : ModelSpace n .euclidean)) x :=
      (continuous_id.subtype_mk (fun y : Euclidean n => mem_univ y)).continuousAt
    have hs : ContinuousAt e.symm (⟨x, mem_univ x⟩ : ModelSpace n .euclidean) :=
      e.continuousAt_symm htarget
    exact hs.comp hi
  have hpart : HasFDerivAt (fun y => L (x, y)) (ContinuousLinearMap.id ℝ _) x := by
    have hcomp := (H.symm.trans D).toContinuousLinearEquiv.hasFDerivAt.comp x hdiag.2
    have hder : HasFDerivAt (fun y => D (N.log p (inv y)))
        (ContinuousLinearMap.id ℝ _) x := by
      convert hcomp using 1
      · funext y
        simp [H, inv]
      · apply ContinuousLinearMap.ext
        intro y
        change y = D (H.symm (H (D.symm y)))
        simp
    apply hder.congr_of_eventuallyEq
    have hpinv : Tendsto (fun y => (p, inv y)) (𝓝 x) (𝓝 (p, p)) := by
      rw [← hinvx]
      exact continuousAt_const.prodMk hinv
    have htgt : ∀ᶠ y in 𝓝 x, (⟨y, mem_univ y⟩ : ModelSpace n .euclidean) ∈ e.target :=
      (continuous_id.subtype_mk (fun y : Euclidean n => mem_univ y)).continuousAt (e.open_target.mem_nhds htarget)
    filter_upwards [hpinv.eventually hg, htgt] with y hy hy'
    change L (x, (e (inv y)).val) = _ at hy
    rw [show (e (inv y)).val = y from congrArg Subtype.val (e.right_inv hy'),
      coordinates_eq e he hp.2] at hy
    exact hy
  let E := fderiv ℝ L (x, x)
  have hs := hL.hasStrictFDerivAt (by simp)
  have hE (y : Euclidean n) : E (0, y) = y := by
    let I := ContinuousLinearMap.inr ℝ (Euclidean n) (Euclidean n)
    have hi : HasFDerivAt (fun z : Euclidean n => (x, z)) I x :=
      (hasFDerivAt_const (𝕜 := ℝ) x x).prodMk (hasFDerivAt_id x)
    have hh := (hs.hasFDerivAt.comp x hi).unique hpart
    change E (I y) = y
    exact DFunLike.congr_fun hh y
  have hdiagmap : Tendsto (fun z : M × M => (z.1, z.1)) (𝓝 (p, p)) (𝓝 (p, p)) :=
    continuousAt_fst.prodMk continuousAt_fst
  have hpair := hchart.tendsto.prodMk_nhds ((hchart.tendsto).comp hdiagmap)
  have herror := (hasStrictFDerivAt_iff_isLittleO.mp hs).bound hε
  filter_upwards [hpair.eventually herror, hg, hdiagmap.eventually hg,
    continuousAt_fst (N.isOpen.mem_nhds hp.1),
    continuousAt_fst (e.open_source.mem_nhds hp.2)] with z hz hgz hgzz hzU hzchart
  have heq := (Geo0702.Causal.PseudoGauss.log_differential_at_center N
    ⟨z.1, hzU⟩)
  have hz0 := (heq e he hzchart).1
  simp only [Function.comp_apply] at hz
  rw [show L (chartPair (z.1, z.1)) = 0 by
    rw [hgzz, hz0, coordinates_eq e he hzchart, map_zero]] at hz
  have hdiff : chartPair z - chartPair (z.1, z.1) =
      (0, (e z.2).val - (e z.1).val) := by simp [chartPair]
  simpa only [E, hdiff, hE, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
    hgz, sub_zero] using hz

open SmoothManifolds.BundleOperationsData (TangentIndex)
open private fixedNorm_bounds from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AuxiliaryLength
open private fixedNorm_continuous from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Distance

private noncomputable def gram (g : PseudoMetric S) (e : TangentIndex S)
    (j k : Fin n) (p : M) : ℝ :=
  g.form p (((tangentBundle S).trivialization e).symm p (Pi.single j 1))
    (((tangentBundle S).trivialization e).symm p (Pi.single k 1))

private noncomputable def chartSpeed (g : PseudoMetric S) (e : TangentIndex S)
    (z : M × Euclidean n) : ℝ :=
  Real.sqrt (- ∑ j : Fin n, ∑ k : Fin n, z.2 j * (z.2 k * gram g e j k z.1))

private theorem chartSpeed_continuousAt (g : PseudoMetric S) (e : TangentIndex S)
    {p : M} (hp : p ∈ e.val.source) (w : Euclidean n) :
    ContinuousAt (chartSpeed g e) (p, w) := by
  have hbase : p ∈ (tangentBundle S).baseSet e :=
    (tangentRealization S).baseSet e ▸ hp
  apply Real.continuous_sqrt.continuousAt.comp
  apply ContinuousAt.neg
  apply tendsto_finsetSum
  intro j _
  apply tendsto_finsetSum
  intro k _
  have hg : ContinuousAt (gram g e j k) p := (g.smooth e j k p hbase).1
  have hs : ContinuousAt (fun z : M × Euclidean n => gram g e j k z.1) (p, w) :=
    ContinuousAt.comp' (f := Prod.fst) (g := gram g e j k) (x := (p, w)) hg continuousAt_fst
  exact ((continuous_apply j).continuousAt.comp continuousAt_snd).mul
    (((continuous_apply k).continuousAt.comp continuousAt_snd).mul hs)

private theorem chartSpeed_coordinates (g : PseudoMetric S) (e : TangentIndex S)
    {p : M} (hp : p ∈ e.val.source) (w : TangentSpace S p) :
    chartSpeed g e (p, coordinates e.val e.property p w) = Real.sqrt (-g.form p w w) := by
  have hbase : p ∈ (tangentBundle S).baseSet e :=
    (tangentRealization S).baseSet e ▸ hp
  let B := tangentBundle S
  have hcoord : B.fiberCoordinates e p hbase w = coordinates e.val e.property p w := by
    rw [SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply,
      (tangentRealization S).coordinates e p hp, coordinates_eq _ _ hp]
  have hbil := P202.Geometry.SmoothMetrics.bilinear_coordinates
    (B.fiberCoordinates e p hbase) (g.form p) w w
  apply congrArg (fun x : ℝ => Real.sqrt (-x))
  simpa only [SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_symm_apply,
    hcoord, gram, B] using hbil.symm

private theorem chartSpeed_smul (g : PseudoMetric S) (e : TangentIndex S)
    {p : M} (hp : p ∈ e.val.source) (w : Euclidean n) {r : ℝ} (hr : 0 ≤ r) :
    chartSpeed g e (p, r • w) = r * chartSpeed g e (p, w) := by
  let D := (tangentStructure S).fiberCoordinates.equiv e.val e.property p hp
  have hw : coordinates e.val e.property p (D.symm w) = w := by
    rw [coordinates_eq _ _ hp, D.apply_symm_apply]
  have hrw : coordinates e.val e.property p (r • D.symm w) = r • w := by
    rw [coordinates_eq _ _ hp, map_smul, D.apply_symm_apply]
  have h₁ := chartSpeed_coordinates g e hp (r • D.symm w)
  have h₂ := chartSpeed_coordinates g e hp (D.symm w)
  rw [hrw] at h₁
  rw [hw] at h₂
  rw [h₁, h₂]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show -(r * (r * g.form p (D.symm w) (D.symm w))) =
    r ^ 2 * (-g.form p (D.symm w) (D.symm w)) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

private theorem chartSpeed_local_bound (g : PseudoMetric S) (e : TangentIndex S)
    {p : M} (hp : p ∈ e.val.source) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ q in 𝓝 p, ∀ w : Euclidean n,
      chartSpeed g e (q, w) ≤ A * ‖w‖ := by
  have hlim := chartSpeed_continuousAt g e hp 0
  have hsmall := hlim.tendsto.eventually_lt_const (show chartSpeed g e (p, 0) < 1 by
    norm_num [chartSpeed])
  rw [nhds_prod_eq, eventually_prod_iff] at hsmall
  obtain ⟨P, hP, W, hW, hsmall⟩ := hsmall
  obtain ⟨δ, hδ, hδW⟩ := Metric.eventually_nhds_iff_ball.mp hW
  refine ⟨2 / δ, by positivity, ?_⟩
  filter_upwards [hP, e.val.open_source.mem_nhds hp] with q hq hqs
  intro w
  by_cases hw : w = 0
  · simp [hw, chartSpeed]
  let r := δ / (2 * ‖w‖)
  have hn := norm_pos_iff.mpr hw
  have hr : 0 < r := by dsimp [r]; positivity
  have hrw : r * ‖w‖ = δ / 2 := by dsimp [r]; field_simp
  have hmem : W (r • w) := by
    apply hδW
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, hrw]
    linarith
  have hlt := hsmall hq hmem
  change chartSpeed g e (q, r • w) < 1 at hlt
  rw [chartSpeed_smul g e hqs w hr.le] at hlt
  apply le_of_lt
  calc
    chartSpeed g e (q, w) < 1 / r := (lt_div_iff₀ hr).2 (by simpa [mul_comm] using hlt)
    _ = 2 / δ * ‖w‖ := by dsimp [r]; field_simp

private theorem coordinate_displacement_bound [PreconnectedSpace M] (h : RiemannianMetric S)
    (e : TangentIndex S) {p : M} (hp : p ∈ e.val.source) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ z : M × M in 𝓝 (p, p),
      ‖(e.val z.2).val - (e.val z.1).val‖ ≤ A * lengthDistance h z.1 z.2 := by
  let N := Specs.Geo0702.Core.Distance.fixedNorm h e.val e.property p hp
  obtain ⟨_, B, hB⟩ := fixedNorm_bounds h e p hp
  obtain ⟨R, hR, _, hr⟩ := Geo0702.Distance.localComparison h p e.val e.property hp
    (1/2) (by norm_num) (by norm_num)
  have hn : ContinuousAt (fun q => N ((e.val q).val - (e.val p).val)) p :=
    (fixedNorm_continuous h e p hp).continuousAt.comp
      ((continuous_subtype_val.continuousAt.comp (e.val.continuousAt hp)).sub continuousAt_const)
  have hb : ∀ᶠ q in 𝓝 p, N ((e.val q).val - (e.val p).val) < R / 4 :=
    hn.tendsto.eventually_lt_const (by simpa [N, Specs.Geo0702.Core.Distance.fixedNorm, tangentNorm, pairing]
      using (show 0 < R / 4 by positivity))
  refine ⟨2 * (B : ℝ), by positivity, ?_⟩
  have hs : ∀ᶠ q in 𝓝 p, q ∈ e.val.source := e.val.open_source.mem_nhds hp
  have he := hs.and hb
  filter_upwards [continuousAt_fst he, continuousAt_snd he] with z hz₁ hz₂
  obtain ⟨hs₁, hb₁⟩ := hz₁
  obtain ⟨hs₂, hb₂⟩ := hz₂
  have hdist := (hr _ hs₁ _ hs₂ hb₁ hb₂).1
  rw [← Geo0702.Distance.lengthDistance_eq h]
  calc
    ‖(e.val z.2).val - (e.val z.1).val‖ ≤ (B : ℝ) * N ((e.val z.2).val - (e.val z.1).val) :=
      (hB _).2
    _ ≤ (2 * (B : ℝ)) * Geo0702.Distance.smoothDistance h z.1 z.2 := by
      rw [mul_comm (2 : ℝ), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ B.coe_nonneg
      change (1 - 1 / 2) * N ((e.val z.2).val - (e.val z.1).val) ≤ _ at hdist
      linarith

private theorem chord_local_bound [PreconnectedSpace M] {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (e : TangentIndex S)
    (g : PseudoMetric S) (h : RiemannianMetric S) {p : M}
    (hp : p ∈ U ∩ e.val.source) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ z : M × M in 𝓝 (p, p),
      Real.sqrt (-N.logEnergy g z.1 z.2) ≤ A * lengthDistance h z.1 z.2 := by
  obtain ⟨A, hA, hAb⟩ := chartSpeed_local_bound g e hp.2
  obtain ⟨B, hB, hBb⟩ := coordinate_displacement_bound h e hp.2
  refine ⟨A * (2 * B), by positivity, ?_⟩
  filter_upwards [continuousAt_fst hAb, hBb, log_error N e.val e.property hp zero_lt_one,
    continuousAt_fst (e.val.open_source.mem_nhds hp.2)] with z ha hb he hs
  let v := coordinates e.val e.property z.1 (N.log z.1 z.2)
  let w := (e.val z.2).val - (e.val z.1).val
  have hv : ‖v‖ ≤ 2 * ‖w‖ := by
    calc
      ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 2 * ‖w‖ := by change ‖v - w‖ ≤ 1 * ‖w‖ at he; linarith
  rw [Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.logEnergy,
    ← chartSpeed_coordinates g e hs]
  calc
    chartSpeed g e (z.1, v) ≤ A * ‖v‖ := ha v
    _ ≤ A * (2 * ‖w‖) := mul_le_mul_of_nonneg_left hv hA
    _ ≤ A * (2 * B) * lengthDistance h z.1 z.2 := by
      rw [mul_assoc A, mul_assoc 2 B]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num)) hA

/-- A two-sided shrinking secant converges at every differentiability time,
including when the time is itself one of the endpoints. -/
private theorem secant_tendsto {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    {t : ℝ} {x : ℝ → Euclidean n} {v : Euclidean n} (hd : HasDerivAt x v t)
    (ha : Tendsto a l (𝓝 t)) (hb : Tendsto b l (𝓝 t))
    (ho : ∀ᶠ k in l, a k ≤ t ∧ t ≤ b k ∧ a k < b k) :
    Tendsto (fun k => (b k - a k)⁻¹ • (x (b k) - x (a k))) l (𝓝 v) := by
  let R := fun s => x s - x t - (s - t) • v
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := hd.isLittleO.bound (show 0 < ε / 2 by positivity)
  filter_upwards [ha.eventually he, hb.eventually he, ho] with k hea heb hk
  let δ := b k - a k
  have hδ : 0 < δ := sub_pos.mpr hk.2.2
  have hre : R (b k) - R (a k) = (x (b k) - x (a k)) - δ • v := by
    dsimp [R, δ]
    simp only [sub_smul]
    abel
  have herr : ‖R (b k) - R (a k)‖ ≤ (ε / 2) * δ := by
    apply (norm_sub_le _ _).trans
    change ‖R (a k)‖ ≤ (ε / 2) * ‖a k - t‖ at hea
    change ‖R (b k)‖ ≤ (ε / 2) * ‖b k - t‖ at heb
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hk.1)] at hea
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hk.2.1)] at heb
    dsimp [δ]
    linarith
  rw [dist_eq_norm, show δ⁻¹ • (x (b k) - x (a k)) - v =
      δ⁻¹ • (R (b k) - R (a k)) by
    rw [hre, smul_sub δ⁻¹ (x (b k) - x (a k)), smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
  apply (mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr hδ.le)).trans_lt
  calc
    δ⁻¹ * (ε / 2 * δ) = ε / 2 := by field_simp
    _ < ε := by linarith

private theorem local_chord_tendsto {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    (P : ChordPatch C F) (g : PseudoMetric S) {c : ℝ → M} {t : ℝ}
    (hp : c t ∈ P.normalSet ∩ P.chart.source)
    (hd : HasDerivAt (fun s => (P.chart (c s)).val)
      (coordinates P.chart P.chart_mem (c t) (velocity S c t)) t)
    (ha : Tendsto a l (𝓝 t)) (hb : Tendsto b l (𝓝 t))
    (hca : Tendsto (fun k => c (a k)) l (𝓝 (c t)))
    (hcb : Tendsto (fun k => c (b k)) l (𝓝 (c t)))
    (ho : ∀ᶠ k in l, a k ≤ t ∧ t ≤ b k ∧ a k < b k) :
    Tendsto (fun k => Real.sqrt (-P.normal.logEnergy g (c (a k)) (c (b k))) / (b k - a k))
      l (𝓝 (lorentzianSpeed g c t)) := by
  let e : TangentIndex S := ⟨P.chart, P.chart_mem⟩
  let v := coordinates P.chart P.chart_mem (c t) (velocity S c t)
  let δ := fun k => b k - a k
  let X := fun k => (P.chart (c (b k))).val - (P.chart (c (a k))).val
  let L := fun k => coordinates P.chart P.chart_mem (c (a k)) (P.normal.log (c (a k)) (c (b k)))
  have hx : Tendsto (fun k => (δ k)⁻¹ • X k) l (𝓝 v) := secant_tendsto hd ha hb ho
  have hB : ∀ᶠ k in l, ‖(δ k)⁻¹ • X k‖ < ‖v‖ + 1 :=
    hx.norm.eventually_lt_const (by linarith)
  have hzero : Tendsto (fun k => (δ k)⁻¹ • (L k - X k)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r := ε / (‖v‖ + 1)
    have hR : 0 < ‖v‖ + 1 := by positivity
    have hr : 0 < r := div_pos hε hR
    filter_upwards [(hca.prodMk_nhds hcb).eventually (log_error P.normal P.chart P.chart_mem hp hr), hB, ho]
      with k hk hkB horder
    have hδ : 0 < δ k := sub_pos.mpr horder.2.2
    change ‖L k - X k‖ ≤ r * ‖X k‖ at hk
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
    calc
      (δ k)⁻¹ * ‖L k - X k‖ ≤ (δ k)⁻¹ * (r * ‖X k‖) :=
        mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hδ.le)
      _ = r * ‖(δ k)⁻¹ • X k‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), mul_left_comm]
      _ < r * (‖v‖ + 1) := mul_lt_mul_of_pos_left hkB hr
      _ = ε := div_mul_cancel₀ _ hR.ne'
  have hL : Tendsto (fun k => (δ k)⁻¹ • L k) l (𝓝 v) := by
    convert hzero.add hx using 1
    · funext k
      simp only [← smul_add, sub_add_cancel]
    · rw [zero_add]
  have hcont := (chartSpeed_continuousAt g e hp.2 v).tendsto.comp (hca.prodMk_nhds hL)
  have hv := chartSpeed_coordinates g e hp.2 (velocity S c t)
  change chartSpeed g e (c t, v) = lorentzianSpeed g c t at hv
  rw [hv] at hcont
  apply hcont.congr'
  filter_upwards [hca.eventually (P.chart.open_source.mem_nhds hp.2), ho] with k hk ht
  have hδ : 0 < δ k := sub_pos.mpr ht.2.2
  change chartSpeed g e (c (a k), (δ k)⁻¹ • L k) = _
  rw [chartSpeed_smul g e hk _ (inv_nonneg.mpr hδ.le)]
  change (δ k)⁻¹ * chartSpeed g e (c (a k), L k) = _
  rw [chartSpeed_coordinates g e hk, div_eq_inv_mul]
  rfl

private theorem grid_mono (k : ℕ) : StrictMono (grid k) := by
  intro a b hab
  exact div_lt_div_of_pos_right (by exact_mod_cast hab) (by positivity)

private theorem grid_zero (k : ℕ) : grid k 0 = 0 := by simp [grid]

private theorem grid_top (k : ℕ) : grid k (2 ^ k) = 1 := by
  simp [grid]

private theorem grid_width (k j : ℕ) :
    grid k (j + 1) - grid k j = (1 / 2 : ℝ) ^ k := by
  rw [grid, grid, Nat.cast_add, Nat.cast_one, ← sub_div]
  rw [add_sub_cancel_left, div_pow, one_pow]

private theorem cell_subset (k : ℕ) (j : Fin (2 ^ k)) :
    Icc (grid k j.val) (grid k (j.val + 1)) ⊆ Icc 0 1 := by
  apply Icc_subset_Icc
  · rw [← grid_zero k]; exact (grid_mono k).monotone (Nat.zero_le _)
  · rw [← grid_top k]; exact (grid_mono k).monotone (Nat.succ_le_of_lt j.isLt)

private theorem cell_exists (k : ℕ) {t : ℝ} (ht : t ∈ Ico 0 1) :
    ∃ j : Fin (2 ^ k), t ∈ Ico (grid k j.val) (grid k (j.val + 1)) := by
  let x := t * (2 : ℝ) ^ k
  have hx : 0 ≤ x := mul_nonneg ht.1 (by positivity)
  have hlt : x < (2 : ℝ) ^ k := by
    simpa [x] using mul_lt_mul_of_pos_right ht.2 (show 0 < (2 : ℝ) ^ k by positivity)
  have hfloor : ⌊x⌋₊ < 2 ^ k := by
    have hh := (Nat.floor_le hx).trans_lt hlt
    exact_mod_cast hh
  refine ⟨⟨⌊x⌋₊, hfloor⟩, ?_, ?_⟩
  · exact (div_le_iff₀ (by positivity)).2 (Nat.floor_le hx)
  · apply (lt_div_iff₀ (by positivity)).2
    simpa only [x, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x

private theorem cell_unique {k : ℕ} {i j : Fin (2 ^ k)} {t : ℝ}
    (hi : t ∈ Ico (grid k i.val) (grid k (i.val + 1)))
    (hj : t ∈ Ico (grid k j.val) (grid k (j.val + 1))) : i = j := by
  apply Fin.ext
  by_contra! h
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact (hi.2.trans_le (((grid_mono k).monotone (Nat.succ_le_of_lt hlt)).trans hj.1)).false
  · exact (hj.2.trans_le (((grid_mono k).monotone (Nat.succ_le_of_lt hlt)).trans hi.1)).false

private theorem mesh_tendsto : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem cell_endpoints_tendsto {t : ℝ} (j : (k : ℕ) → Fin (2 ^ k))
    (hj : ∀ k, t ∈ Ico (grid k (j k).val) (grid k ((j k).val + 1))) :
    Tendsto (fun k => grid k (j k).val) atTop (𝓝 t) ∧
      Tendsto (fun k => grid k ((j k).val + 1)) atTop (𝓝 t) := by
  constructor <;> rw [Metric.tendsto_nhds]
  · intro ε hε
    filter_upwards [mesh_tendsto.eventually_lt_const hε] with k hk
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hj k).1)]
    have hwidth := grid_width k (j k).val
    have ht := (hj k).2
    linarith
  · intro ε hε
    filter_upwards [mesh_tendsto.eventually_lt_const hε] with k hk
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hj k).2.le)]
    have hwidth := grid_width k (j k).val
    have ht := (hj k).1
    linarith

private theorem chord_bound_on_short_intervals [PreconnectedSpace M]
    (P : ChordPatch C F) (g : PseudoMetric S) (h : RiemannianMetric S) {c : ℝ → M}
    (hc : ContinuousOn c (Icc 0 1)) :
    ∃ A δ : ℝ, 0 ≤ A ∧ 0 < δ ∧
      ∀ a b : ℝ, a ∈ Icc 0 1 → b ∈ Icc 0 1 →
        c a ∈ P.smallSet → b - a < δ → a < b →
          Real.sqrt (-P.normal.logEnergy g (c a) (c b)) ≤ A * lengthDistance h (c a) (c b) := by
  classical
  let J : Set ℝ := Icc 0 1
  let K := J ∩ c ⁻¹' closure P.smallSet
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure) inter_subset_left
  have hlocal (t : K) : ∃ A : ℝ, 0 ≤ A ∧ ∃ r > 0,
      ∀ a ∈ Metric.ball t.val r, ∀ b ∈ Metric.ball t.val r, a ∈ J → b ∈ J →
        Real.sqrt (-P.normal.logEnergy g (c a) (c b)) ≤ A * lengthDistance h (c a) (c b) := by
    obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 (c t.val)
    obtain ⟨A, hA, hA'⟩ := chord_local_bound P.normal ⟨e, he⟩ g h
      ⟨P.closure_subset_normal t.property.2, hpe⟩
    have htc := (hc t.val t.property.1).tendsto
    have hpair : Tendsto (fun z : ℝ × ℝ => (c z.1, c z.2))
        (𝓝[J ×ˢ J] (t.val, t.val)) (𝓝 (c t.val, c t.val)) := by
      rw [nhdsWithin_prod_eq]
      exact (htc.comp tendsto_fst).prodMk_nhds (htc.comp tendsto_snd)
    obtain ⟨r, hr, hprop⟩ := Metric.eventually_nhds_iff_ball.mp
      (eventually_nhdsWithin_iff.mp (hpair.eventually hA'))
    exact ⟨A, hA, r, hr, fun a ha b hb haJ hbJ =>
      hprop (a, b) (by simpa [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro ha hb)
        ⟨haJ, hbJ⟩⟩
  choose A hA r hr hl using hlocal
  let V := fun t : K => Metric.ball t.val (r t)
  have hopen (t : K) : IsOpen (V t) := Metric.isOpen_ball
  have hcover : K ⊆ ⋃ t, V t := fun t ht =>
    mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hr ⟨t, ht⟩)⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover V hopen hcover
  have hT' : K ⊆ ⋃ t : T, V t.val := by
    intro t ht
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hT ht)
    obtain ⟨hzT, hzV⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨z, hzT⟩, hzV⟩
  obtain ⟨δ, hδ, hδT⟩ :=
    lebesgue_number_lemma_of_metric hK (fun t : T => hopen t.val) hT'
  refine ⟨∑ t ∈ T, A t, δ, Finset.sum_nonneg (fun i _ => hA i), hδ, ?_⟩
  intro a b ha hb has hab hab'
  obtain ⟨t, ht⟩ := hδT a ⟨ha, subset_closure has⟩
  have hb' : b ∈ Metric.ball a δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hab')]
    exact hab
  exact (hl t.val a (ht (Metric.mem_ball_self hδ)) b (ht hb') ha hb).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hA i) t.property)
      (by
        obtain ⟨d, _, hd⟩ := Geo0702.Distance.smoothDistance_metric h
        rw [← Geo0702.Distance.lengthDistance_eq h, ← hd]
        exact @dist_nonneg _ d.toPseudoMetricSpace _ _))

section Steps
variable {m : ℕ} (g : LorentzMetric S) (c : ℝ → M)
    (patches : Fin m → ChordPatch C F) (choosePatch : (k : ℕ) → Fin (2 ^ k) → Fin m)

private theorem step_value {k : ℕ} {j : Fin (2 ^ k)} {t : ℝ}
    (ht : t ∈ Ico (grid k j.val) (grid k (j.val + 1))) :
    step g c patches choosePatch k t =
      chord g c patches choosePatch k j / (grid k (j.val + 1) - grid k j.val) := by
  unfold step
  rw [Finset.sum_eq_single j, indicator_of_mem ht]
  · intro i _ hne
    exact indicator_of_notMem (fun hi => hne (cell_unique hi ht)) _
  · simp

private theorem step_zero {k : ℕ} {t : ℝ} (ht : t ∉ Ico 0 1) :
    step g c patches choosePatch k t = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply indicator_of_notMem
  intro hj
  apply ht
  have hj' := cell_subset k j (Ico_subset_Icc_self hj)
  have h1 : grid k (j.val + 1) ≤ 1 := (cell_subset k j
    (right_mem_Icc.mpr ((grid_mono k) (Nat.lt_succ_self j.val)).le)).2
  exact ⟨hj'.1, hj.2.trans_le h1⟩

private theorem step_measurable (k : ℕ) : Measurable (step g c patches choosePatch k) := by
  apply Finset.measurable_fun_sum
  intro j _
  exact measurable_const.indicator measurableSet_Ico

private theorem integral_step (k : ℕ) :
    (∫ t in Ico (0 : ℝ) 1, step g c patches choosePatch k t) =
      ∑ j : Fin (2 ^ k), chord g c patches choosePatch k j := by
  classical
  unfold step
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr]
    · rw [setIntegral_const, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal,
        smul_eq_mul]
      · rw [← mul_div_assoc, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (ne_of_gt
          ((grid_mono k) (Nat.lt_succ_self j.val))))]
      · exact sub_nonneg.mpr ((grid_mono k) (Nat.lt_succ_self j.val)).le
    · intro t ht
      exact ⟨(cell_subset k j (Ico_subset_Icc_self ht)).1,
        ht.2.trans_le (cell_subset k j
          (right_mem_Icc.mpr ((grid_mono k) (Nat.lt_succ_self j.val)).le)).2⟩
  · intro j _
    exact (integrable_const _).indicator measurableSet_Ico

private theorem chord_sums_tendsto
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ t : ℝ, ‖step g c patches choosePatch k t‖ ≤ B)
    (hlim : ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) 1),
      Tendsto (fun k => step g c patches choosePatch k t) atTop
        (𝓝 (lorentzianSpeed g.toPseudoMetric c t))) :
    Tendsto (fun k => ∑ j : Fin (2 ^ k), chord g c patches choosePatch k j)
      atTop (𝓝 (lorentzianLength g.toPseudoMetric c 0 1)) := by
  obtain ⟨B, _, hB⟩ := hbound
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ico (0 : ℝ) 1)) (fun _ => B)
    (Eventually.of_forall fun k => (step_measurable g c patches choosePatch k).aestronglyMeasurable)
    (hB.mono fun _ h => Eventually.of_forall h)
    (integrable_const _) hlim
  simp_rw [integral_step g c patches choosePatch] at h
  rw [lorentzianLength, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rwa [← restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ico]

end Steps

theorem dyadic_chord_convergence : DyadicChordConvergence.{u} := by
  classical
  intro n M _ _ S g o h C F c hcausal hlip m patches _ choosePatch hchoose
  obtain ⟨K, hK, hLip⟩ := hlip
  let speed := lorentzianSpeed g.toPseudoMetric c
  have hB : ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ k in atTop, ∀ t : ℝ, ‖step g c patches choosePatch k t‖ ≤ B := by
    choose A δ hA hδ hbound using fun i =>
      chord_bound_on_short_intervals (patches i) g.toPseudoMetric h hcausal.2.1.1
    have hmesh : ∀ᶠ k in atTop, ∀ i, (1 / 2 : ℝ) ^ k < δ i :=
      eventually_all.mpr (fun i => mesh_tendsto.eventually_lt_const (hδ i))
    let B := (∑ i, A i) * K
    have hB : 0 ≤ B := mul_nonneg (Finset.sum_nonneg fun i _ => hA i) hK
    refine ⟨B, hB, ?_⟩
    filter_upwards [hchoose, hmesh] with k hk hkm
    intro t
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · obtain ⟨j, hj⟩ := cell_exists k ht
      let a := grid k j.val
      let b := grid k (j.val + 1)
      let i := choosePatch k j
      have hab : a < b := grid_mono k (Nat.lt_succ_self j.val)
      have ha : a ∈ Icc (0 : ℝ) 1 := cell_subset k j (left_mem_Icc.mpr hab.le)
      have hb : b ∈ Icc (0 : ℝ) 1 := cell_subset k j (right_mem_Icc.mpr hab.le)
      have hwidth : b - a < δ i := (grid_width k j.val).trans_lt (hkm i)
      have hbound' := hbound i a b ha hb ((hk j).1 (left_mem_Icc.mpr hab.le)) hwidth hab
      have hl := hLip a ha b hb
      rw [abs_of_neg (sub_neg.mpr hab), neg_sub] at hl
      have hchord : 0 ≤ chord g c patches choosePatch k j := Real.sqrt_nonneg _
      rw [step_value g c patches choosePatch hj, Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg hchord (sub_nonneg.mpr hab.le))]
      apply (div_le_iff₀ (sub_pos.mpr hab)).2
      calc
        chord g c patches choosePatch k j ≤ A i * lengthDistance h (c a) (c b) := hbound'
        _ ≤ A i * (K * (b - a)) := mul_le_mul_of_nonneg_left hl (hA i)
        _ ≤ B * (b - a) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ i)) hK)
            (sub_nonneg.mpr hab.le)
    · rw [step_zero g c patches choosePatch ht, norm_zero]
      exact hB
  have hlim : ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) 1),
      Tendsto (fun k => step g c patches choosePatch k t) atTop (𝓝 (speed t)) := by
    rw [← restrict_Ioo_eq_restrict_Ico]
    filter_upwards [Geo0702.Causal.velocity_ae hcausal.2.1,
      ae_restrict_mem measurableSet_Ioo] with t hder ht
    have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    choose j hj using fun k => cell_exists k ht'
    let a := fun k => grid k (j k).val
    let b := fun k => grid k ((j k).val + 1)
    obtain ⟨ha, hb⟩ := cell_endpoints_tendsto j hj
    have hca := (hder.1.1.tendsto).comp ha
    have hcb := (hder.1.1.tendsto).comp hb
    have ho : ∀ᶠ k in atTop, a k ≤ t ∧ t ≤ b k ∧ a k < b k :=
      Eventually.of_forall fun k => ⟨(hj k).1, (hj k).2.le, grid_mono k (Nat.lt_succ_self _)⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hi (i : Fin m) : ∀ᶠ k in atTop, choosePatch k (j k) = i →
        dist (step g c patches choosePatch k t) (speed t) < ε := by
      by_cases hti : c t ∈ (patches i).smallSet
      · have hp : c t ∈ (patches i).normalSet ∩ (patches i).chart.source :=
          ⟨(patches i).closure_subset_normal (subset_closure hti),
            (patches i).smallSet_subset_chart hti⟩
        have hd := hder.2 _ (patches i).chart_mem hp.2
        have hd' : HasDerivAt (fun s => ((patches i).chart (c s)).val)
            (coordinates (patches i).chart (patches i).chart_mem (c t) (velocity S c t)) t := by
          simpa [coordinates, Specs.Geo0702.Causal.LipschitzCalculus.chartVelocity, hp.2] using hd
        have hl := local_chord_tendsto (patches i) g.toPseudoMetric hp hd' ha hb hca hcb ho
        filter_upwards [Metric.tendsto_nhds.mp hl ε hε] with k hk
        intro he
        rw [step_value g c patches choosePatch (hj k), chord, he]
        exact hk
      · filter_upwards [hchoose] with k hk he
        exact (hti (he ▸ (hk (j k)).1 ⟨(hj k).1, (hj k).2.le⟩)).elim
    filter_upwards [eventually_all.mpr hi] with k hk
    exact hk (choosePatch k (j k)) rfl
  exact ⟨hB, hlim, chord_sums_tendsto g c patches choosePatch hB hlim⟩


end Geo0702.Causal.ChordIntegral
