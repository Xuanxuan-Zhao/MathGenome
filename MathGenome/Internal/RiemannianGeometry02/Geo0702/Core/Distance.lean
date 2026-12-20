import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Distance
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Base
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0101
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LocalCurveTrapping
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

namespace Geo0702.Distance

open Set Filter MeasureTheory
open scoped Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData SmoothManifolds.BundleOperationsData
open P202.MetricData P202.CurveData P202.DistanceData P202.CompleteExponentialData
open P202.Geometry
export Specs.Geo0702.Core.Distance (smoothPathLengths smoothDistance fixedNorm)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

theorem smoothPathLengths_subset (g : RiemannianMetric S) (p q : M) :
    smoothPathLengths g p q ⊆ pathLengths g p q := by
  rintro L ⟨a, b, c, hL⟩
  refine ⟨a, b, c.val.toPiecewiseC1Curve, ?_, ?_, ?_⟩
  · exact (c.val.toPiecewiseC1Curve_apply ⟨a, ⟨le_rfl, c.val.ordered⟩⟩).trans c.property.1
  · exact (c.val.toPiecewiseC1Curve_apply ⟨b, ⟨c.val.ordered, le_rfl⟩⟩).trans c.property.2
  · exact hL

theorem smoothPathLengths_bddBelow (g : RiemannianMetric S) (p q : M) :
    BddBelow (smoothPathLengths g p q) :=
  (P202.Geometry.LengthDistance.pathLengths_bddBelow g p q).mono (smoothPathLengths_subset g p q)

private theorem fixedNorm_eq_chartNorm (g : RiemannianMetric S) (i : TangentIndex S)
    (p : M) (hp : p ∈ i.val.source) (w : Euclidean n) :
    fixedNorm g i.val i.property p hp w = P202.Geometry.LocalCurveTrapping.chartNorm g i p w := by
  have h := P202.Geometry.LocalCurveTrapping.chartNorm_coordinates g i p hp
    (((tangentStructure S).fiberCoordinates.equiv i.val i.property p hp).symm w)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The coordinate quadratic form at the base point supplies a normed copy of
the coordinate space. Calculus can be transported to this copy by a linear equivalence. -/
private def FrozenCoordinates (n : ℕ) := Euclidean n

private instance : AddCommGroup (FrozenCoordinates n) := inferInstanceAs (AddCommGroup (Euclidean n))
private instance : Module ℝ (FrozenCoordinates n) := inferInstanceAs (Module ℝ (Euclidean n))

@[instance_reducible] private noncomputable def frozenCore (g : RiemannianMetric S) (i : TangentIndex S)
    (p : M) (hp : p ∈ i.val.source) : InnerProductSpace.Core ℝ (FrozenCoordinates n) := by
  let E : FrozenCoordinates n ≃ₗ[ℝ] TangentSpace S p :=
    ((tangentStructure S).fiberCoordinates.equiv i.val i.property p hp).symm
  refine {
    inner := fun x y =>  pairing g p (E x) (E y)
    conj_inner_symm := fun x y => g.symmetric p _ _
    re_inner_nonneg := ?_
    add_left := fun x y z => by rw [map_add, LinearMap.map_add₂]
    smul_left := fun x y r => by rw [map_smul, LinearMap.map_smul₂]; rfl
    definite := ?_ }
  · intro x
    change 0 ≤  pairing g p (E x) (E x)
    by_cases h : E x = 0
    · simp [h]
    · exact (g.positive p _ h).le
  · intro x hx
    have hEx : E x = 0 := by
      by_contra h
      exact (g.positive p _ h).ne' hx
    exact E.map_eq_zero_iff.mp hEx

private noncomputable def frozenLinearEquiv :
    Euclidean n ≃ₗ[ℝ] FrozenCoordinates n :=
  LinearEquiv.refl ℝ (Euclidean n)

private instance : FiniteDimensional ℝ (FrozenCoordinates n) :=
  (frozenLinearEquiv (n := n)).finiteDimensional

/-- Simultaneous upper and lower comparisons follow from joint continuity on
the compact ordinary coordinate unit sphere and homogeneity. -/
private theorem eventually_chartNorm_bounds (g : RiemannianMetric S) (i : TangentIndex S)
    (p : M) (hp : p ∈ i.val.source) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, q ∈ i.val.source ∧ ∀ w : Euclidean n,
      (1 - ε) * P202.Geometry.LocalCurveTrapping.chartNorm g i p w ≤ P202.Geometry.LocalCurveTrapping.chartNorm g i q w ∧
      P202.Geometry.LocalCurveTrapping.chartNorm g i q w ≤ (1 + ε) * P202.Geometry.LocalCurveTrapping.chartNorm g i p w := by
  let N := P202.Geometry.LocalCurveTrapping.chartNorm g i
  let K : Set (Euclidean n) := Metric.sphere 0 1
  have hK : IsCompact K := isCompact_sphere _ _
  have hunit : ∀ᶠ q in 𝓝 p, ∀ w ∈ K,
      (1 - ε) * N p w < N q w ∧ N q w < (1 + ε) * N p w := by
    apply hK.eventually_forall_of_forall_eventually
    intro w hw
    have hn : ‖w‖ = 1 := by simpa [K, Metric.mem_sphere, dist_zero_right] using hw
    have hw0 : w ≠ 0 := by intro h; simp [h] at hn
    have hpos := P202.Geometry.LocalCurveTrapping.chartNorm_pos g i p hp hw0
    have hc : ContinuousAt (fun z : M × Euclidean n => N z.1 z.2) (p, w) :=
      P202.Geometry.LocalCurveTrapping.chartNorm_continuousAt g i p hp w
    have hcenter : ContinuousAt (fun z : M × Euclidean n => N p z.2) (p, w) :=
      hc.comp' (x := (p, w)) (f := fun z : M × Euclidean n => (p, z.2))
        (continuousAt_const.prodMk continuousAt_snd)
    have hpos' : 0 < ε * N p w := mul_pos hε hpos
    exact (((continuousAt_const.mul hcenter).eventually_lt hc) (by change (1 - ε) * N p w < N p w; linarith)).and
      ((hc.eventually_lt (continuousAt_const.mul hcenter))
        (by change N p w < (1 + ε) * N p w; linarith))
  filter_upwards [i.val.open_source.mem_nhds hp, hunit] with q hq hqK
  refine ⟨hq, ?_⟩
  intro w
  by_cases hw : w = 0
  · simp [hw, P202.Geometry.LocalCurveTrapping.chartNorm]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hmem : ‖w‖⁻¹ • w ∈ K := by simp [K, norm_smul, hn.ne']
  have h := hqK _ hmem
  change (1 - ε) * P202.Geometry.LocalCurveTrapping.chartNorm g i p (‖w‖⁻¹ • w) <
    P202.Geometry.LocalCurveTrapping.chartNorm g i q (‖w‖⁻¹ • w) ∧
    P202.Geometry.LocalCurveTrapping.chartNorm g i q (‖w‖⁻¹ • w) <
    (1 + ε) * P202.Geometry.LocalCurveTrapping.chartNorm g i p (‖w‖⁻¹ • w) at h
  rw [P202.Geometry.LocalCurveTrapping.chartNorm_smul g i p hp,
    P202.Geometry.LocalCurveTrapping.chartNorm_smul g i q hq, abs_of_pos (inv_pos.mpr hn)] at h
  refine ⟨?_, ?_⟩
  · apply le_of_lt
    apply lt_of_mul_lt_mul_left _ (inv_nonneg.mpr hn.le)
    simpa only [mul_left_comm] using h.1
  · apply le_of_lt
    apply lt_of_mul_lt_mul_left _ (inv_nonneg.mpr hn.le)
    simpa only [mul_left_comm] using h.2


/-- The speed estimate uses only the local lower distance estimate and a
difference quotient in the chart of the velocity witness. -/
theorem infinitesimalSpeedBound_of_localComparison
    (comparison : Specs.Geo0702.Core.Distance.LocalComparison.{u}) :
    Specs.Geo0702.Core.Distance.InfinitesimalSpeedBound.{u} := by
  intro n M _ S g o c a b hab _ L hL hLip t ht v hv
  obtain ⟨hc, e, he, hsource, hderiv⟩ := hv
  let i : TangentIndex S := ⟨e, he⟩
  let N := P202.Geometry.LocalCurveTrapping.chartNorm g i (c t)
  let f : ℝ → Euclidean n := fun s => (e (c s)).val
  let w := (tangentStructure S).fiberCoordinates.equiv e he (c t) hsource v
  have hw : N w = tangentNorm g (c t) v :=
    P202.Geometry.LocalCurveTrapping.chartNorm_coordinates g i _ hsource v
  suffices hε : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * N w ≤ L by
    rw [← hw]
    by_contra! hh
    have hpos : 0 < N w := hL.trans_lt hh
    have hsmall : 0 < (N w - L) / (2 * N w) :=
      div_pos (sub_pos.mpr hh) (by positivity)
    have hlt : (N w - L) / (2 * N w) < 1 :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have h := hε _ hsmall hlt
    have hm : (N w - L) / (2 * N w) * N w = (N w - L) / 2 := by
      field_simp
    nlinarith
  intro ε hε hε1
  obtain ⟨R, hR, _, hball⟩ := comparison g (c t) e he hsource ε hε hε1
  let F := 𝓝[Icc a b \ {t}] t
  have hF : F.NeBot := accPt_principal_iff_nhdsWithin.mp ((uniqueDiffOn_Icc hab) t ht).accPt
  have hcont (z : Euclidean n) : ContinuousAt N z :=
    (P202.Geometry.LocalCurveTrapping.chartNorm_continuousAt g i _ hsource z).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hzero : N 0 = 0 := by simp [N, P202.Geometry.LocalCurveTrapping.chartNorm]
  have hclose : ∀ᶠ s in F, N (f s - f t) < R / 4 := by
    apply nhdsWithin_mono _ sdiff_subset
    have hdiff : ContinuousWithinAt (fun s => f s - f t) (Icc a b) t :=
      hderiv.continuousWithinAt.sub continuousWithinAt_const
    have h : ContinuousWithinAt (fun s => N (f s - f t)) (Icc a b) t :=
      (hcont (f t - f t)).comp_continuousWithinAt (f := fun s => f s - f t) hdiff
    apply h.tendsto.eventually_lt_const
    simpa [hzero] using (show 0 < R / 4 by positivity)
  have hcharts : ∀ᶠ s in F, c s ∈ e.source :=
    nhdsWithin_mono _ sdiff_subset (hc.tendsto (e.open_source.mem_nhds hsource))
  have hlimit : Tendsto (fun s => (1 - ε) * N (slope f t s)) F
      (𝓝 ((1 - ε) * N w)) :=
    (continuousAt_const.mul (hcont w)).tendsto.comp
      (hasDerivWithinAt_iff_tendsto_slope.mp hderiv)
  apply le_of_tendsto hlimit
  filter_upwards [hclose, hcharts,
    (self_mem_nhdsWithin : Icc a b \ {t} ∈ F)] with s hs hs' hst
  have hN (z : Euclidean n) : fixedNorm g e he (c t) hsource z = N z :=
    fixedNorm_eq_chartNorm g i _ hsource z
  have hbase : fixedNorm g e he (c t) hsource ((e (c t)).val - (e (c t)).val) < R / 4 := by
    rw [hN, sub_self, hzero]
    positivity
  have hsball : fixedNorm g e he (c t) hsource ((e (c s)).val - (e (c t)).val) < R / 4 := by
    rwa [hN]
  have hle := (hball (c t) hsource (c s) hs' hbase hsball).1.trans (hLip t ht s hst.1)
  rw [hN, abs_sub_comm t s] at hle
  have hnz : s - t ≠ 0 := sub_ne_zero.mpr hst.2
  rw [slope_def_module]
  change (1 - ε) * P202.Geometry.LocalCurveTrapping.chartNorm g i (c t)
    ((s - t)⁻¹ • (f s - f t)) ≤ L
  rw [P202.Geometry.LocalCurveTrapping.chartNorm_smul g i _ hsource, abs_inv]
  change (1 - ε) * (|s - t|⁻¹ * N (f s - f t)) ≤ L
  rw [mul_left_comm, ← div_eq_inv_mul]
  exact (div_le_iff₀ (abs_pos.mpr hnz)).mpr hle


open private Geo0702.singleSubdivision from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Base
open SmoothManifolds.PathIntegrationData (PiecewiseSmoothOn SmoothOnInterval)
open SmoothManifolds.PathIntegration (add_tendsto_interval)

private theorem smoothOnInterval_of_coordinates {a b : ℝ} {c : ℝ → M}
    (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (i : TangentIndex S) (hsource : MapsTo c (Icc a b) i.val.source)
    (f : ℝ → Euclidean n) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcoord : EqOn (fun s => (i.val (c s)).val) f (Icc a b)) :
    SmoothOnInterval S c a b := by
  refine ⟨hab, hc, ?_⟩
  intro t ht hlt
  have hshift := add_tendsto_interval hlt ht
  have hcont := (hc t ht).tendsto.comp hshift
  refine ⟨by simp, by simpa [ContinuousWithinAt, Function.comp_def] using hcont, ?_⟩
  intro e he hte
  let tr := i.val.symm.trans e
  have htr : i.val (c t) ∈ tr.source :=
    ⟨i.val.map_source (hsource ht), by simpa [i.val.left_inv (hsource ht)] using hte⟩
  obtain ⟨U, hU, htU, F, hF, hFeq⟩ :=
    (S.smoothStructure.property.1.2 i.val i.property e he).1 _ htr
  let fshift : ℝ → Euclidean n := fun s => f (t + s)
  have hfs : ContDiff ℝ (⊤ : ℕ∞) fshift :=
    hf.comp (contDiff_const.add contDiff_id)
  refine ⟨fshift ⁻¹' U, hU.preimage hfs.continuous, ?_, F ∘ fshift,
    hF.comp hfs.contDiffOn (fun _ hs => hs), ?_⟩
  · simpa [fshift] using (hcoord ht ▸ htU)
  · filter_upwards [hshift self_mem_nhdsWithin, hcont (e.open_source.mem_nhds hte),
      (hfs.continuous.continuousAt.tendsto (x := 0) |>.mono_left nhdsWithin_le_nhds)
        (hU.mem_nhds (show fshift 0 ∈ U by simpa [fshift] using (hcoord ht ▸ htU)))] with s hs hse hsU
    have hsrc := hsource hs
    have htrsrc : i.val (c (t + s)) ∈ tr.source :=
      ⟨i.val.map_source hsrc, by simpa [i.val.left_inv hsrc] using hse⟩
    change f (t + s) ∈ U at hsU
    change (e (c (t + s))).val = F (f (t + s))
    rw [← hcoord hs] at hsU ⊢
    have h := (hFeq _ htrsrc hsU).symm
    change (e (i.val.symm (i.val (c (t + s))))).val = _ at h
    rwa [i.val.left_inv hsrc] at h


private theorem smoothLength_mem (g : RiemannianMetric S) {a b : ℝ}
    (c : PiecewiseC1Curve S a b) (hc : PiecewiseSmoothOn S c a b) :
    length g c ∈ smoothPathLengths g (c a) (c b) := by
  let f : Icc a b → M := fun t => c t.val
  have heq : EqOn (IccExtend c.ordered f) c (Icc a b) := fun _ ht =>
    IccExtend_of_mem _ _ ht
  let d : BasedPath S a b (c a) (c b) :=
    ⟨⟨c.ordered, f, piecewiseSmoothOn_congr hc heq⟩, rfl, rfl⟩
  refine ⟨a, b, d, ?_⟩
  exact (PiecewiseCurves.length_eq_of_eqOn g d.val.toPiecewiseC1Curve c heq).symm

private def modelPoint (w : Euclidean n) : ModelSpace n .euclidean :=
  ⟨w, trivial⟩

private theorem chord (g : RiemannianMetric S) (i : TangentIndex S)
    (y z : M) (hy : y ∈ i.val.source) (hz : z ∈ i.val.source)
    (U : Set (ModelSpace n .euclidean)) (hU : U ⊆ i.val.target)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1,
      modelPoint (AffineMap.lineMap (i.val y).val (i.val z).val t) ∈ U)
    {B : ℝ} (hB : ∀ w ∈ U, P202.Geometry.LocalCurveTrapping.chartNorm g i
      (i.val.symm w) ((i.val z).val - (i.val y).val) ≤ B) :
    ∃ c : PiecewiseC1Curve S 0 1, c 0 = y ∧ c 1 = z ∧
      PiecewiseSmoothOn S c 0 1 ∧ length g c ≤ B := by
  let f : ℝ →ᵃ[ℝ] Euclidean n := AffineMap.lineMap (i.val y).val (i.val z).val
  let σ : ℝ → ModelSpace n .euclidean := modelPoint ∘ f
  let c : ℝ → M := i.val.symm ∘ σ
  have hsigma : Continuous σ := by
    exact (AffineMap.contDiff_lineMap (n := 1) _ _).continuous.subtype_mk _
  have htarget : MapsTo σ (Icc (0 : ℝ) 1) i.val.target := fun t ht => hU (hline t ht)
  have hc : ContinuousOn c (Icc (0 : ℝ) 1) :=
    i.val.symm.continuousOn.comp hsigma.continuousOn htarget
  have hsource : MapsTo c (Icc (0 : ℝ) 1) i.val.source :=
    fun t ht => i.val.map_target (htarget ht)
  have hcoord : EqOn (fun t => (i.val (c t)).val) f (Icc (0 : ℝ) 1) :=
    fun t ht => congrArg Subtype.val (i.val.right_inv (htarget ht))
  have hregular : CoordinateC1On S c (Icc 0 1) := by
    intro t ht
    exact ⟨i.val, i.property, hsource ht, f, (AffineMap.contDiff_lineMap _ _).contDiffAt,
      (hcoord ht).symm, Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, s ∈ Icc (0 : ℝ) 1)
        (fun s hs => hcoord hs)⟩
  let d : PiecewiseC1Curve S 0 1 := {
    ordered := zero_le_one
    toFun := c
    continuousOn := hc
    pieces := 1
    node := ![0, 1]
    monotone_node := by intro j k hjk; fin_cases j <;> fin_cases k <;> norm_num at *
    first_node := rfl
    last_node := rfl
    regular := by intro j; fin_cases j; exact hregular }
  have hd0 : d 0 = y := by
    change i.val.symm (modelPoint (f 0)) = y
    have hh : modelPoint (f 0) = i.val y := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
    rw [hh, i.val.left_inv hy]
  have hd1 : d 1 = z := by
    change i.val.symm (modelPoint (f 1)) = z
    have hh : modelPoint (f 1) = i.val z := Subtype.ext (AffineMap.lineMap_apply_one _ _)
    rw [hh, i.val.left_inv hz]
  refine ⟨d, hd0, hd1, ?_, ?_⟩
  · apply SmoothManifolds.PathIntegration.piecewiseSmoothOn_of_smoothPieces S c
      (Geo0702.singleSubdivision zero_lt_one)
    intro j hj
    have hj0 : j = 0 := by
      change j < 1 at hj
      omega
    subst j
    exact smoothOnInterval_of_coordinates zero_le_one hc i hsource f
      (AffineMap.contDiff_lineMap _ _) hcoord
  · have hspeed (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : speed g d t ≤ B := by
      have ht' := Ioo_subset_Icc_self ht
      have hJ := Icc_mem_nhds ht.1 ht.2
      have hvel := PiecewiseCurves.velocity_eq_coordinateExtension
        ((hc t ht').continuousAt hJ) hJ i.val i.property (hsource ht')
        (AffineMap.contDiff_lineMap (n := 1) (i.val y).val (i.val z).val).contDiffAt
        (Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, s ∈ Icc (0 : ℝ) 1)
        (fun s hs => hcoord hs))
      have hcoords : (tangentStructure S).fiberCoordinates.equiv i.val i.property (c t)
          (hsource ht') (velocity S c t) = (i.val z).val - (i.val y).val := by
        rw [hvel, LinearEquiv.apply_symm_apply, AffineMap.hasDerivAt_lineMap.deriv]
      have hb := hB (σ t) (hline t ht')
      change P202.Geometry.LocalCurveTrapping.chartNorm g i (c t) _ ≤ B at hb
      rw [← hcoords, P202.Geometry.LocalCurveTrapping.chartNorm_coordinates] at hb
      exact hb
    simpa only [length, intervalIntegral.integral_const, sub_zero, one_smul] using
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        (PiecewiseCurves.speed_integrable g d)
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume 0 1) hspeed


/-- A prefix in the controlled chart has frozen displacement at most a fixed
multiple of its length, including when subsequent portions leave the chart. -/
private theorem frozen_displacement_le_length (g : RiemannianMetric S)
    (i : TangentIndex S) (x : M) (hx : x ∈ i.val.source)
    {C : ℝ} (hC : 0 ≤ C) {a b : ℝ} (c : PiecewiseC1Curve S a b) {r : ℝ}
    (har : a ≤ r) (hrb : r ≤ b)
    (hs : MapsTo c (Icc a r) i.val.source)
    (hbound : ∀ t ∈ Icc a r, ∀ w,
      fixedNorm g i.val i.property x hx w ≤
        C * P202.Geometry.LocalCurveTrapping.chartNorm g i (c t) w) :
    fixedNorm g i.val i.property x hx ((i.val (c r)).val - (i.val (c a)).val) ≤
      C * length g c := by
  let core := frozenCore g i x hx
  let : InnerProductSpace.Core ℝ (FrozenCoordinates n) := core
  let : NormedAddCommGroup (FrozenCoordinates n) := core.toNormedAddCommGroup
  let : NormedSpace ℝ (FrozenCoordinates n) := InnerProductSpace.Core.toNormedSpace
  let E : Euclidean n ≃L[ℝ] FrozenCoordinates n := frozenLinearEquiv.toContinuousLinearEquiv
  let f : ℝ → FrozenCoordinates n := fun t => E (i.val (c t)).val
  have hsub : Icc a r ⊆ Icc a b := Icc_subset_Icc_right hrb
  have hfc : ContinuousOn f (Icc a r) :=
    E.continuous.comp_continuousOn
      ((continuous_subtype_val.comp_continuousOn i.val.continuousOn).comp
        (c.continuousOn.mono hsub) hs)
  have hd (t : ℝ) (ht : t ∈ Icc a r) (hn : t ∉ breakpoints c) :
      HasDerivAt f (E ((tangentStructure S).fiberCoordinates.equiv
        i.val i.property (c t) (hs ht) (velocity S c t))) t := by
    have hvel := PiecewiseCurves.hasVelocityAt_coordinates
      (PiecewiseCurves.hasVelocityAt_off_breakpoints c (hsub ht) hn) i.val i.property (hs ht)
    simpa [f, Function.comp_def] using
      (E.toContinuousLinearMap.hasFDerivAt.comp t hvel.hasFDerivAt).hasDerivAt
  have hci := Geo0701.C0101.length_formula.1 g c
  have hB : IntervalIntegrable (fun t => C * speed g c t) volume a r :=
    (hci.const_mul C).mono_set (by rw [uIcc_of_le har, uIcc_of_le c.ordered]; exact hsub)
  have hder : ∀ᵐ t ∂volume, t ∈ Ioc a r → ‖deriv f t‖ ≤ C * speed g c t := by
    filter_upwards [(breakpoints c).finite_toSet.countable.ae_notMem volume] with t ht hI
    have hJ := Ioc_subset_Icc_self hI
    rw [(hd t hJ ht).deriv]
    change fixedNorm g i.val i.property x hx _ ≤ _
    exact (hbound t hJ _).trans_eq
      (congrArg (C * ·) (P202.Geometry.LocalCurveTrapping.chartNorm_coordinates g i _ (hs hJ) _))
  have hfi : IntervalIntegrable (deriv f) volume a r := by
    apply hB.mono_fun' (aestronglyMeasurable_deriv f _)
    rw [uIoc_of_le har, Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact hder
  have hFTC : (∫ t in a..r, deriv f t) = f r - f a := by
    apply integral_eq_of_hasDerivAt_off_countable_of_le f (deriv f) har
      (breakpoints c).finite_toSet.countable hfc
    · intro t ht
      exact (hd t (Ioo_subset_Icc_self ht.1) ht.2).differentiableAt.hasDerivAt
    · exact hfi
  calc
    fixedNorm g i.val i.property x hx ((i.val (c r)).val - (i.val (c a)).val) =
        ‖f r - f a‖ := by
      change ‖E ((i.val (c r)).val - (i.val (c a)).val)‖ = _
      rw [map_sub]
    _ = ‖∫ t in a..r, deriv f t‖ := congrArg norm hFTC.symm
    _ ≤ ∫ t in a..r, C * speed g c t :=
      intervalIntegral.norm_integral_le_of_norm_le har hder hB
    _ = C * ∫ t in a..r, speed g c t := intervalIntegral.integral_const_mul _ _
    _ ≤ C * length g c := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact intervalIntegral.integral_mono_interval le_rfl har hrb
        (.of_forall (fun t => P202.Geometry.MetricFoundation.tangentNorm_nonneg g (c t) _)) hci


/-- A closed coordinate ball can be chosen inside the chart and inside the
neighborhood on which the two norm comparisons hold. -/
private theorem exists_controlled_ball (g : RiemannianMetric S) (i : TangentIndex S)
    (x : M) (hx : x ∈ i.val.source) {ε : ℝ} (hε : 0 < ε) :
    let N := fixedNorm g i.val i.property x hx
    ∃ R : ℝ, 0 < R ∧
      ∀ w : ModelSpace n .euclidean, N (w.val - (i.val x).val) ≤ R →
        w ∈ i.val.target ∧ ∀ v : Euclidean n,
          (1 - ε) * N v ≤ P202.Geometry.LocalCurveTrapping.chartNorm g i (i.val.symm w) v ∧
          P202.Geometry.LocalCurveTrapping.chartNorm g i (i.val.symm w) v ≤ (1 + ε) * N v := by
  let core := frozenCore g i x hx
  let : InnerProductSpace.Core ℝ (FrozenCoordinates n) := core
  let : NormedAddCommGroup (FrozenCoordinates n) := core.toNormedAddCommGroup
  let : NormedSpace ℝ (FrozenCoordinates n) := InnerProductSpace.Core.toNormedSpace
  let E : Euclidean n ≃L[ℝ] FrozenCoordinates n := frozenLinearEquiv.toContinuousLinearEquiv
  let f : FrozenCoordinates n → ModelSpace n .euclidean := modelPoint ∘ E.symm
  have hf : Continuous f := E.symm.continuous.subtype_mk _
  have hfx : f (E (i.val x).val) = i.val x := Subtype.ext (E.symm_apply_apply _)
  have hx' : i.val x ∈ i.val.target := i.val.map_source hx
  have hnear := (i.val.tendsto_symm hx).eventually (eventually_chartNorm_bounds g i x hx hε)
  have hnear' := ((hf.tendsto (E (i.val x).val)).mono_right (by rw [hfx])).eventually
    (hnear.and (i.val.open_target.mem_nhds hx'))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnear'
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro w hw
  have hb : E w.val ∈ Metric.ball (E (i.val x).val) r := by
    rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
    exact hw.trans_lt (half_lt_self hr)
  have hfw : f (E w.val) = w := Subtype.ext (E.symm_apply_apply _)
  have h := hsub hb
  change (_ ∧ _) ∧ f (E w.val) ∈ i.val.target at h
  rw [hfw] at h
  refine ⟨h.2, ?_⟩
  intro v
  simpa only [fixedNorm_eq_chartNorm] using h.1.2 v

private theorem fixedNorm_continuous (g : RiemannianMetric S) (i : TangentIndex S)
    (x : M) (hx : x ∈ i.val.source) : Continuous (fixedNorm g i.val i.property x hx) := by
  rw [show fixedNorm g i.val i.property x hx = P202.Geometry.LocalCurveTrapping.chartNorm g i x
    from funext (fixedNorm_eq_chartNorm g i x hx)]
  rw [continuous_iff_continuousAt]
  intro w
  exact (P202.Geometry.LocalCurveTrapping.chartNorm_continuousAt g i x hx w).comp
    (f := fun z : Euclidean n => (x, z)) (continuousAt_const.prodMk continuousAt_id)

private theorem closedBall_chord (g : RiemannianMetric S) (i : TangentIndex S)
    (x : M) (hx : x ∈ i.val.source) {R : ℝ} (y z : ModelSpace n .euclidean)
    (hy : fixedNorm g i.val i.property x hx (y.val - (i.val x).val) ≤ R)
    (hz : fixedNorm g i.val i.property x hx (z.val - (i.val x).val) ≤ R) :
    ∀ t ∈ Icc (0 : ℝ) 1, fixedNorm g i.val i.property x hx
      (AffineMap.lineMap y.val z.val t - (i.val x).val) ≤ R := by
  let core := frozenCore g i x hx
  let : InnerProductSpace.Core ℝ (FrozenCoordinates n) := core
  let : NormedAddCommGroup (FrozenCoordinates n) := core.toNormedAddCommGroup
  let : NormedSpace ℝ (FrozenCoordinates n) := InnerProductSpace.Core.toNormedSpace
  let E : Euclidean n ≃L[ℝ] FrozenCoordinates n := frozenLinearEquiv.toContinuousLinearEquiv
  intro t ht
  have hy' : E y.val ∈ Metric.closedBall (E (i.val x).val) R := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
    exact hy
  have hz' : E z.val ∈ Metric.closedBall (E (i.val x).val) R := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
    exact hz
  have h := (convex_closedBall (E (i.val x).val) R).lineMap_mem hy' hz' ht
  rw [Metric.mem_closedBall, dist_eq_norm] at h
  change ‖E (AffineMap.lineMap y.val z.val t - (i.val x).val)‖ ≤ R
  simpa only [AffineMap.lineMap_apply_module, map_add, map_smul, map_sub] using h


private theorem controlled_ball_estimates (g : RiemannianMetric S) (i : TangentIndex S)
    (x : M) (hx : x ∈ i.val.source) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let N := fixedNorm g i.val i.property x hx
    ∃ R : ℝ, 0 < R ∧
      {w : ModelSpace n .euclidean | N (w.val - (i.val x).val) ≤ R} ⊆ i.val.target ∧
      ∀ y ∈ i.val.source, ∀ z ∈ i.val.source,
        N ((i.val y).val - (i.val x).val) < R / 4 →
        N ((i.val z).val - (i.val x).val) < R / 4 →
        (∀ {a b : ℝ} (c : PiecewiseC1Curve S a b), c a = y → c b = z →
          (1 - ε) * N ((i.val z).val - (i.val y).val) ≤ length g c) ∧
        (∃ c : PiecewiseC1Curve S 0 1, c 0 = y ∧ c 1 = z ∧ PiecewiseSmoothOn S c 0 1 ∧
          length g c ≤ (1 + ε) * N ((i.val z).val - (i.val y).val)) := by
  let N := fixedNorm g i.val i.property x hx
  obtain ⟨R, hR, hctrl⟩ := exists_controlled_ball g i x hx hε
  let U : Set (ModelSpace n .euclidean) := {w | N (w.val - (i.val x).val) ≤ R}
  have hU : U ⊆ i.val.target := fun w hw => (hctrl w hw).1
  refine ⟨R, hR, hU, ?_⟩
  intro y hy z hz hyR hzR
  change N ((i.val y).val - (i.val x).val) < R / 4 at hyR
  change N ((i.val z).val - (i.val x).val) < R / 4 at hzR
  constructor
  · intro a b c hcy hcz
    let core := frozenCore g i x hx
    let : InnerProductSpace.Core ℝ (FrozenCoordinates n) := core
    let : NormedAddCommGroup (FrozenCoordinates n) := core.toNormedAddCommGroup
    let : NormedSpace ℝ (FrozenCoordinates n) := InnerProductSpace.Core.toNormedSpace
    let E : Euclidean n ≃L[ℝ] FrozenCoordinates n := frozenLinearEquiv.toContinuousLinearEquiv
    let K : Set M := i.val.symm '' U
    let W : Set M := i.val.source ∩ i.val ⁻¹'
      {w : ModelSpace n .euclidean | N (w.val - (i.val x).val) < R}
    have : T2Space M := S.topologicalManifold.hausdorff
    have hUc : IsCompact U := by
      let f : FrozenCoordinates n → ModelSpace n .euclidean := modelPoint ∘ E.symm
      have hf : Continuous f := E.symm.continuous.subtype_mk _
      have hEq : U = f '' Metric.closedBall (E (i.val x).val) R := by
        ext w
        constructor
        · intro hw
          refine ⟨E w.val, ?_, Subtype.ext (E.symm_apply_apply _)⟩
          rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
          exact hw
        · rintro ⟨v, hv, rfl⟩
          change ‖E (E.symm v - (i.val x).val)‖ ≤ R
          rwa [map_sub, E.apply_symm_apply, ← dist_eq_norm]
      rw [hEq]
      exact (isCompact_closedBall _ _).image hf
    have hK : IsClosed K := (hUc.image_of_continuousOn (i.val.symm.continuousOn.mono hU)).isClosed
    have hW : IsOpen W := i.val.isOpen_inter_preimage
      (isOpen_lt ((fixedNorm_continuous g i x hx).comp
        (continuous_subtype_val.sub continuous_const)) continuous_const)
    have hWK : W ⊆ K := by
      rintro q ⟨hq, hqR⟩
      have hh : N ((i.val q).val - (i.val x).val) < R := hqR
      exact ⟨i.val q, hh.le, i.val.left_inv hq⟩
    have hKs : K ⊆ i.val.source := by
      rintro _ ⟨w, hw, rfl⟩
      exact i.val.map_target (hU hw)
    have hKN : ∀ q ∈ K, ∀ v : Euclidean n,
        (1 - ε) * N v ≤ P202.Geometry.LocalCurveTrapping.chartNorm g i q v := by
      rintro _ ⟨w, hw, rfl⟩ v
      exact ((hctrl w hw).2 v).1
    have hΔ (q p : M) : N ((i.val q).val - (i.val p).val) ≤
        N ((i.val q).val - (i.val x).val) + N ((i.val p).val - (i.val x).val) := by
      change ‖E ((i.val q).val - (i.val p).val)‖ ≤
        ‖E ((i.val q).val - (i.val x).val)‖ + ‖E ((i.val p).val - (i.val x).val)‖
      simpa only [dist_eq_norm, map_sub] using
        dist_triangle_right (E (i.val q).val) (E (i.val p).val) (E (i.val x).val)
    have hpos : 0 < 1 - ε := sub_pos.mpr hε1
    by_contra! hshort
    have hlen : (1 - ε)⁻¹ * length g c < R / 2 := by
      rw [← div_eq_inv_mul, div_lt_iff₀ hpos]
      have hsum : N ((i.val z).val - (i.val x).val) +
          N ((i.val y).val - (i.val x).val) < R / 2 := by linarith
      have hmul := mul_lt_mul_of_pos_left ((hΔ z y).trans_lt hsum) hpos
      rw [mul_comm (1 - ε) (R / 2)] at hmul
      exact hshort.trans hmul
    let A := c ⁻¹' K
    have hAclosed : IsClosed (A ∩ Icc a b) := by
      simpa [A, inter_comm] using c.continuousOn.preimage_isClosed_of_isClosed
        isClosed_Icc hK
    have haA : a ∈ A := by
      change c a ∈ K
      rw [hcy]
      exact hWK ⟨hy, hyR.trans (by linarith)⟩
    have hdisp {r : ℝ} (hra : a ≤ r) (hrb : r ≤ b) (hpre : Icc a r ⊆ A) :
        N ((i.val (c r)).val - (i.val y).val) ≤ (1 - ε)⁻¹ * length g c := by
      rw [← hcy]
      apply frozen_displacement_le_length g i x hx (inv_nonneg.mpr hpos.le) c hra hrb
        (fun _ ht => hKs (hpre ht))
      intro t ht v
      rw [← div_eq_inv_mul, le_div_iff₀ hpos, mul_comm]
      exact hKN _ (hpre ht) v
    have hstay : Icc a b ⊆ A := by
      apply hAclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset haA
      intro t ht hpre
      have hctW : c t ∈ W := by
        refine ⟨hKs (hpre ⟨ht.1, le_rfl⟩), ?_⟩
        have htri : N ((i.val (c t)).val - (i.val x).val) ≤
            N ((i.val (c t)).val - (i.val y).val) + N ((i.val y).val - (i.val x).val) := by
          change ‖E ((i.val (c t)).val - (i.val x).val)‖ ≤
            ‖E ((i.val (c t)).val - (i.val y).val)‖ + ‖E ((i.val y).val - (i.val x).val)‖
          simpa only [dist_eq_norm, map_sub] using
            dist_triangle (E (i.val (c t)).val) (E (i.val y).val) (E (i.val x).val)
        exact htri.trans_lt (by linarith [hdisp ht.1 ht.2.le hpre])
      have hct : ContinuousWithinAt c (Ioi t) t :=
        (c.continuousOn t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ht)
      exact mem_of_superset (hct.preimage_mem_nhdsWithin (hW.mem_nhds hctW))
        (fun s hs => hWK hs)
    have hd := hdisp c.ordered le_rfl hstay
    rw [hcz, ← div_eq_inv_mul, le_div_iff₀ hpos, mul_comm] at hd
    exact hshort.not_ge hd
  · apply chord g i y z hy hz U hU
    · exact closedBall_chord g i x hx (i.val y) (i.val z)
        (hyR.le.trans (by linarith)) (hzR.le.trans (by linarith))
    · exact fun w hw => ((hctrl w hw).2 _).2

theorem localComparison : Specs.Geo0702.Core.Distance.LocalComparison.{u} := by
  intro n M _ S g x e he hx ε hε hε1
  let i : TangentIndex S := ⟨e, he⟩
  obtain ⟨R, hR, htarget, hest⟩ := controlled_ball_estimates g i x hx hε hε1
  refine ⟨R, hR, htarget, ?_⟩
  intro y hy z hz hyr hzr
  obtain ⟨hlower, c, hc0, hc1, hs, hupper⟩ := hest y hy z hz hyr hzr
  have hm : length g c ∈ smoothPathLengths g y z := by
    rw [← hc0, ← hc1]
    exact smoothLength_mem g c hs
  refine ⟨le_csInf ⟨_, hm⟩ ?_, (csInf_le (smoothPathLengths_bddBelow g y z) hm).trans hupper⟩
  intro L hL
  obtain ⟨a, b, d, hd0, hd1, rfl⟩ := smoothPathLengths_subset g y z hL
  exact hlower d hd0 hd1

theorem infinitesimalSpeedBound : Specs.Geo0702.Core.Distance.InfinitesimalSpeedBound.{u} :=
  infinitesimalSpeedBound_of_localComparison localComparison


open private Geo0702.piecewiseSmoothOn_comp_affine from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Base

private theorem smoothPathLengths_add (g : RiemannianMetric S) {p q r : M} {A B : ℝ}
    (hA : A ∈ smoothPathLengths g p q) (hB : B ∈ smoothPathLengths g q r) :
    A + B ∈ smoothPathLengths g p r := by
  obtain ⟨a, b, c, rfl⟩ := hA
  obtain ⟨l, z, d, rfl⟩ := hB
  let C := c.val.toPiecewiseC1Curve
  let D := d.val.toPiecewiseC1Curve
  have hC : PiecewiseSmoothOn S C a b := c.val.piecewiseSmooth
  have hD : PiecewiseSmoothOn S D l z := d.val.piecewiseSmooth
  have hCp : C a = p := (c.val.toPiecewiseC1Curve_apply ⟨a, le_rfl, c.val.ordered⟩).trans c.property.1
  have hCq : C b = q := (c.val.toPiecewiseC1Curve_apply ⟨b, c.val.ordered, le_rfl⟩).trans c.property.2
  have hDq : D l = q := (d.val.toPiecewiseC1Curve_apply ⟨l, le_rfl, d.val.ordered⟩).trans d.property.1
  have hDr : D z = r := (d.val.toPiecewiseC1Curve_apply ⟨z, d.val.ordered, le_rfl⟩).trans d.property.2
  change length g C + length g D ∈ smoothPathLengths g p r
  rcases D.ordered.eq_or_lt with rfl | hlt
  · have hqr := hDq.symm.trans hDr
    rw [show length g D = 0 by simp [length], add_zero, ← hqr, ← hCp, ← hCq]
    exact smoothLength_mem g C hC
  obtain ⟨E, he, hLe⟩ := P202.Geometry.LengthDistance.translate_curve g D b
  let z' := b + (z - l)
  have hbz : b < z' := by dsimp [z']; linarith
  have hstart : E b = q := by simpa only [sub_self, zero_add, hDq] using he ⟨le_rfl, hbz.le⟩
  have hend : E z' = r := by
    rw [he ⟨hbz.le, le_rfl⟩]
    change D (z' - b + l) = r
    rw [show z' - b + l = z by dsimp [z']; ring, hDr]
  have hE' : PiecewiseSmoothOn S (fun t => D ((l - b) + 1 * t)) b z' := by
    apply Geo0702.piecewiseSmoothOn_comp_affine zero_le_one hbz
    simpa only [one_mul, show l - b + b = l by ring, show l - b + z' = z by dsimp [z']; ring]
      using hD
  have hE : PiecewiseSmoothOn S E b z' :=
    piecewiseSmoothOn_congr hE' (fun t ht => by
      rw [he ht]
      change D (t - b + l) = D (l - b + 1 * t)
      rw [show t - b + l = l - b + 1 * t by ring])
  have hjoin := hCq.trans hstart.symm
  obtain ⟨F, hFC, hFE, hLF⟩ :=
    P202.Geometry.MetricFoundation.concatenation_length g C E hjoin
  have hF : PiecewiseSmoothOn S F a z' := by
    apply piecewiseSmoothOn_congr
      (SmoothManifolds.PathIntegration.concatenate_piecewiseSmoothOn S C E hC hE hjoin)
    intro t ht
    by_cases htb : t ≤ b
    · exact (hFC ⟨ht.1, htb⟩).trans
        ((SmoothManifolds.PathIntegration.concatenate_eq_left C E C.ordered)
          ⟨ht.1, htb⟩).symm
    · exact (hFE ⟨le_of_not_ge htb, ht.2⟩).trans
        ((SmoothManifolds.PathIntegration.concatenate_eq_right C E hjoin)
          ⟨le_of_not_ge htb, ht.2⟩).symm
  have hm := smoothLength_mem g F hF
  rwa [hLF, hLe, hFC ⟨le_rfl, C.ordered⟩, hCp, hFE ⟨hbz.le, le_rfl⟩, hend] at hm

/-- Replace finitely many subarcs in controlled chart balls by chords. The
length factor is uniform, and tends to one as the balls are shrunk. -/
private theorem smooth_approximation (g : RiemannianMetric S) {a b : ℝ}
    (c : PiecewiseC1Curve S a b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ L ∈ smoothPathLengths g (c a) (c b), L ≤ ((1 + ε) / (1 - ε)) * length g c := by
  classical
  let factor := (1 + ε) / (1 - ε)
  have hpos : 0 < 1 - ε := sub_pos.mpr hε1
  choose e he hx using S.smoothStructure.property.1.1
  let i (x : M) : TangentIndex S := ⟨e x, he x⟩
  let N (x : M) := fixedNorm g (e x) (he x) x (hx x)
  choose R hR htarget hest using fun x : M => controlled_ball_estimates g (i x) x (hx x) hε hε1
  let V (x : M) : Set M := (e x).source ∩ (e x) ⁻¹'
    {w : ModelSpace n .euclidean | N x (w.val - (e x x).val) < R x / 4}
  have hVo (x : M) : IsOpen (V x) := (e x).isOpen_inter_preimage
    (isOpen_lt ((fixedNorm_continuous g (i x) x (hx x)).comp
      (continuous_subtype_val.sub continuous_const)) continuous_const)
  have hVx (x : M) : x ∈ V x := by
    refine ⟨hx x, ?_⟩
    change N x ((e x x).val - (e x x).val) < R x / 4
    have hr := hR x
    simp [N, fixedNorm, tangentNorm, pairing]
    linarith
  let cover (x : M) : Set (Icc a b) := (fun t : Icc a b => c t.val) ⁻¹' V x
  have hcover : univ ⊆ ⋃ x, cover x := fun t _ => mem_iUnion.mpr ⟨c t.val, hVx _⟩
  obtain ⟨node, hfirst, hmono, ⟨k, hlast⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc c.ordered
      (c := cover) (fun x => (hVo x).preimage c.continuousOn.domRestrict) hcover
  have hpiece (j : ℕ) :
      ∃ L ∈ smoothPathLengths g (c (node j).val) (c (node (j+1)).val),
        L ≤ factor * ∫ t in (node j).val..(node (j+1)).val, speed g c t := by
    obtain ⟨x, hxj⟩ := hsub j
    have hj := hmono (Nat.le_succ j)
    have hy : c (node j).val ∈ V x := hxj ⟨le_rfl, hj⟩
    have hz : c (node (j+1)).val ∈ V x := hxj ⟨hj, le_rfl⟩
    obtain ⟨hlow, d, hd0, hd1, hdS, hdL⟩ :=
      hest x _ hy.1 _ hz.1 hy.2 hz.2
    let subarc := PiecewiseCurves.restrict c (node j).val (node (j+1)).val
      (node j).property.1 hj (node (j+1)).property.2
    have h₁ := hlow subarc rfl rfl
    refine ⟨length g d, ?_, hdL.trans ?_⟩
    · rw [← hd0, ← hd1]
      exact smoothLength_mem g d hdS
    · change _ ≤ factor * length g subarc
      unfold factor
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      calc
        _ = (1 + ε) * ((1 - ε) *
            N x ((e x (c (node (j+1)).val)).val - (e x (c (node j).val)).val)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by linarith)
  have happ (j : ℕ) :
      ∃ L ∈ smoothPathLengths g (c a) (c (node j).val),
        L ≤ factor * ∫ t in a..(node j).val, speed g c t := by
    induction j with
    | zero =>
      rw [hfirst]
      let d := PiecewiseCurves.stationary S a a le_rfl (c a)
      refine ⟨0, ?_, by simp⟩
      simpa [d, length, PiecewiseCurves.stationary] using smoothLength_mem g d
        (constant_piecewiseSmooth S (c a) le_rfl)
    | succ j ih =>
      obtain ⟨L, hL, hLb⟩ := ih
      obtain ⟨D, hD, hDb⟩ := hpiece j
      refine ⟨L+D, smoothPathLengths_add g hL hD, ?_⟩
      have hi := Geo0701.C0101.length_formula.1 g c
      have hi' : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b →
          IntervalIntegrable (speed g c) volume s t := by
        intro s t hs hst ht
        exact hi.mono_set (by rw [uIcc_of_le c.ordered, uIcc_of_le hst]; exact Icc_subset_Icc hs ht)
      have hj := hmono (Nat.le_succ j)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi' le_rfl (node j).property.1 (node j).property.2)
        (hi' (node j).property.1 hj (node (j+1)).property.2), mul_add]
      exact add_le_add hLb hDb
  simpa only [hlast k le_rfl, length] using happ k


private theorem smoothPathLengths_nonempty_of_pathLengths (g : RiemannianMetric S) {p q : M}
    (h : (pathLengths g p q).Nonempty) : (smoothPathLengths g p q).Nonempty := by
  obtain ⟨_, a, b, c, hp, hq, rfl⟩ := h
  obtain ⟨L, hL, _⟩ := smooth_approximation g c (ε := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨L, by simpa only [hp, hq] using hL⟩

private theorem smoothDistance_eq_sInf (g : RiemannianMetric S) {p q : M}
    (h : (pathLengths g p q).Nonempty) : smoothDistance g p q = sInf (pathLengths g p q) := by
  have hne := smoothPathLengths_nonempty_of_pathLengths g h
  apply le_antisymm
  · apply le_csInf h
    rintro L ⟨a, b, c, hp, hq, rfl⟩
    let f : ℝ → ℝ := fun ε => ((1 + ε) / (1 - ε)) * length g c
    have hf : ContinuousAt f 0 := by
      unfold f
      exact ((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (by norm_num)).mul continuousAt_const
    have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (length g c)) := by
      simpa [f] using hf.continuousWithinAt.tendsto (s := Ioi 0)
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with ε hε hε1
    obtain ⟨A, hA, hAb⟩ := smooth_approximation g c hε hε1
    rw [hp, hq] at hA
    exact (csInf_le (smoothPathLengths_bddBelow g p q) hA).trans hAb
  · exact csInf_le_csInf (P202.Geometry.LengthDistance.pathLengths_bddBelow g p q) hne
      (smoothPathLengths_subset g p q)

theorem componentDistance_eq : Specs.Geo0702.Core.Distance.ComponentDistanceEq.{u} := by
  intro n M _ S g o p q
  have hf : P202Specs.Geometry.LengthDistance.component_finiteType.{u} :=
    (Geo0701.C0101.metric_distance.{u}).2.2.2.2.1
  exact smoothDistance_eq_sInf g (hf g o p q).1

theorem lengthDistance_eq : Specs.Geo0702.Core.Distance.LengthDistanceEq.{u} := by
  intro n M _ _ S g p q
  have h (x : M) : x ∈ connectedComponent p := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  exact componentDistance_eq g p ⟨p, h p⟩ ⟨q, h q⟩

theorem componentMetric : Specs.Geo0702.Core.Distance.ComponentMetric.{u} := by
  intro n M _ S g o
  have hf : P202Specs.Geometry.LengthDistance.component_finiteType.{u} :=
    (Geo0701.C0101.metric_distance.{u}).2.2.2.2.1
  have hm : P202Specs.Geometry.LengthDistance.component_metricType.{u} :=
    (Geo0701.C0101.metric_distance.{u}).2.2.2.2.2.1
  refine ⟨fun p q => ⟨smoothPathLengths_nonempty_of_pathLengths g (hf g o p q).1,
    smoothPathLengths_bddBelow g p.val q.val⟩, ?_⟩
  obtain ⟨d, ht, hd⟩ := hm g o
  exact ⟨d, ht, fun p q => (hd p q).trans (componentDistance_eq g o p q).symm⟩

/-- On a preconnected manifold the metric can be taken directly on the
ambient type, including if that type is empty. -/
theorem smoothDistance_metric [PreconnectedSpace M] (g : RiemannianMetric S) :
    ∃ d : MetricSpace M,
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace M) ∧
      ∀ p q, @dist _ d.toDist p q = smoothDistance g p q := by
  obtain ⟨d, ht, hd⟩ := Geo0701.C0101.lengthDistance_metric g
  exact ⟨d, ht, fun p q => (hd p q).trans (lengthDistance_eq g p q).symm⟩

end Geo0702.Distance
