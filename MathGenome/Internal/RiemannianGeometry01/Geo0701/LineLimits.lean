import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0101
import MathGenome.Internal.RiemannianGeometry01.Geo0701.GeodesicLines
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LineLimits
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Basic

set_option autoImplicit false

namespace Geo0701.LineLimits

open SmoothManifolds.AtlasData P202.ConnectionData P202.MetricData
  P202.GeodesicData P202.LeviCivitaData P202.CompleteExponentialData
open Filter Set
open scoped Topology

universe u

/-- Distance minus time. The forward end uses `true` and the backward end uses `false`. -/
noncomputable def distanceMinusTime : Specs.Geo0701.LineLimits.distanceMinusTimeType.{u} :=
  Specs.Geo0701.LineLimits.distanceMinusTimeValue

/-- The Busemann function of the selected end of the line. -/
noncomputable def busemann : Specs.Geo0701.LineLimits.busemannType.{u} :=
  Specs.Geo0701.LineLimits.busemannValue

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
  {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
  {C : Connection (tangentBundle S)} {hC : IsLeviCivita g C} {q : ℝ → Phase S}

private theorem length_triangle (x y z : M) :
    lengthDistance g x z ≤ lengthDistance g x y + lengthDistance g y z := by
  obtain ⟨d, _, hd⟩ := C0101.lengthDistance_metric g
  let _ : MetricSpace M := d
  simpa only [hd] using (dist_triangle x y z)

private theorem length_triangle_left (x y z : M) :
    lengthDistance g x y ≤ lengthDistance g z x + lengthDistance g z y := by
  obtain ⟨d, _, hd⟩ := C0101.lengthDistance_metric g
  let _ : MetricSpace M := d
  simpa only [hd] using (dist_triangle_left x y z)

omit [PreconnectedSpace M] in
private theorem oriented_distance (hq : IsUnitLine g C hC q) (forward : Bool) (s t : ℝ) :
    lengthDistance g (linePosition q (if forward then s else -s))
      (linePosition q (if forward then t else -t)) = |t - s| := by
  cases forward
  · simp only [Bool.false_eq_true, ite_false, hq.2.2]
    rw [show -t - -s = -(t - s) by ring, abs_neg]
  · simpa using hq.2.2 s t

theorem antitone (hq : IsUnitLine g C hC q) (forward : Bool) (x : M) :
    AntitoneOn (fun t => distanceMinusTime g q forward t x) (Ici 0) := by
  intro s _ t _ hst
  let p := linePosition q (if forward then s else -s)
  let r := linePosition q (if forward then t else -t)
  have hpr : lengthDistance g p r = t - s :=
    (oriented_distance g hq forward s t).trans (abs_of_nonneg (sub_nonneg.mpr hst))
  have htri := length_triangle g x p r
  change lengthDistance g x r - t ≤ lengthDistance g x p - s
  linarith

theorem lower_bound (hq : IsUnitLine g C hC q) (forward : Bool) (x : M)
    (t : ℝ) (ht : 0 ≤ t) :
    -lengthDistance g x (linePosition q 0) ≤ distanceMinusTime g q forward t x := by
  let r := linePosition q (if forward then t else -t)
  have h0 : (if forward then (0 : ℝ) else -0) = 0 := by simp
  have hdist : lengthDistance g (linePosition q 0) r = t := by
    simpa only [h0, sub_zero, abs_of_nonneg ht] using oriented_distance g hq forward 0 t
  have htri := length_triangle_left g (linePosition q 0) r x
  change -lengthDistance g x (linePosition q 0) ≤ lengthDistance g x r - t
  linarith

theorem tendsto (hq : IsUnitLine g C hC q) (forward : Bool) (x : M) :
    Tendsto (fun t => distanceMinusTime g q forward t x) atTop
      (𝓝 (busemann g q forward x)) := by
  let f : ℝ → ℝ := fun t => distanceMinusTime g q forward t x
  let A := f '' Ici 0
  change Tendsto f atTop (𝓝 (sInf A))
  have hne : A.Nonempty := ⟨f 0, mem_image_of_mem f (show (0 : ℝ) ∈ Ici 0 by simp)⟩
  have hbounded : BddBelow A := by
    refine ⟨-lengthDistance g x (linePosition q 0), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact lower_bound g hq forward x t ht
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨_, ⟨T, hT, rfl⟩, hclose⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf A) hε)
  refine ⟨T, fun t ht => ?_⟩
  have ht0 : t ∈ Ici (0 : ℝ) := le_trans hT ht
  have hlo : sInf A ≤ f t := csInf_le hbounded (mem_image_of_mem f ht0)
  have hhi : f t ≤ f T := antitone g hq forward x hT ht0 ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

theorem finite_lipschitz (q : ℝ → Phase S) (forward : Bool) (t : ℝ) (x y : M) :
    |distanceMinusTime g q forward t x - distanceMinusTime g q forward t y| ≤
      lengthDistance g x y := by
  obtain ⟨d, _, hd⟩ := C0101.lengthDistance_metric g
  let _ : MetricSpace M := d
  let z := linePosition q (if forward then t else -t)
  change |lengthDistance g x z - t - (lengthDistance g y z - t)| ≤ lengthDistance g x y
  rw [sub_sub_sub_cancel_right]
  simpa only [hd] using abs_dist_sub_le x y z

theorem busemann_lipschitz (hq : IsUnitLine g C hC q) (forward : Bool) (x y : M) :
    |busemann g q forward x - busemann g q forward y| ≤ lengthDistance g x y := by
  apply le_of_tendsto
    (((tendsto g hq forward x).sub (tendsto g hq forward y)).abs)
  exact Eventually.of_forall fun t => finite_lipschitz g q forward t x y

theorem uniform_on_compact (hq : IsUnitLine g C hC q) (forward : Bool)
    (K : Set M) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t ≥ T, ∀ x ∈ K,
      |distanceMinusTime g q forward t x - busemann g q forward x| < ε := by
  obtain ⟨d, htop, hd⟩ := C0101.lengthDistance_metric g
  let _ : MetricSpace M := d.replaceTopology htop.symm
  let f := distanceMinusTime g q forward
  let b := busemann g q forward
  obtain ⟨centers, _, hfinite, hcover⟩ := hK.finite_cover_balls (show 0 < ε / 3 by positivity)
  have hcenters : ∀ᶠ t : ℝ in atTop, ∀ c ∈ centers, |f t c - b c| < ε / 3 := by
    refine hfinite.eventually_all.mpr fun c _ => ?_
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (tendsto g hq forward c) (ε / 3) (by positivity))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hcenters
  refine ⟨T, fun t ht x hx => ?_⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcover hx)
  have hnear : lengthDistance g x c < ε / 3 := (hd x c) ▸ (Metric.mem_ball.mp hxc)
  have hfiniteLip := finite_lipschitz g q forward t x c
  have hlimitLip := busemann_lipschitz g hq forward x c
  rw [abs_sub_comm] at hlimitLip
  have htriangle : |f t x - b x| ≤ |f t x - f t c| + |f t c - b c| + |b c - b x| := by
    simpa only [Real.dist_eq] using
      (calc
        dist (f t x) (b x) ≤ dist (f t x) (b c) + dist (b c) (b x) :=
          dist_triangle _ _ _
        _ ≤ dist (f t x) (f t c) + dist (f t c) (b c) + dist (b c) (b x) :=
          add_le_add_left (dist_triangle (f t x) (f t c) (b c)) _)
  change |f t x - f t c| ≤ lengthDistance g x c at hfiniteLip
  change |b c - b x| ≤ lengthDistance g x c at hlimitLip
  change |f t x - b x| < ε
  linarith [hT t ht c hc]

theorem sum_nonneg (hq : IsUnitLine g C hC q) (x : M) :
    0 ≤ busemann g q true x + busemann g q false x := by
  apply ge_of_tendsto ((tendsto g hq true x).add (tendsto g hq false x))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have htri := length_triangle_left g (linePosition q t) (linePosition q (-t)) x
  rw [hq.2.2, abs_of_nonpos (by linarith : -t - t ≤ 0)] at htri
  change 0 ≤ (lengthDistance g x (linePosition q t) - t) +
    (lengthDistance g x (linePosition q (-t)) - t)
  linarith

theorem on_line (hq : IsUnitLine g C hC q) (s : ℝ) :
    busemann g q true (linePosition q s) = -s ∧
    busemann g q false (linePosition q s) = s := by
  constructor
  · apply tendsto_nhds_unique (tendsto g hq true (linePosition q s))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop s] with t ht
    change -s = lengthDistance g (linePosition q s) (linePosition q t) - t
    rw [hq.2.2, abs_of_nonneg (sub_nonneg.mpr ht)]
    ring
  · apply tendsto_nhds_unique (tendsto g hq false (linePosition q s))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (-s)] with t ht
    change s = lengthDistance g (linePosition q s) (linePosition q (-t)) - t
    rw [hq.2.2, abs_of_nonpos (by linarith : -t - s ≤ 0)]
    ring

end Geo0701.LineLimits
