import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HMorse
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HCompactPaths
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HImageRay
import Batteries.Tactic.OpenPrivate

namespace Geo05

open Filter Set unitInterval
open SegmentSpec (ArcInterval arcParameter)
open StoppedPathSpec (Time zeroTime clip_ofReal segmentTime)

open private arcParameter_unitParameter from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments

universe u v

private theorem stopped_apply_arc {Y : Type v} [MetricSpace Y] {x y : Y}
    (p : UnitSegment x y) (r : ArcInterval x y) :
    StoppedPath.curve (StoppedPath.ofSegment p).val ⟨r.val, r.property.1⟩ = p.val r := by
  change p.val (segmentTime x y ⟨r.val, r.property.1⟩) = p.val r
  exact congrArg p.val (Subtype.ext (min_eq_left r.property.2))

private theorem stopped_mem_normalized_range {Y : Type v} [MetricSpace Y] {x y : Y}
    (p : UnitSegment x y) (t : Time) :
    StoppedPath.curve (StoppedPath.ofSegment p).val t ∈ range (fun s : I => p.normalize.val s) := by
  let r := segmentTime x y t
  obtain ⟨s, hs⟩ : ∃ s : I, arcParameter x y s = r :=
    ⟨_, arcParameter_unitParameter r⟩
  exact ⟨s, congrArg p.val hs⟩

private theorem exists_dist_lt_of_hausdorffEDist_lt {Y : Type v} [MetricSpace Y]
    {A B : Set Y} {x : Y} {r : ℝ} (hr : 0 < r) (hx : x ∈ A)
    (h : Metric.hausdorffEDist A B < ENNReal.ofReal r) :
    ∃ y ∈ B, dist x y < r := by
  obtain ⟨y, hy, hxy⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hx h
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hxy
  exact ⟨y, hy, hxy⟩

/-- The image of a based unit ray under a quasi-isometric embedding is uniformly
close in both directions to a based unit ray in a proper slim geodesic target. -/
theorem image_ray : ImageRaySpec.image_ray.{u, v} := by
  classical
  intro δ lam ε hδ hlam hε
  obtain ⟨M, hM, hmorse⟩ := morse_stability.{v} δ lam ε hδ hlam hε
  have hmargin : 0 < M + 1 := by positivity
  refine ⟨M + 1 + 1, by positivity, ?_⟩
  intro X Y _ _ _ hgeo hslim f hf o α
  let g : Time → Y := f ∘ α.val
  have hbase : g zeroTime = f o := congrArg f α.property.2
  change ∃ β : GeodesicRay (f o),
    (∀ s, ∃ t, dist (g s) (β.val t) ≤ M + 1 + 1) ∧
    (∀ t, ∃ s, dist (β.val t) (g s) ≤ M + 1 + 1) ∧
    Metric.hausdorffEDist (range g) (range β.val) ≤ ENNReal.ofReal (M + 1 + 1)
  rw [← hbase]
  let time (n : ℕ) : Time := ⟨n, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n⟩
  let x (n : ℕ) : Y := g (time n)
  let p (n : ℕ) : UnitSegment (g zeroTime) (x n) :=
    Classical.choice (hgeo (g zeroTime) (x n))
  let q (n : ℕ) (s : Icc (0 : ℝ) n) : Y := g ⟨s.val, s.property.1⟩
  have hclose (n : ℕ) :
      Metric.hausdorffEDist (range (q n)) (range (fun s : I => (p n).normalize.val s)) <
        ENNReal.ofReal (M + 1) := by
    apply lt_of_le_of_lt (hmorse hgeo hslim (Nat.cast_nonneg n) (q n) ?_ (p n).normalize)
    · exact (ENNReal.ofReal_lt_ofReal_iff hmargin).2 (lt_add_one M)
    · refine ⟨hf.1, hf.2.1, fun a b => ?_⟩
      simpa only [q, g, Function.comp_apply, α.property.1.dist_eq, Subtype.dist_eq] using
        hf.2.2 (α.val ⟨a.val, a.property.1⟩) (α.val ⟨b.val, b.property.1⟩)
  have hlen : Tendsto (fun n => dist (g zeroTime) (x n)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    have hinv : 0 < lam⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hlam)
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [(hnat.const_mul_atTop hinv).eventually_ge_atTop (B + ε)] with n hn
    have hlower := (hf.2.2 (α.val zeroTime) (α.val (time n))).1
    change lam⁻¹ * dist (α.val zeroTime) (α.val (time n)) - ε ≤ _ at hlower
    rw [α.property.1.dist_eq] at hlower
    change lam⁻¹ * |0 - (n : ℝ)| - ε ≤ dist (g zeroTime) (x n) at hlower
    rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)] at hlower
    linarith only [hlower, hn]
  obtain ⟨β, φ, hφ, hconv⟩ := StoppedPath.segments_subsequence_tendsto_ray x p hlen
  let chord (n : ℕ) := (StoppedPath.ofSegment (p n)).val
  have huniform (T : Time) :
      ∀ᶠ n in atTop, ∀ t ∈ Iic T, dist (β.val t) (StoppedPath.curve (chord (φ n)) t) < 1 :=
    (Metric.tendstoUniformlyOn_iff.mp (hconv T)) 1 zero_lt_one
  have forward : ∀ s, ∃ t, dist (g s) (β.val t) ≤ M + 1 + 1 := by
    intro s
    let T : Time := ⟨dist (g zeroTime) (g s) + (M + 1), add_nonneg dist_nonneg hmargin.le⟩
    have hnat : Tendsto (fun n : ℕ => (φ n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    obtain ⟨n, hn, hnear⟩ := ((hnat.eventually_ge_atTop s.val).and (huniform T)).exists
    have hs : g s ∈ range (q (φ n)) := ⟨⟨s.val, s.property, hn⟩, rfl⟩
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_dist_lt_of_hausdorffEDist_lt hmargin hs (hclose (φ n))
    let r := arcParameter (g zeroTime) (x (φ n)) z
    let t : Time := ⟨r.val, r.property.1⟩
    have heval : StoppedPath.curve (chord (φ n)) t = (p (φ n)).normalize.val z :=
      stopped_apply_arc (p (φ n)) r
    have hrad : dist (g zeroTime) (StoppedPath.curve (chord (φ n)) t) = t.val := by
      rw [StoppedPath.dist_origin]
      change StoppedPathSpec.clip (ENNReal.ofReal _) t = _
      rw [clip_ofReal _ dist_nonneg, min_eq_left r.property.2]
    have hsz : dist (g s) (StoppedPath.curve (chord (φ n)) t) ≤ M + 1 := by
      rw [heval]
      exact hz.le
    have ht : t ∈ Iic T := by
      change t.val ≤ dist (g zeroTime) (g s) + (M + 1)
      rw [← hrad]
      exact (dist_triangle _ (g s) _).trans (add_le_add_right hsz _)
    refine ⟨t, (dist_triangle _ (StoppedPath.curve (chord (φ n)) t) _).trans ?_⟩
    have hct := hnear t ht
    rw [dist_comm (β.val t)] at hct
    exact add_le_add hsz hct.le
  have backward : ∀ t, ∃ s, dist (β.val t) (g s) ≤ M + 1 + 1 := by
    intro t
    obtain ⟨n, hn⟩ := (huniform t).exists
    have ht := hn t (mem_Iic.mpr le_rfl)
    have hmem := stopped_mem_normalized_range (p (φ n)) t
    have hsym := hclose (φ n)
    rw [Metric.hausdorffEDist_comm] at hsym
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_dist_lt_of_hausdorffEDist_lt hmargin hmem hsym
    refine ⟨⟨s.val, s.property.1⟩, (dist_triangle _ (StoppedPath.curve (chord (φ n)) t) _).trans ?_⟩
    rw [add_comm (M + 1) 1]
    exact add_le_add ht.le hs.le
  refine ⟨β, forward, backward, Metric.hausdorffEDist_le_of_mem_edist ?_ ?_⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := forward s
    exact ⟨_, mem_range_self t, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal ht⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := backward t
    exact ⟨_, mem_range_self s, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hs⟩

end Geo05
