import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KBusemannLimits
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HCompactPaths
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KParallelLines

/-! Construction of the prescribed lines in the splitting argument of C04.10. -/

open Filter Set unitInterval
open scoped Topology

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

/-- Along arclength joins with a convergent slope of an affine function, the
subsequential ray has that slope everywhere. -/
private theorem exists_ray_with_slope [ProperSpace X] (hgeo : Geodesic X)
    {b : X → ℝ} (hb : Continuous b)
    (haff : ∀ {x y : X} (p : GeodesicSegment x y) (t : I),
      b (p.val t) = (1 - (t : ℝ)) * b x + (t : ℝ) * b y)
    (x : X) (y : ℕ → X) (slope : ℝ)
    (hvalue : ∀ n : ℕ, b (y n) = slope * n)
    (hratio : Tendsto (fun n : ℕ => dist x (y n) / n) atTop (𝓝 1)) :
    ∃ r : GeodesicRay x, ∀ t : StoppedPathSpec.Time, b (r.val t) = b x + slope * t.val := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlength : Tendsto (fun n => dist x (y n)) atTop atTop := by
    refine (hnat.atTop_mul_pos zero_lt_one hratio).congr' ?_
    filter_upwards [hnat.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hslope : Tendsto (fun n => (b (y n) - b x) / dist x (y n)) atTop (𝓝 slope) := by
    have hinv := (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).comp hnat
    have hshift := (tendsto_const_nhds (x := b x)).mul hinv
    have hscaled := ((tendsto_const_nhds (x := slope)).sub hshift).div hratio one_ne_zero
    simp only [mul_zero, sub_zero, div_one] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [hnat.eventually_gt_atTop 0, hlength.eventually_gt_atTop 0] with n hn hd
    change (slope - b x * (n : ℝ)⁻¹) / (dist x (y n) / n) = _
    rw [hvalue]
    field_simp [hn.ne', hd.ne']
  let p (n : ℕ) : UnitSegment x (y n) := Classical.choice (hgeo x (y n))
  obtain ⟨r, φ, hφ, hconv⟩ := StoppedPath.segments_subsequence_tendsto_ray y p hlength
  refine ⟨r, fun t => ?_⟩
  have hpoint := (hconv t).tendsto_at (self_mem_Iic (a := t))
  have hlim := (hb.continuousAt (x := r.val t)).tendsto.comp hpoint
  have hlinear := (tendsto_const_nhds (x := b x)).add
    ((hslope.comp hφ.tendsto_atTop).mul_const t.val)
  refine tendsto_nhds_unique_of_eventuallyEq hlim hlinear ?_
  have hlength' := hlength.comp hφ.tendsto_atTop
  filter_upwards [hlength'.eventually_ge_atTop t.val, hlength'.eventually_gt_atTop 0] with n ht hd
  let d : ℝ := dist x (y (φ n))
  change t.val ≤ d at ht
  change 0 < d at hd
  let u : I := ⟨t.val / d, div_nonneg t.property hd.le, (div_le_one₀ hd).2 ht⟩
  have hparameter :
      SegmentSpec.arcParameter x (y (φ n)) u = StoppedPathSpec.segmentTime x (y (φ n)) t := by
    apply Subtype.ext
    change t.val / d * d = min t.val d
    rw [div_mul_cancel₀ _ hd.ne', min_eq_left ht]
  have heval : (p (φ n)).normalize.val u = StoppedPath.curve (StoppedPath.ofSegment (p (φ n))).val t :=
    congrArg (p (φ n)).val hparameter
  change b (StoppedPath.curve (StoppedPath.ofSegment (p (φ n))).val t) =
    b x + (b (y (φ n)) - b x) / d * t.val
  rw [← heval, haff]
  change (1 - t.val / d) * b x + (t.val / d) * b (y (φ n)) = _
  ring

private theorem ray_dist_origin {x : X} (r : GeodesicRay x) (t : StoppedPathSpec.Time) :
    dist (r.val t) x = t.val := by
  calc
    dist (r.val t) x = dist (r.val t) (r.val StoppedPathSpec.zeroTime) :=
      congrArg (dist (r.val t)) r.property.2.symm
    _ = dist t StoppedPathSpec.zeroTime := r.property.1.dist_eq _ _
    _ = t.val := by
      change |t.val - 0| = t.val
      rw [sub_zero, abs_of_nonneg t.property]

private theorem join_prescribed_rays {b : X → ℝ} (hb : LipschitzWith 1 b)
    (x : X) (rPlus rMinus : GeodesicRay x)
    (hPlus : ∀ t : StoppedPathSpec.Time, b (rPlus.val t) = b x + t.val)
    (hMinus : ∀ t : StoppedPathSpec.Time, b (rMinus.val t) = b x - t.val) :
    ∃ α : GeodesicLine X, PrescribedBusemannIncrease b x α := by
  let f (t : ℝ) : X :=
    if h : 0 ≤ t then rPlus.val ⟨t, h⟩ else rMinus.val ⟨-t, neg_nonneg.mpr (le_of_not_ge h)⟩
  have hf (t : ℝ) : b (f t) = b x + t := by
    by_cases ht : 0 ≤ t
    · simp only [f, dite_eq_left ht, hPlus]
    · simp only [f, dite_eq_right ht, hMinus]
      ring
  refine ⟨⟨f, isometry_iff_dist_eq.mpr ?_⟩, ?_, hf⟩
  · intro s t
    apply le_antisymm
    · by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
      · simp only [f, dite_eq_left hs, dite_eq_left ht, rPlus.property.1.dist_eq]
        rfl
      · simp only [f, dite_eq_left hs, dite_eq_right ht]
        refine (dist_triangle _ x _).trans ?_
        rw [ray_dist_origin, dist_comm x, ray_dist_origin, Real.dist_eq]
        change s + (-t) ≤ |s - t|
        simpa only [sub_eq_add_neg] using le_abs_self (s - t)
      · simp only [f, dite_eq_right hs, dite_eq_left ht]
        refine (dist_triangle _ x _).trans ?_
        rw [ray_dist_origin, dist_comm x, ray_dist_origin, Real.dist_eq]
        change -s + t ≤ |s - t|
        rw [show -s + t = -(s - t) by ring]
        exact neg_le_abs _
      · simp only [f, dite_eq_right hs, dite_eq_right ht, rMinus.property.1.dist_eq]
        change |(-s) - (-t)| ≤ |s - t|
        rw [show -s - (-t) = -(s - t) by ring, abs_neg]
    · have h := hb.dist_le_mul (f s) (f t)
      simp only [NNReal.coe_one, one_mul, hf, Real.dist_eq, add_sub_add_left_eq_sub] at h
      exact h
  · change f 0 = x
    simp only [f, dite_eq_left le_rfl]
    exact rPlus.property.2

/-- In the affine stage of C04.10, every point lies on a unit-speed line
on which the positive Busemann function increases at unit speed. -/
theorem exists_prescribed_busemann_line [ProperSpace X] (hgeo : Geodesic X)
    (γ : GeodesicLine X)
    (haff : ∀ {x y : X} (p : GeodesicSegment x y) (t : I),
      busemannPlus γ (p.val t) =
        (1 - (t : ℝ)) * busemannPlus γ x + (t : ℝ) * busemannPlus γ y)
    (x : X) : ∃ α : GeodesicLine X, PrescribedBusemannIncrease (busemannPlus γ) x α := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb := lipschitz_busemann_plus γ
  obtain ⟨rPlus, hPlus⟩ := exists_ray_with_slope hgeo hb.continuous haff x
    (fun n => γ.val n) 1 (fun n => by rw [busemann_plus_on_line, one_mul])
    ((tendsto_dist_plus_div γ x).comp hnat)
  obtain ⟨rMinus, hMinus⟩ := exists_ray_with_slope hgeo hb.continuous haff x
    (fun n => γ.val (-(n : ℝ))) (-1) (fun n => by rw [busemann_plus_on_line, neg_one_mul])
    ((tendsto_dist_minus_div γ x).comp hnat)
  apply join_prescribed_rays hb x rPlus rMinus
  · simpa only [one_mul] using hPlus
  · simpa only [neg_one_mul, sub_eq_add_neg] using hMinus

end Geo05
