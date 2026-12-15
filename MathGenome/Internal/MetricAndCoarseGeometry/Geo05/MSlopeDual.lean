import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCheeger
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MSlopeDual

open Filter
open scoped ENNReal Topology

namespace Geo05

private theorem derivative_apply_eq_sum (D : E →L[ℝ] ℝ) (v : E) :
    D v = ∑ i, D (Pi.single i 1) * v i := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [mul_comm]

private theorem slope_remainder (F : PlaneNorm) {g : E → ℝ}
    {D : E →L[ℝ] ℝ} {x : E} (hD : HasFDerivAt g D x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ v : E, F.1 v < ρ →
      abs (|g (x + v) - g x| - |D v|) ≤ ε * F.1 v := by
  obtain ⟨c, _, hc, _, hF⟩ := planeNorm_comparison_max F
  have herr := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hD)
    (mul_pos hε hc)
  obtain ⟨δ, hδ, hδerr⟩ := Metric.eventually_nhds_iff.mp herr
  refine ⟨c * δ, mul_pos hc hδ, fun v hv => ?_⟩
  have hvδ : dist v 0 < δ := by
    rw [dist_zero_right]
    exact (mul_lt_mul_iff_right₀ hc).mp ((hF v).1.trans_lt hv)
  calc
    abs (|g (x + v) - g x| - |D v|) ≤ |g (x + v) - g x - D v| :=
      abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ (ε * c) * ‖v‖ := by simpa only [Real.norm_eq_abs] using hδerr hvδ
    _ = ε * (c * ‖v‖) := mul_assoc _ _ _
    _ ≤ ε * F.1 v := mul_le_mul_of_nonneg_left (hF v).1 hε.le

/-- The punctured-neighborhood slope equals the dual norm of the derivative
of the lift to the coordinate plane. -/
theorem lip_eq_dualNorm_of_dist (F : PlaneNorm) (m : MetricSpace (Flat F))
    (hm : m.toDist.dist = flatDist F) (f : @RealLipschitz (Flat F) m)
    (x : E) (D : E →L[ℝ] ℝ)
    (hD : HasFDerivAt (fun y => f.1 (torusEquiv F (proj y))) D x) :
    @lip (Flat F) m f.1 (torusEquiv F (proj x)) =
      ENNReal.ofReal (dualNorm F (fun i => D (Pi.single i 1))) := by
  let : MetricSpace (Flat F) := m
  let : Dist (Flat F) := m.toDist
  let P : E → Flat F := fun y => torusEquiv F (proj y)
  let a : E := fun i => D (Pi.single i 1)
  let A : ℝ := dualNorm F a
  let q : Flat F → ℝ≥0∞ := fun p => ENNReal.ofReal (|f.1 p - f.1 (P x)| / dist (P x) p)
  change limsup q (𝓝[≠] P x) = ENNReal.ofReal A
  have hdist (p p' : Flat F) : dist p p' = flatDist F p p' := congrFun (congrFun hm p) p'
  have hpair (v : E) : |D v| ≤ A * F.1 v := by
    rw [derivative_apply_eq_sum]
    exact dualNorm_pairing_le F a v
  have htendsUpper : Tendsto (fun ε : ℝ => ENNReal.ofReal (A + ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal A)) := by
    have hcont : Continuous (fun ε : ℝ => ENNReal.ofReal (A + ε)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
    simpa only [add_zero] using (hcont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have htendsLower : Tendsto (fun ε : ℝ => ENNReal.ofReal (A - ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal A)) := by
    have hcont : Continuous (fun ε : ℝ => ENNReal.ofReal (A - ε)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
    simpa only [sub_zero] using (hcont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply le_antisymm
  · apply ge_of_tendsto htendsUpper
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with ε hε
    obtain ⟨ρ, hρ, hrem⟩ := slope_remainder F hD hε
    refine limsup_le_of_le (by isBoundedDefault) ?_
    have hnear : ∀ᶠ p in 𝓝[≠] P x, p ∈ Metric.ball (P x) ρ :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ)
    filter_upwards [hnear, self_mem_nhdsWithin (s := {P x}ᶜ) (a := P x)] with p hp hne
    obtain ⟨y, hy, hFy⟩ := exists_flatLift F x p
    have hden : F.1 (y - x) = dist (P x) p := by
      rw [dist_comm, hdist]
      exact hFy
    have hpos : 0 < dist (P x) p := dist_pos.mpr (Ne.symm hne)
    have hyρ : F.1 (y - x) < ρ := by rwa [hden, dist_comm]
    have he := (abs_le.mp (hrem (y - x) hyρ)).2
    rw [add_sub_cancel, hy] at he
    change ENNReal.ofReal (|f.1 p - f.1 (P x)| / dist (P x) p) ≤ _
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hpos).mpr
    rw [← hden]
    have hb := hpair (y - x)
    change |f.1 p - f.1 (P x)| - |D (y - x)| ≤ ε * F.1 (y - x) at he
    linarith only [he, hb, add_mul A ε (F.1 (y - x))]
  · obtain ⟨v, hv, hmax⟩ := dualNorm_attains F a
    have hDv : |D v| = A := by
      rw [derivative_apply_eq_sum]
      exact hmax
    obtain ⟨r, hr, hsmall⟩ := flatDist_eq_of_small F
    let γ : ℝ → Flat F := fun t => P (x + t • v)
    have hscale (t : ℝ) (ht : 0 < t) : F.1 (t • v) = t := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht, hv, mul_one]
    have hγdist (t : ℝ) (ht : 0 < t) (htr : t < r) : dist (P x) (γ t) = t := by
      rw [dist_comm, hdist]
      change flatDist F (P (x + t • v)) (P x) = t
      rw [hsmall _ _ (by rwa [add_sub_cancel_left, hscale t ht]), add_sub_cancel_left, hscale t ht]
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have htlt (s : ℝ) (hs : 0 < s) : ∀ᶠ t : ℝ in 𝓝[>] 0, t < s :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)
    have hγ : Tendsto γ (𝓝[>] 0) (𝓝[≠] P x) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · apply Metric.tendsto_nhds.mpr
        intro s hs
        filter_upwards [hpos, htlt r hr, htlt s hs] with t ht htr hts
        rwa [dist_comm, hγdist t ht htr]
      · filter_upwards [hpos, htlt r hr] with t ht htr
        exact Ne.symm (dist_pos.mp ((hγdist t ht htr).symm ▸ ht))
    apply le_of_tendsto htendsLower
    filter_upwards [hpos] with ε hε
    obtain ⟨ρ, hρ, hrem⟩ := slope_remainder F hD hε
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    apply hγ.frequently
    apply Eventually.frequently
    filter_upwards [hpos, htlt r hr, htlt ρ hρ] with t ht htr htρ
    change ENNReal.ofReal (A - ε) ≤ q (γ t)
    apply ENNReal.ofReal_le_ofReal
    rw [hγdist t ht htr, le_div_iff₀ ht]
    have he := (abs_le.mp (hrem (t • v) (by rwa [hscale t ht]))).1
    rw [hscale t ht, map_smul, smul_eq_mul, abs_mul, abs_of_pos ht, hDv] at he
    change -(ε * t) ≤ |f.1 (γ t) - f.1 (P x)| - t * A at he
    linarith only [he, sub_mul A ε t, mul_comm t A]

/-- The slope formula for the canonical metric on the flat normed torus. -/
theorem lip_eq_dualNorm (F : PlaneNorm) (f : RealLipschitz (Flat F))
    (x : E) (D : E →L[ℝ] ℝ)
    (hD : HasFDerivAt (fun y => f.1 (torusEquiv F (proj y))) D x) :
    lip f.1 (torusEquiv F (proj x)) =
      ENNReal.ofReal (dualNorm F (fun i => D (Pi.single i 1))) :=
  lip_eq_dualNorm_of_dist F (flatMetric F) rfl f x D hD

end Geo05
