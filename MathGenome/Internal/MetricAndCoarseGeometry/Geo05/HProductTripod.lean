import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HTripodFibers

/-! Quantitative implications between the tripod fiber bound and the Gromov product. -/

open Metric
open Geo05.SegmentSpec (ArcInterval arcStart arcEnd)

namespace Geo05

variable {X : Type*} [MetricSpace X]

private theorem unitSegment_endpoint_distances {o x : X} (p : UnitSegment o x)
    (r : ArcInterval o x) :
    dist o (p.val r) = (r : ℝ) ∧ dist x (p.val r) = dist o x - (r : ℝ) := by
  constructor
  · calc
      dist o (p.val r) = dist (p.val (arcStart o x)) (p.val r) :=
        congrArg (fun z => dist z (p.val r)) p.property.2.1.symm
      _ = (r : ℝ) := by
        rw [p.property.1.dist_eq]
        change |0 - (r : ℝ)| = (r : ℝ)
        rw [zero_sub, abs_neg, abs_of_nonneg r.property.1]
  · calc
      dist x (p.val r) = dist (p.val (arcEnd o x)) (p.val r) :=
        congrArg (fun z => dist z (p.val r)) p.property.2.2.symm
      _ = dist o x - (r : ℝ) :=
        (p.property.1.dist_eq _ _).trans (abs_of_nonneg (sub_nonneg.mpr r.property.2))

/-- Comparing through the middle segment transfers the same error to the Gromov product. -/
theorem productInequality_of_uniformTripodFiberBound (hG : Geodesic X) {τ : ℝ}
    (hf : UniformTripodFiberBound X τ) (o : X) : ProductInequality o τ := by
  obtain ⟨hτ, hcompare⟩ := (uniformTripodFiberBound_iff hG τ).mp hf
  refine ⟨hτ, fun x y z => ?_⟩
  obtain ⟨α⟩ := hG o x
  obtain ⟨β⟩ := hG o y
  obtain ⟨γ⟩ := hG o z
  let t := min (gromovProduct o x y) (gromovProduct o y z)
  have htxy : t ≤ gromovProduct o x y := min_le_left _ _
  have htyz : t ≤ gromovProduct o y z := min_le_right _ _
  have ht₀ : 0 ≤ t := le_min (gromovProduct_nonneg _ _ _) (gromovProduct_nonneg _ _ _)
  let tx : ArcInterval o x := ⟨t, ht₀, htxy.trans (gromovProduct_le_dist_left _ _ _)⟩
  let ty : ArcInterval o y := ⟨t, ht₀, htxy.trans (gromovProduct_le_dist_right _ _ _)⟩
  let tz : ArcInterval o z := ⟨t, ht₀, htyz.trans (gromovProduct_le_dist_right _ _ _)⟩
  have hxy := hcompare o x y α β tx ty rfl htxy
  have hyz := hcompare o y z β γ ty tz rfl htyz
  have hmiddle : dist (α.val tx) (γ.val tz) ≤ 2 * τ := by
    linarith only [dist_triangle (α.val tx) (β.val ty) (γ.val tz), hxy, hyz]
  have hx : dist x (α.val tx) = dist o x - t := (unitSegment_endpoint_distances α tx).2
  have hz : dist (γ.val tz) z = dist o z - t :=
    (dist_comm _ _).trans (unitSegment_endpoint_distances γ tz).2
  have hdist : dist x z ≤ dist o x + dist o z - 2 * t + 2 * τ := by
    linarith only [dist_triangle x (α.val tx) z, dist_triangle (α.val tx) (γ.val tz) z,
      hmiddle, hx, hz]
  change t - τ ≤ gromovProduct o x z
  rw [gromovProduct_eq]
  linarith only [hdist]

private theorem unitSegment_gromovProduct {o x : X} (p : UnitSegment o x)
    (r : ArcInterval o x) : gromovProduct o x (p.val r) = (r : ℝ) := by
  obtain ⟨hstart, hend⟩ := unitSegment_endpoint_distances p r
  rw [gromovProduct_eq, hstart, hend]
  ring

/-- Two applications of the product inequality bound the diameter of each fiber. -/
theorem uniformTripodFiberBound_of_productInequality (hG : Geodesic X) {κ : ℝ}
    (hκ : 0 ≤ κ) (hp : ∀ o : X, ProductInequality o κ) : UniformTripodFiberBound X (4 * κ) := by
  apply (uniformTripodFiberBound_iff hG (4 * κ)).mpr
  refine ⟨mul_nonneg (by norm_num) hκ, ?_⟩
  intro o x y α β t s hts htxy
  have hleft : gromovProduct o (α.val t) x = (t : ℝ) :=
    (gromovProduct_comm _ _ _).trans (unitSegment_gromovProduct α t)
  have hright : gromovProduct o y (β.val s) = (s : ℝ) := unitSegment_gromovProduct β s
  have h₁ : (t : ℝ) - κ ≤ gromovProduct o (α.val t) y := by
    have h := (hp o).2 (α.val t) x y
    rwa [hleft, min_eq_left htxy] at h
  have h₂ : (t : ℝ) - 2 * κ ≤ gromovProduct o (α.val t) (β.val s) := by
    have htmin : (t : ℝ) - κ ≤ min (gromovProduct o (α.val t) y)
        (gromovProduct o y (β.val s)) := by
      refine le_min h₁ ?_
      rw [hright, ← hts]
      exact sub_le_self _ hκ
    linarith only [htmin, (hp o).2 (α.val t) y (β.val s)]
  rw [gromovProduct_eq, (unitSegment_endpoint_distances α t).1,
    (unitSegment_endpoint_distances β s).1, ← hts] at h₂
  linarith only [h₂]

end Geo05
