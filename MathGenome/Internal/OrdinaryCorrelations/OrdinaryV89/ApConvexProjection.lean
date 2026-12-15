import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApConvexProjection
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Convex.ConvexSpace.Topology

namespace OrdinaryV89.ApConvexProjection

open Specs.OrdinaryV89.ApConvexProjection

private theorem variationalBounds {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {x y u v : E}
    (hu : RCLike.re (inner 𝕜 (x - u) (v - u)) ≤ 0)
    (hv : RCLike.re (inner 𝕜 (y - v) (u - v)) ≤ 0) :
    ‖u - v‖ ^ 2 ≤ RCLike.re (inner 𝕜 (x - y) (u - v)) ∧
      RCLike.re (inner 𝕜 (x - y) (u - v)) ≤ ‖x - y‖ * ‖u - v‖ := by
  refine ⟨?_, re_inner_le_norm _ _⟩
  have h₁ : v - u = -(u - v) := by abel
  have h₂ : x - y = (x - u) - (y - v) + (u - v) := by abel
  rw [h₁, inner_neg_right, map_neg] at hu
  rw [h₂, inner_add_left, inner_sub_left, map_add, map_sub, ← norm_sq_eq_re_inner]
  linarith

theorem hilbertProjection : hilbertProjectionStatement := by
  intro 𝕜 E _ _ _ _ K hne hclosed hconv
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
  let : Nonempty K := hne.to_subtype
  have lowerBound (x : E) : BddBelow (Set.range (fun w : K => ‖x - w‖)) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have nearestIff (x u : E) (hu : u ∈ K) :
      IsNearest K x u ↔ ‖x - u‖ = ⨅ w : K, ‖x - w‖ := by
    constructor
    · intro h
      exact le_antisymm (le_ciInf fun w => h.2 w w.2)
        (ciInf_le (lowerBound x) ⟨u, hu⟩)
    · intro h
      exact ⟨hu, fun w hw => h ▸ ciInf_le (lowerBound x) (⟨w, hw⟩ : K)⟩
  have variationalIff (x u : E) (hu : u ∈ K) :
      IsNearest K x u ↔ ∀ w ∈ K, RCLike.re (inner 𝕜 (x - u) (w - u)) ≤ 0 :=
    (nearestIff x u hu).trans (norm_eq_iInf_iff_real_inner_le_zero hconv hu)
  have existsNearest (x : E) : ∃ u, IsNearest K x u := by
    obtain ⟨u, hu, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv x
    exact ⟨u, (nearestIff x u hu).2 hmin⟩
  choose p hp using existsNearest
  have bounds (x y u v : E) (hu : IsNearest K x u) (hv : IsNearest K y v) :=
    variationalBounds ((variationalIff x u hu.1).1 hu v hv.1)
      ((variationalIff y v hv.1).1 hv u hu.1)
  have nearestEq (x u : E) : IsNearest K x u ↔ u = p x := by
    constructor
    · intro hu
      obtain ⟨hlower, hupper⟩ := bounds x x u (p x) hu (hp x)
      have h := hlower.trans hupper
      rw [sub_self x, norm_zero, zero_mul] at h
      have hn : ‖u - p x‖ = 0 := by nlinarith [norm_nonneg (u - p x)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hn)
    · rintro rfl
      exact hp x
  refine ⟨p, nearestEq, ?_, fun x y => bounds x y _ _ (hp x) (hp y), ?_⟩
  · intro x u
    rw [← nearestEq]
    constructor
    · intro h
      exact ⟨h.1, (variationalIff x u h.1).1 h⟩
    · rintro ⟨hu, h⟩
      exact (variationalIff x u hu).2 h
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h := bounds x y _ _ (hp x) (hp y)
    by_cases hz : ‖p x - p y‖ = 0
    · rw [hz]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h.1.trans h.2)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

theorem simplexProjection : simplexProjectionStatement := by
  intro ι _ _
  classical
  let weights : Convexity.ConvexSpace.AffineMap ℝ (Convexity.StdSimplex ℝ ι) (ι → ℝ) :=
    { toFun := fun w => w.weights
      isAffineMap_toFun :=
        (Convexity.IsAffineMap.linearMap (Finsupp.lcoeFun : (ι →₀ ℝ) →ₗ[ℝ] (ι → ℝ))).comp
          (Convexity.StdSimplex.isAffineMap_weights ℝ ι) }
  have hsimplex : probabilitySimplex ι = WithLp.ofLp ⁻¹' Set.range weights := by
    change probabilitySimplex ι =
      WithLp.ofLp ⁻¹' Set.range (fun w : Convexity.StdSimplex ℝ ι => (w.weights : ι → ℝ))
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    ext x
    simp only [probabilitySimplex, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_iInter]
  rw [hsimplex]
  apply hilbertProjection ℝ (EuclideanSpace ℝ ι)
  · let w := Convexity.StdSimplex.single (R := ℝ) (Classical.arbitrary ι)
    exact ⟨WithLp.toLp 2 (weights w), w, rfl⟩
  · exact (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ ι).isClosed_range.preimage
      (PiLp.continuous_ofLp 2 _)
  · exact weights.convex_range.linear_preimage
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toLinearMap

private theorem discNearest (z : ℂ) :
    IsNearest (Metric.closedBall (0 : ℂ) 1) z (z / (max 1 ‖z‖ : ℝ)) := by
  have memIff (w : ℂ) : w ∈ Metric.closedBall (0 : ℂ) 1 ↔ ‖w‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hz : ‖z‖ ≤ 1
  · rw [max_eq_left hz, Complex.ofReal_one, div_one]
    exact ⟨(memIff z).2 hz, fun w _ => by simp⟩
  · have hr : 1 < ‖z‖ := lt_of_not_ge hz
    have hr0 : 0 < ‖z‖ := zero_lt_one.trans hr
    have hd : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    rw [max_eq_right hr.le]
    have hp : ‖z / (‖z‖ : ℝ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_self hr0.ne']
    refine ⟨(memIff _).2 hp.le, fun w hw => ?_⟩
    have he : z - z / (‖z‖ : ℝ) = (z / (‖z‖ : ℝ)) * ((‖z‖ : ℂ) - 1) := by
      rw [mul_sub, div_mul_cancel₀ _ hd, mul_one]
    rw [he, norm_mul, hp, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr.le)]
    have ht := norm_add_le (z - w) w
    rw [sub_add_cancel] at ht
    linarith [(memIff w).1 hw]

theorem unitDiscProjection : unitDiscProjectionStatement := by
  have hne : (Metric.closedBall (0 : ℂ) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨p, hp⟩ := hilbertProjection ℂ ℂ _ hne Metric.isClosed_closedBall (convex_closedBall _ _)
  have he : (fun z : ℂ => z / (max 1 ‖z‖ : ℝ)) = p :=
    funext fun z => (hp.1 z _).1 (discNearest z)
  unfold unitDiscProjectionStatement
  rw [he]
  exact hp

end OrdinaryV89.ApConvexProjection
