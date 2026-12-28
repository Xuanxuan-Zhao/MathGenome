import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.NormalizedBall
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel

namespace FourVolumeAnalysis.AN02

open Metric

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : X ≃L[ℝ] Y} {F : X → Y} {a : X} {r q : ℝ}

theorem NormalizedOn.closedBallCover (h : NormalizedOn A F (closedBall a r) q)
    (hr : 0 < r) (y : Y) (hy : normalizedDist A y (F a) ≤ (1 - q) * r) :
    ∃ x ∈ closedBall a r, F x = y := by
  let T := fun x => x + A.symm (y - F x)
  have ha : a ∈ closedBall a r := mem_closedBall_self hr.le
  have hT (x : X) (hx : x ∈ closedBall a r) (z : X) (hz : z ∈ closedBall a r) :
      dist (T x) (T z) ≤ q * dist x z := by
    have he : T x - T z = -(A.symm (F x - F z) - (x - z)) := by
      simp only [T, map_sub]
      abel
    rw [dist_eq_norm, he, norm_neg, dist_eq_norm]
    exact h.2.2 x hx z hz
  have hm : Set.MapsTo T (closedBall a r) (closedBall a r) := by
    intro x hx
    apply mem_closedBall.mpr
    have hcenter : dist (T a) a = normalizedDist A y (F a) := by
      rw [dist_eq_norm]
      simp only [T, add_sub_cancel_left, normalizedDist]
    calc
      dist (T x) a ≤ dist (T x) (T a) + dist (T a) a := dist_triangle _ _ _
      _ ≤ q * r + (1 - q) * r := add_le_add
        ((hT x hx a ha).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) h.1))
        (hcenter.le.trans hy)
      _ = r := by rw [sub_mul, one_mul, add_sub_cancel]
  have hc : ContractingWith ⟨q, h.1⟩ (hm.restrict T _ _) := by
    refine ⟨?_, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    · exact h.2.1
    · intro x z
      exact hT x x.property z z.property
  obtain ⟨x, hx, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hc ha (edist_ne_top _ _)
  refine ⟨x, hx, ?_⟩
  change x + A.symm (y - F x) = x at hfix
  have hz : A.symm (y - F x) = 0 := add_left_cancel (hfix.trans (add_zero x).symm)
  exact (sub_eq_zero.mp (A.symm.injective (hz.trans (map_zero A.symm).symm))).symm

theorem NormalizedOn.openBallCover (h : NormalizedOn A F (closedBall a r) q)
    (hr : 0 < r) (y : Y) (hy : normalizedDist A y (F a) < (1 - q) * r) :
    ∃ x ∈ ball a r, F x = y := by
  obtain ⟨x, hx, hxy⟩ := h.closedBallCover hr y hy.le
  have hl := (h.bounds x hx a (mem_closedBall_self hr.le)).1
  rw [hxy] at hl
  refine ⟨x, mem_ball.mpr ?_, hxy⟩
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_left (hl.trans_lt hy) (sub_nonneg.mpr h.2.1.le)

end FourVolumeAnalysis.AN02
