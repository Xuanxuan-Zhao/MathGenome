import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlimTripod
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HProductTripod
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HBaseProduct

/-! The equivalences between the four formulations of hyperbolicity in D01.01. -/

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

theorem fourPoint_of_uniform_productInequality {κ : ℝ} (hκ : 0 ≤ κ)
    (hp : ∀ o : X, ProductInequality o κ) : FourPoint X (2 * κ) := by
  refine ⟨mul_nonneg (by norm_num) hκ, fun a b c d => ?_⟩
  have h := (hp a).2 c b d
  have hmin : min (Metric.gromovProduct a c b) (Metric.gromovProduct a b d) ≤
      Metric.gromovProduct a c d + κ := by
    linarith only [h]
  rcases min_le_iff.mp hmin with hleft | hright
  · rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, dist_comm c b] at hleft
    linarith only [hleft, le_max_right (dist a c + dist b d) (dist a d + dist b c)]
  · rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq] at hright
    linarith only [hright, le_max_left (dist a c + dist b d) (dist a d + dist b c)]

theorem uniformTripodFiberBound_of_fourPoint (hG : Geodesic X) {C : ℝ}
    (hC : FourPoint X C) : UniformTripodFiberBound X (2 * C) := by
  have hf := uniformTripodFiberBound_of_productInequality hG
    (div_nonneg hC.1 (by norm_num)) (productInequality_of_fourPoint hC)
  have hscale : 4 * (C / 2) = 2 * C := by ring
  rwa [hscale] at hf

theorem hyperbolic_iff_exists_uniformTripodFiberBound (hG : Geodesic X) :
    Hyperbolic X ↔ ∃ τ : ℝ, UniformTripodFiberBound X τ := by
  constructor
  · rintro ⟨_, δ, hδ⟩
    exact ⟨6 * δ, uniformTripodFiberBound_of_uniformlySlim hG δ hδ⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨hG, τ, uniformlySlim_of_uniformTripodFiberBound τ hτ⟩

theorem hyperbolic_iff_exists_uniform_productInequality (hG : Geodesic X) :
    Hyperbolic X ↔ ∃ κ : ℝ, 0 ≤ κ ∧ ∀ o : X, ProductInequality o κ := by
  rw [hyperbolic_iff_exists_uniformTripodFiberBound hG]
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ, hτ.1, productInequality_of_uniformTripodFiberBound hG hτ⟩
  · rintro ⟨κ, hκ, hp⟩
    exact ⟨4 * κ, uniformTripodFiberBound_of_productInequality hG hκ hp⟩

theorem hyperbolic_iff_exists_fourPoint (hG : Geodesic X) :
    Hyperbolic X ↔ ∃ C : ℝ, FourPoint X C := by
  rw [hyperbolic_iff_exists_uniform_productInequality hG]
  constructor
  · rintro ⟨κ, hκ, hp⟩
    exact ⟨2 * κ, fourPoint_of_uniform_productInequality hκ hp⟩
  · rintro ⟨C, hC⟩
    exact ⟨C / 2, div_nonneg hC.1 (by norm_num), productInequality_of_fourPoint hC⟩

theorem hyperbolic_iff_exists_productInequality (hG : Geodesic X) (o : X) :
    Hyperbolic X ↔ ∃ κ : ℝ, ProductInequality o κ := by
  constructor
  · intro h
    obtain ⟨κ, _, hp⟩ := (hyperbolic_iff_exists_uniform_productInequality hG).mp h
    exact ⟨κ, hp o⟩
  · rintro ⟨κ, hp⟩
    exact (hyperbolic_iff_exists_fourPoint hG).mpr ⟨4 * κ, fourPoint_of_productInequality o hp⟩

end Geo05
