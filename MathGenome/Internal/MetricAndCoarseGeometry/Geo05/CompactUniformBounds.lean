import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Approximation
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.CompactUniformBounds
import Mathlib.Tactic.Linarith

open scoped NNReal

namespace Geo05

private theorem diam_le_of_approximation {A B : Type*} [MetricSpace A] [MetricSpace B]
    [CompactSpace B] {δ : ℝ≥0} {f : A → B} (hf : IsApproximation δ f) :
    Metric.diam (Set.univ : Set A) ≤ Metric.diam (Set.univ : Set B) + (δ : ℝ) := by
  apply Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg δ.coe_nonneg)
  intro x _ x' _
  have hDistortion := (abs_le.mp (distortion_le_iff.mp hf.1 x x')).1
  have hTarget := Metric.dist_le_diam_of_mem
    (isCompact_univ (X := B)).isBounded (Set.mem_univ (f x)) (Set.mem_univ (f x'))
  linarith

private theorem hasNet_of_approximation {A B : Type*} [MetricSpace A] [MetricSpace B]
    {δ ε : ℝ≥0} {f : A → B} (hf : IsApproximation δ f)
    {k : ℕ} (hNet : HasNet δ (Set.univ : Set B) k)
    (hRadius : 3 * (δ : ℝ) ≤ (ε : ℝ)) :
    HasNet ε (Set.univ : Set A) k := by
  classical
  obtain ⟨N, ⟨_, hCover⟩, hCard⟩ := hNet
  have hDense := isDenseWithin_range_iff.mp hf.2
  choose g hg using fun y => hDense y (Set.mem_univ y)
  refine ⟨g '' N, ⟨Set.subset_univ _, isDenseWithin_iff.mpr ?_⟩,
    (Set.encard_image_le g N).trans hCard⟩
  intro x _
  obtain ⟨y, hy, hxy⟩ := isDenseWithin_iff.mp hCover (f x) (Set.mem_univ (f x))
  refine ⟨g y, Set.mem_image_of_mem g hy, ?_⟩
  have hPair := (abs_le.mp (distortion_le_iff.mp hf.1 x (g y))).1
  have hTriangle : dist (f x) (f (g y)) ≤ dist (f x) y + dist (f (g y)) y := by
    simpa only [dist_comm y (f (g y))] using dist_triangle (f x) y (f (g y))
  linarith [hg y]

theorem compactUniformBounds : Specs.Geo05.compactUniformBounds := by
  classical
  intro J X _ _ _ hSubseq
  constructor
  · by_contra h
    push Not at h
    choose s hs using fun n : ℕ => h (n : ℝ)
    obtain ⟨φ, hφ, B, _, _, _, hConv⟩ := hSubseq s
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hConv 1 zero_lt_one)
    obtain ⟨k, hk⟩ := exists_nat_gt (Metric.diam (Set.univ : Set B) + 1)
    let n := max N k
    obtain ⟨f, hf⟩ := hN n (le_max_left N k)
    have hLe : k ≤ φ n := (le_max_right N k).trans (hφ.id_le n)
    have hK : (k : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr hLe
    have hUpper := diam_le_of_approximation hf
    simp only [NNReal.coe_one] at hUpper
    exact (not_lt_of_ge hUpper) ((hk.trans_le hK).trans (hs (φ n)))
  · intro ε hε
    by_contra h
    push Not at h
    choose s hs using h
    obtain ⟨φ, hφ, B, _, _, _, hConv⟩ := hSubseq s
    let δ : ℝ≥0 := ε / 4
    have hδ : 0 < δ := div_pos hε (by norm_num)
    obtain ⟨N, _, hFinite, hCover⟩ :=
      Metric.exists_finite_isCover_of_isCompact hδ.ne' (isCompact_univ (X := B))
    let k := N.ncard
    have hNet : HasNet δ (Set.univ : Set B) k :=
      ⟨N, ⟨Set.subset_univ _, hCover⟩, hFinite.cast_ncard_eq.ge⟩
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hConv δ hδ)
    let n := max m k
    obtain ⟨f, hf⟩ := hm n (le_max_left m k)
    have hRadius : 3 * (δ : ℝ) ≤ (ε : ℝ) := by
      change 3 * ((ε / 4 : ℝ≥0) : ℝ) ≤ (ε : ℝ)
      push_cast
      linarith [ε.coe_nonneg]
    have hLe : k ≤ φ n := (le_max_right m k).trans (hφ.id_le n)
    obtain ⟨S, hS, hCard⟩ := hasNet_of_approximation hf hNet hRadius
    exact hs (φ n) ⟨S, hS, hCard.trans (Nat.cast_le.mpr hLe)⟩

end Geo05
