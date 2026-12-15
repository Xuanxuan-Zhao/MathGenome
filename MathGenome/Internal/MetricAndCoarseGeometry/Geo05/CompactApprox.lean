import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Approximation
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HalfDistortion
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.CompactApprox
import Batteries.Tactic.OpenPrivate

open Set Metric GromovHausdorff
open scoped ENNReal NNReal Topology

namespace Geo05

open private distortion_ne_top from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HalfDistortion

variable {X : Type*} {Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

/-- Selecting a match in a single correspondence gives a map with controlled distortion and image. -/
theorem exists_approximation_of_ghDist_lt {δ : ℝ} (hδ : ghDist X Y < δ) :
    ∃ f : X → Y, distortion f < ENNReal.ofReal (2 * δ) ∧
      IsDenseWithin (Real.toNNReal (2 * δ)) univ (range f) := by
  classical
  have hGH : 0 ≤ ghDist X Y := dist_nonneg
  have hr : 0 ≤ 2 * ghDist X Y := mul_nonneg zero_le_two hGH
  have hs : 0 < 2 * δ := by linarith
  obtain ⟨R, hR, hbound⟩ := exists_correspondence_distortion_le (X := X) (Y := Y)
  have hpair := (relationDistortionReal_le_iff (distortion_ne_top R) hr).1 hbound
  choose f hf using hR.1
  refine ⟨f, ?_, isDenseWithin_range_iff.2 ?_⟩
  · have hmap : distortion f ≤ ENNReal.ofReal (2 * ghDist X Y) := by
      change (⨆ x, ⨆ x', ENNReal.ofReal |dist (f x) (f x') - dist x x'|) ≤ _
      refine iSup_le fun x => iSup_le fun x' => ENNReal.ofReal_le_ofReal ?_
      rw [abs_sub_comm]
      exact hpair (x, f x) (hf x) (x', f x') (hf x')
    exact hmap.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hs).2 (by linarith))
  · intro y _
    obtain ⟨x, hxy⟩ := hR.2 y
    have hd := hpair (x, f x) (hf x) (x, y) hxy
    change |dist x x - dist (f x) y| ≤ 2 * ghDist X Y at hd
    simp only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at hd
    exact ⟨x, by
      rw [Real.coe_toNNReal _ hs.le]
      linarith⟩

/-- The graph thickened by the approximation radius is a correspondence of distortion at most 3ε. -/
theorem ghDist_le_of_approximation {ε : ℝ≥0} {f : X → Y} (hf : IsApproximation ε f) :
    ghDist X Y ≤ 3 * (ε : ℝ) / 2 := by
  let R : Set (X × Y) := {p | dist (f p.1) p.2 ≤ (ε : ℝ)}
  have hdist := distortion_le_iff.1 hf.1
  have himage := isDenseWithin_range_iff.1 hf.2
  have hR : IsCorrespondence R :=
    ⟨fun x => ⟨f x, by simp [R]⟩, fun y => himage y (mem_univ y)⟩
  have hbound : relationDistortionReal R ≤ 3 * (ε : ℝ) := by
    apply (relationDistortionReal_le_iff (distortion_ne_top R)
      (mul_nonneg (by norm_num) ε.coe_nonneg)).2
    intro p hp q hq
    change dist (f p.1) p.2 ≤ (ε : ℝ) at hp
    change dist (f q.1) q.2 ≤ (ε : ℝ) at hq
    calc
      |dist p.1 q.1 - dist p.2 q.2| ≤
          |dist p.1 q.1 - dist (f p.1) (f q.1)| +
            |dist (f p.1) (f q.1) - dist p.2 q.2| := abs_sub_le _ _ _
      _ ≤ (ε : ℝ) + (dist (f p.1) p.2 + dist (f q.1) q.2) := by
        apply add_le_add
        · rw [abs_sub_comm]
          exact hdist p.1 q.1
        · rw [← Real.dist_eq]
          exact dist_dist_dist_le _ _ _ _
      _ ≤ 3 * (ε : ℝ) := by linarith
  exact (ghDist_le_half_distortion hR).trans (div_le_div_of_nonneg_right hbound zero_le_two)

/-- Approximation convergence and compact Gromov–Hausdorff convergence are equivalent. -/
theorem compactApproxConverges_iff_gh
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    CompactApproxConverges X Y ↔ CompactGHConverges X Y := by
  unfold CompactApproxConverges Specs.Geo05.CompactApproxConverges
    CompactGHConverges Specs.Geo05.CompactGHConverges
  rw [tendsto_order]
  constructor
  · intro h
    refine ⟨fun a ha => Filter.Eventually.of_forall fun n =>
      ha.trans_le (show 0 ≤ ghDist (X n) Y from dist_nonneg), ?_⟩
    intro a ha
    let ε : ℝ≥0 := Real.toNNReal (a / 3)
    have hε : (ε : ℝ) = a / 3 := Real.coe_toNNReal _ (by linarith)
    have hεpos : (0 : ℝ) < (ε : ℝ) := by
      rw [hε]
      linarith
    filter_upwards [h ε (by exact_mod_cast hεpos)] with n hn
    obtain ⟨f, hf⟩ := hn
    have hb := ghDist_le_of_approximation hf
    rw [hε] at hb
    linarith
  · intro h ε hε
    have hεpos : 0 < (ε : ℝ) := by exact_mod_cast hε
    have hd : 0 < (ε : ℝ) / 2 := half_pos hεpos
    have htwo : 2 * ((ε : ℝ) / 2) = (ε : ℝ) := by ring
    filter_upwards [h.2 _ hd] with n hn
    obtain ⟨f, hf, hcover⟩ := exists_approximation_of_ghDist_lt hn
    rw [htwo, ENNReal.ofReal_coe_nnreal] at hf
    rw [htwo, Real.toNNReal_coe] at hcover
    exact ⟨f, hf.le, hcover⟩

/-- Bounds on distances in a matching correspondence pass to the two diameters. -/
theorem abs_diam_sub_le_two_ghDist (X : Type*) (Y : Type*) [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    |diam (univ : Set X) - diam (univ : Set Y)| ≤ 2 * ghDist X Y := by
  have hGH : 0 ≤ ghDist X Y := dist_nonneg
  obtain ⟨R, hR, hbound⟩ := exists_correspondence_distortion_le (X := X) (Y := Y)
  have hpair :=
    (relationDistortionReal_le_iff (distortion_ne_top R) (mul_nonneg zero_le_two hGH)).1 hbound
  apply abs_sub_le_iff.2
  constructor
  · apply sub_le_iff_le_add.2
    refine diam_le_of_forall_dist_le_of_nonempty univ_nonempty fun x _ x' _ => ?_
    obtain ⟨y, hy⟩ := hR.1 x
    obtain ⟨y', hy'⟩ := hR.1 x'
    have hp : |dist x x' - dist y y'| ≤ 2 * ghDist X Y := hpair _ hy _ hy'
    have hd : dist y y' ≤ diam (univ : Set Y) :=
      dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ y')
    linarith [(abs_sub_le_iff.1 hp).1]
  · apply sub_le_iff_le_add.2
    refine diam_le_of_forall_dist_le_of_nonempty univ_nonempty fun y _ y' _ => ?_
    obtain ⟨x, hx⟩ := hR.2 y
    obtain ⟨x', hx'⟩ := hR.2 y'
    have hp : |dist x x' - dist y y'| ≤ 2 * ghDist X Y := hpair _ hx _ hx'
    have hd : dist x x' ≤ diam (univ : Set X) :=
      dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ x')
    linarith [(abs_sub_le_iff.1 hp).2]

end Geo05
