import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MBorelNet
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCloseLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MRealizationToMaps
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.TietzeExtension

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Geo05

universe u

/-- A compact measured realization gives Borel approximations to its limit. -/
theorem measuredApproximationMaps_of_commonMeasuredRealization
    {Xₙ : ℕ → Type u} {X : Type u}
    [∀ n, MetricSpace (Xₙ n)] [∀ n, CompactSpace (Xₙ n)]
    [∀ n, MeasurableSpace (Xₙ n)] [∀ n, BorelSpace (Xₙ n)]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {mₙ : (n : ℕ) → ProbabilityMeasure (Xₙ n)} {m : ProbabilityMeasure X}
    (h : HasCommonMeasuredRealization mₙ m) : HasMeasuredApproximationMaps mₙ m := by
  classical
  obtain ⟨Z, _, _, _, _, iₙ, i, hiₙ, hi, hHausdorff, hlaws⟩ := h
  let : Nonempty X := m.nonempty
  let : ∀ n, Nonempty (Xₙ n) := fun n => (mₙ n).nonempty
  let A := Set.range i
  have hA : IsCompact A := isCompact_range hi.continuous
  have hAne : A.Nonempty := Set.range_nonempty i
  let D (n : ℕ) := Metric.hausdorffDist (Set.range (iₙ n)) A
  have hDfin (n : ℕ) : Metric.hausdorffEDist (Set.range (iₙ n)) A ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.range_nonempty _) hAne
      (isCompact_range (hiₙ n).continuous).isBounded hA.isBounded
  have hDlt (n : ℕ) : D n < D n + 1 / ((n : ℝ) + 1) :=
    lt_add_of_pos_right _ (by positivity)
  let δ (n : ℕ) : ℝ≥0 := ⟨D n + 1 / ((n : ℝ) + 1),
    Metric.hausdorffDist_nonneg.trans (hDlt n).le⟩
  have hδpos (n : ℕ) : 0 < δ n :=
    Metric.hausdorffDist_nonneg.trans_lt (hDlt n)
  have hδreal : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 0) := by
    change Tendsto (fun n => D n + 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
    simpa only [add_zero] using hHausdorff.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ : Tendsto δ atTop (𝓝 0) := NNReal.tendsto_coe.mp (by simpa using hδreal)
  have hselector (n : ℕ) : ∃ q : Z → A, Measurable q ∧
      ∀ z, dist z (q z : Z) ≤ Metric.infDist z A + (δ n : ℝ) := by
    obtain ⟨_, _, q, _, hq, _, _, hdist⟩ := exists_borel_nearest_net hA hAne (hδpos n)
    exact ⟨q, hq, hdist⟩
  choose q hq hqdist using hselector
  let e : X ≃ₜ A := hi.isEmbedding.toHomeomorph
  let f (n : ℕ) (x : Xₙ n) : X := e.symm (q n (iₙ n x))
  have hf (n : ℕ) : Measurable (f n) :=
    e.symm.continuous.measurable.comp ((hq n).comp (hiₙ n).continuous.measurable)
  have hfq (n : ℕ) (x : Xₙ n) : i (f n x) = (q n (iₙ n x) : Z) :=
    congrArg Subtype.val (e.apply_symm_apply (q n (iₙ n x)))
  have hmove (n : ℕ) (x : Xₙ n) : dist (iₙ n x) (i (f n x)) ≤ 2 * (δ n : ℝ) := by
    rw [hfq]
    have hnear : Metric.infDist (iₙ n x) A ≤ D n :=
      Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self x) (hDfin n)
    have hbound := hqdist n (iₙ n x)
    have hstrict : D n < (δ n : ℝ) := hDlt n
    linarith
  have hdistortion (n : ℕ) : distortion (f n) ≤ ((4 * δ n : ℝ≥0) : ℝ≥0∞) := by
    apply distortion_le_iff.mpr
    intro x y
    rw [← hi.dist_eq (f n x) (f n y), ← (hiₙ n).dist_eq x y, NNReal.coe_mul]
    push_cast
    have hx := hmove n x
    have hy := hmove n y
    have h₁ := dist_triangle4 (i (f n x)) (iₙ n x) (iₙ n y) (i (f n y))
    have h₂ := dist_triangle4 (iₙ n x) (i (f n x)) (i (f n y)) (iₙ n y)
    rw [dist_comm (i (f n x)) (iₙ n x)] at h₁
    rw [dist_comm (i (f n y)) (iₙ n y)] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdense (n : ℕ) : IsDenseWithin (3 * δ n) Set.univ (Set.range (f n)) := by
    apply isDenseWithin_range_iff.mpr
    intro y _
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt'
      (Set.mem_range_self y) (hDlt n) (hDfin n)
    refine ⟨x, ?_⟩
    rw [← hi.dist_eq (f n x) y, NNReal.coe_mul]
    push_cast
    have htriangle := dist_triangle (i (f n x)) (iₙ n x) (i y)
    rw [dist_comm (i (f n x)) (iₙ n x)] at htriangle
    have hx' : dist (iₙ n x) (i y) < (δ n : ℝ) := hx
    linarith [hmove n x]
  have hmove₀ : Tendsto (fun n => 2 * (δ n : ℝ)) atTop (𝓝 0) := by
    simpa using hδreal.const_mul (2 : ℝ)
  have hZlaws : NarrowConverges (fun n => (mₙ n).map (i ∘ f n)) (m.map i) :=
    (tendsto_iff_of_close_maps mₙ iₙ (fun n => i ∘ f n) _
      (fun n => (hiₙ n).continuous.measurable)
      (fun n => hi.continuous.measurable.comp (hf n)) hmove₀ hmove (m.map i)).mp hlaws
  refine ⟨f, fun n => 3 * δ n, hf, ?_, ?_, hdense, ?_⟩
  · have h₄ : Tendsto (fun n => 4 * δ n) atTop (𝓝 0) := by
      simpa using hδ.const_mul (4 : ℝ≥0)
    have h₄' : Tendsto (fun n => ((4 * δ n : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_coe.mpr h₄
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₄'
      (fun _ => zero_le) hdistortion
  · simpa using hδ.const_mul (3 : ℝ≥0)
  · apply narrowConverges_iff_integral_tendsto.mpr
    intro g
    obtain ⟨G, hG⟩ := g.exists_extension' hi.isClosedEmbedding
    have htest := narrowConverges_iff_integral_tendsto.mp hZlaws G
    have hleft (n : ℕ) :
        (∫ z, G z ∂((mₙ n).map (i ∘ f n)).toMeasure) =
          ∫ y, g y ∂((mₙ n).map (f n)).toMeasure := by
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [integral_map ((hi.continuous.measurable.comp (hf n)).aemeasurable)
            G.continuous.aestronglyMeasurable,
        integral_map (hf n).aemeasurable g.continuous.aestronglyMeasurable]
      simpa only [Function.comp_apply] using
        congrArg (fun k : X → ℝ => ∫ x, k (f n x) ∂(mₙ n).toMeasure) hG
    have hright : (∫ z, G z ∂(m.map i).toMeasure) = ∫ y, g y ∂m.toMeasure := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hi.continuous.measurable.aemeasurable G.continuous.aestronglyMeasurable]
      exact congrArg (fun k : X → ℝ => ∫ x, k x ∂m.toMeasure) hG
    simpa only [hleft, hright] using htest

end Geo05
