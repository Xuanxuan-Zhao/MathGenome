import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MeasureLimit
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}

omit [BorelSpace X] in
theorem mem_probability_support (μ : ProbabilityMeasure X) (x : X) :
    x ∈ (μ : Measure X).support ↔ ∀ V ∈ 𝓝 x, 0 < (μ : Measure X) V :=
  Measure.mem_support_iff_forall x

theorem weak_limit_open_le_liminf (h : Tendsto μs l (𝓝 μ)) (G : Set X) (hG : IsOpen G) :
    (μ : Measure X) G ≤ l.liminf (fun i => (μs i : Measure X) G) :=
  ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG

theorem weak_limit_closed_limsup_le (h : Tendsto μs l (𝓝 μ)) (F : Set X) (hF : IsClosed F) :
    l.limsup (fun i => (μs i : Measure X) F) ≤ (μ : Measure X) F :=
  ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF

theorem weak_limit_continuity_set (h : Tendsto μs l (𝓝 μ)) (A : Set X)
    (hA : (μ : Measure X) (frontier A) = 0) :
    Tendsto (fun i => (μs i : Measure X) A) l (𝓝 ((μ : Measure X) A)) :=
  ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hA

variable [CompactSpace X]

theorem weak_ultralimit_existsUnique (U : Ultrafilter ι) (μs : ι → ProbabilityMeasure X) :
    ∃! μ, Tendsto μs U.toFilter (𝓝 μ) :=
  ultralimit_existsUnique U μs

theorem weak_subsequence (μs : ℕ → ProbabilityMeasure X) :
    ∃ (μ : ProbabilityMeasure X) (k : ℕ → ℕ), StrictMono k ∧ Tendsto (μs ∘ k) atTop (𝓝 μ) :=
  CompactSpace.tendsto_subseq μs

theorem probability_support (μ : ProbabilityMeasure X) :
    let S := (μ : Measure X).support
    IsClosed S ∧ IsCompact S ∧ S.Nonempty ∧ (μ : Measure X) S = 1 := by
  dsimp only
  refine ⟨Measure.isClosed_support, Measure.isClosed_support.isCompact,
    Measure.nonempty_support (NeZero.ne _), ?_⟩
  exact (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).1
    Measure.measure_compl_support

theorem weak_limit_support_concentration (h : Tendsto μs l (𝓝 μ)) (G : Set X)
    (hG : IsOpen G) (hS : (μ : Measure X).support ⊆ G) :
    Tendsto (fun i => (μs i : Measure X) G) l (𝓝 1) := by
  have hnull : (μ : Measure X) Gᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hS) Measure.measure_compl_support
  have hmass : (μ : Measure X) G = 1 := (prob_compl_eq_zero_iff hG.measurableSet).1 hnull
  have hfrontier : frontier G ⊆ Gᶜ := by
    rw [frontier, hG.interior_eq]
    exact sdiff_subset_compl _ _
  simpa only [hmass] using weak_limit_continuity_set h G (measure_mono_null hfrontier hnull)

section Lift

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
/-- Use finitely many target balls and choose a preimage of each center.
On overlaps, a piecewise definition chooses one center measurably. -/
private theorem exists_finite_range_approximate_section [Nonempty X] {f : X → Y}
    (hf : Function.Surjective f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Y → X, Measurable g ∧ (range g).Finite ∧ ∀ y, dist (f (g y)) y < ε := by
  classical
  choose preimage hpreimage using hf
  obtain ⟨s, -, hs, hcover⟩ := (isCompact_univ (X := Y)).finite_cover_balls hε
  have build (t : Finset Y) :
      ∃ g : Y → X, Measurable g ∧ (range g).Finite ∧
        ∀ y ∈ ⋃ z ∈ t, Metric.ball z ε, dist (f (g y)) y < ε := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => Classical.choice ‹Nonempty X›, measurable_const, ?_, by simp⟩
      exact (finite_singleton _).subset range_const_subset
    | insert z t _ ih =>
      obtain ⟨g, hg, hgfin, hgt⟩ := ih
      refine ⟨(Metric.ball z ε).piecewise (fun _ => preimage z) g,
        measurable_const.piecewise Metric.isOpen_ball.measurableSet hg, ?_, ?_⟩
      · apply ((finite_singleton (preimage z)).union hgfin).subset
        rintro _ ⟨y, rfl⟩
        by_cases hy : y ∈ Metric.ball z ε
        · exact Or.inl (by simp [piecewise_eq_of_mem _ _ _ hy])
        · exact Or.inr ⟨y, (piecewise_eq_of_notMem _ _ _ hy).symm⟩
      · intro y hy
        have hmem : y ∈ Metric.ball z ε ∨ y ∈ ⋃ b ∈ t, Metric.ball b ε := by
          simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] using hy
        by_cases hz : y ∈ Metric.ball z ε
        · rw [piecewise_eq_of_mem _ _ _ hz, hpreimage, dist_comm]
          exact hz
        · rw [piecewise_eq_of_notMem _ _ _ hz]
          exact hgt y (hmem.resolve_left hz)
  obtain ⟨g, hg, hfinite, hdist⟩ := build hs.toFinset
  exact ⟨g, hg, hfinite, fun y => hdist y (by simpa using hcover (mem_univ y))⟩

theorem probability_lift (f : X → Y) (hf : Continuous f) (hsurj : Function.Surjective f)
    (ν : ProbabilityMeasure Y) : ∃ μ : ProbabilityMeasure X, μ.map f = ν := by
  have : Nonempty Y := ν.nonempty
  have : Nonempty X := hsurj.nonempty
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  choose g hg _ hdist using fun n => exists_finite_range_approximate_section hsurj (hε n)
  let μs (n : ℕ) : ProbabilityMeasure X := ν.map (g n)
  have hmap (n : ℕ) : (μs n).map f = ν.map (f ∘ g n) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [μs, ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hf.measurable (hg n)
  have hweak : Tendsto (fun n => (μs n).map f) atTop (𝓝 ν) := by
    simp only [hmap]
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro a
    have integral_push (n : ℕ) :
        (∫ y, a y ∂(ν.map (f ∘ g n) : Measure Y)) =
          ∫ y, a (f (g n y)) ∂(ν : Measure Y) :=
      integral_map ((hf.measurable.comp (hg n)).aemeasurable)
        a.continuous.measurable.aestronglyMeasurable
    simp_rw [integral_push]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖a‖) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact (a.continuous.measurable.comp (hf.measurable.comp (hg n))).aestronglyMeasurable
    · exact fun _ => Eventually.of_forall fun _ => a.norm_coe_le_norm _
    · apply Eventually.of_forall
      intro y
      apply a.continuous.continuousAt.tendsto.comp
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεlim
        (fun _ => dist_nonneg) (fun n => (hdist n y).le)
  obtain ⟨μ, k, hk, hμ⟩ := weak_subsequence μs
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (μs ∘ k) μ hμ hf
  exact ⟨μ, tendsto_nhds_unique hpush (hweak.comp hk.tendsto_atTop)⟩

end Lift
end YeChenExp
