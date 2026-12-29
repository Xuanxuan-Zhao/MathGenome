import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTUniformTails
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
namespace A056.OT

theorem uniformTails : Spec.uniformTails := by
  unfold Spec.uniformTails
  intro X _ _ _ _ _ _ p hp o μ ν hn hm tail
  let s : X → ℝ := fun x => dist o x ^ p
  have sc : Continuous s :=
    (continuous_const.dist continuous_id).rpow_const fun _ => Or.inr (zero_le_one.trans hp)
  have sn (x : X) : 0 ≤ s x := Real.rpow_nonneg dist_nonneg _
  have si (ρ : Pp X p hp) : Integrable s (ρ.law : Measure X) :=
    (momentAtIff hp ρ.law o).mp ρ.2
  have bounded (R : ℝ) : BddAbove (Set.range (tail R)) := by
    have h := hm
    rw [← Nat.cofinite_eq_atTop] at h
    obtain ⟨C, hC⟩ := h.bddAbove_range_of_cofinite
    refine ⟨C, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (setIntegral_le_integral (si (μ j)) (Eventually.of_forall sn)).trans
      (hC ⟨j, rfl⟩)
  refine ⟨bounded, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    exact Eventually.of_forall fun R => ha.trans_le
      (le_trans (show 0 ≤ tail R 0 from integral_nonneg sn) (le_ciSup (bounded R) 0))
  intro ε hε
  let gap := fun (ρ : Pp X p hp) (A : ℝ) =>
    2 * ((∫ x, s x ∂(ρ.law : Measure X)) -
      ∫ x, min (s x) A ∂(ρ.law : Measure X))
  have small (ρ : Pp X p hp) : ∀ᶠ A in atTop, gap ρ A < ε / 2 := by
    have ht : Tendsto (fun A : ℝ => ∫ x, min (s x) A ∂(ρ.law : Measure X)) atTop
        (𝓝 (∫ x, s x ∂(ρ.law : Measure X))) := by
      refine tendsto_integral_filter_of_dominated_convergence s
        (Eventually.of_forall fun A => (sc.min continuous_const).aestronglyMeasurable)
        ?_ (si ρ) (Eventually.of_forall fun x => ?_)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
        exact Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sn x) hA)]
          exact min_le_left _ _
      · exact tendsto_const_nhds.congr' ((eventually_ge_atTop (s x)).mono
          fun A hA => (min_eq_left hA).symm)
    have hg : Tendsto (gap ρ) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using
        ((tendsto_const_nhds (x := ∫ x, s x ∂(ρ.law : Measure X))).sub ht).const_mul (2 : ℝ)
    exact hg.eventually (gt_mem_nhds (half_pos hε))
  have bound (j : ℕ) {A R : ℝ} (hR : 1 ≤ R) (hA : 2 * A ≤ R) :
      tail R j ≤ gap (μ j) A := by
    have hi := si (μ j)
    have hi' : Integrable (fun x => min (s x) A) ((μ j).law : Measure X) :=
      hi.inf (integrable_const A)
    have hs : MeasurableSet {x | R < dist o x} :=
      measurableSet_lt measurable_const (measurable_const.dist measurable_id)
    unfold tail gap
    rw [← integral_indicator hs, ← integral_sub hi hi', ← integral_const_mul]
    refine integral_mono (hi.indicator hs) ((hi.sub hi').const_mul 2) ?_
    intro x
    change Set.indicator {x | R < dist o x} s x ≤ 2 * (s x - min (s x) A)
    by_cases hx : x ∈ {x | R < dist o x}
    · rw [Set.indicator_of_mem hx]
      change R < dist o x at hx
      have h : R ≤ s x := hx.le.trans (Real.self_le_rpow_of_one_le (hR.trans hx.le) hp)
      linarith [min_le_right (s x) A]
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (min_le_left _ _))
  obtain ⟨A, hA, hν⟩ := ((eventually_ge_atTop (0 : ℝ)).and (small ν)).exists
  let f : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (s x) A, sc.min continuous_const⟩ A (by
      intro x y
      rw [Real.dist_eq, abs_le]
      change -A ≤ min (s x) A - min (s y) A ∧ min (s x) A - min (s y) A ≤ A
      constructor
      · linarith [le_min (sn x) hA, min_le_right (s y) A]
      · linarith [le_min (sn y) hA, min_le_right (s x) A])
  have hg : Tendsto (fun j => gap (μ j) A) atTop (𝓝 (gap ν A)) :=
    (hm.sub (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hn f)).const_mul 2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.eventually (gt_mem_nhds hν))
  have early : ∀ᶠ B in atTop, ∀ j ∈ Set.Iio N, gap (μ j) B < ε / 2 :=
    (eventually_all_finite (Set.finite_Iio N)).mpr fun j _ => small (μ j)
  obtain ⟨B, hB⟩ := early.exists
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * A),
    eventually_ge_atTop (2 * B)] with R hR hRA hRB
  refine lt_of_le_of_lt (ciSup_le fun j => ?_) (half_lt_self hε)
  rcases lt_or_ge j N with hj | hj
  · exact (bound j hR hRB).trans (hB j hj).le
  · exact (bound j hR hRA).trans (hN j hj).le

end A056.OT
