import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M135
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MGrid
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M132
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Lebesgue
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.M135
open Specs.YeChenExp.M132
open Specs.YeChenExp.MGrid
open Specs.YeChenExp.MHorizontal (HorizontalChart)
open Specs.YeChenExp.MHorizontalLift (StretchData endpoint)
open private measurable_orbitLogModulus measurable_priorLogMax from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MGrid

local notation "area" => Specs.YeChenExp.Base.planeArea
local notation "Gap" => Specs.YeChenExp.MGaps.recordGap
local notation "IsLebesguePoint" => Specs.YeChenExp.Field.IsLebesguePoint

private theorem stretch_row {c : Specs.YeChenExp.Exp.Parameter} {E : Set ℂ} {N : ℝ}
    (P : ∀ x : E, HorizontalChart c x) (D : StretchData c N)
    (hD : D.A = E) (hchart : ∀ x : D.A, D.chart x = P ⟨x, hD ▸ x.property⟩)
    (hmult : ∀ y : ℂ, ({x ∈ D.A | endpoint D x = y} : Set ℂ).encard ≤ 2) :
    StretchHypotheses (fun _ => P) N 2 (fun _ => E) := by
  subst E
  have hP : D.chart = P := funext hchart
  subst P
  refine ⟨D.one_lt, fun _ => D.countable_labels, fun _ => D.measurable_fiber,
    fun _ => D.measurable_A, fun _ => Subset.rfl, fun _ => D.radius,
    (ae_restrict_mem₀ D.measurable_A).mono fun _ hx => Eventually.of_forall fun _ => hx, ?_⟩
  · intro i y
    have he : {x : ℂ | ∃ hx : x ∈ D.A, (D.chart ⟨x, hx⟩).P (-(N : ℂ)) = y} =
        {x ∈ D.A | endpoint D x = y} := by
      ext x
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨hx, by simpa [endpoint, hx] using h⟩
      · rintro ⟨hx, h⟩
        exact ⟨hx, by simpa [endpoint, hx] using h⟩
    rw [he]
    exact hmult y

private theorem null_of_unbounded_gaps
    (c : Specs.YeChenExp.Exp.Parameter) (μ : ℂ → ℂ) (E : Set ℂ) (R : ℝ)
    (hc : ¬ Specs.YeChenExp.Exp.Hyperbolic c)
    (hinv : Specs.YeChenExp.Field.InvariantLineFieldOn
      (Specs.YeChenExp.Exp.f c) (Specs.YeChenExp.Julia.J c) μ)
    (hE : NullMeasurableSet E area)
    (hsub : E ⊆ Specs.YeChenExp.Julia.J c ∩ Specs.YeChenExp.Base.disk 0 R)
    (hLeb : ∀ x : E, IsLebesguePoint μ x) (hunit : ∀ x : E, ‖μ x‖ = 1)
    (hgap : ∀ x ∈ E, x ≠ 0 ∧ ∀ q : ℝ, ∃ j : ℕ, 0 < j ∧ q < Gap c j x) :
    area E = 0 := by
  obtain ⟨G, hG, hS, hstretch⟩ := grid_stretch c E hc hE hgap
  apply horizontal_stretch_null c R μ E 2
  intro L
  let N := max L 2 + 1
  have hN : 2 < N := (le_max_right L 2).trans_lt (lt_add_one _)
  obtain ⟨_, _, M₀, hM₀⟩ := hstretch N hN
  -- Start beyond the stretch threshold so every index uses the full set E.
  let M (i : ℕ) : GridSize := ⟨max 3 M₀ + i, by omega⟩
  let P : Charts c E := fun i => G (M i)
  have hrow (i : ℕ) : StretchHypotheses (fun _ => P i) N 2 (fun _ => E) := by
    obtain ⟨D, hD, hchart, _, hmult⟩ := hM₀ (M i) (by dsimp [M]; omega)
    exact stretch_row (P i) D hD hchart fun y => (hmult y).2
  have hlarge (k : ℕ) : ∀ᶠ i in atTop, k ≤ (M i).val := by
    filter_upwards [eventually_ge_atTop k] with i hi
    dsimp [M]
    omega
  refine ⟨N, (le_max_left L 2).trans_lt (lt_add_one _), P, fun _ => E,
    ⟨hinv, hE, hsub, hLeb, hunit, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    apply tendsto_atBot.2
    intro b
    obtain ⟨k, hk⟩ := exists_nat_gt (-b - Real.log ‖(c : ℂ)‖)
    filter_upwards [hlarge k] with i hi
    obtain ⟨_, _, _, _, _, _, _, _, _, hheight⟩ := hG (M i) x
    have hki : (k : ℝ) ≤ ((M i).val : ℝ) := by exact_mod_cast hi
    change (G (M i) x).h ≤ b
    linarith
  · intro x
    apply tendsto_atTop.2
    intro b
    obtain ⟨k, hk⟩ := exists_nat_gt b
    filter_upwards [hlarge k] with i hi
    obtain ⟨_, _, _, _, _, _, _, _, hdepth, _⟩ := hG (M i) x
    have hki : (k : ℝ) ≤ ((M i).val : ℝ) := by exact_mod_cast hi
    have hmi : (3 : ℝ) ≤ ((M i).val : ℝ) := by exact_mod_cast (M i).property
    have hp : 0 ≤ ((M i).val : ℝ) * (((M i).val : ℝ) - 3) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hmi)
    change b ≤ (G (M i) x).B
    nlinarith
  · intro x
    apply ENNReal.tendsto_nhds_top
    intro k
    obtain ⟨k₀, hk₀⟩ := hS (k : ℝ)
    filter_upwards [hlarge k₀] with i hi
    simpa only [ENNReal.ofReal_natCast] using hk₀ (M i) hi x
  · exact ⟨by linarith, fun i => (hrow i).countable_labels i,
      fun i => (hrow i).measurable_fiber i, fun _ => hE, fun _ => Subset.rfl,
      fun i => (hrow i).radius i, (hrow 0).eventually_mem,
      fun i => (hrow i).multiplicity i⟩

theorem record_gaps_bounded_ae : record_gaps_bounded_ae_type := by
  intro c μ hc hinv
  obtain ⟨hμ, S, hSJ, hS, _, hnorm⟩ := hinv.1
  have hμloc : LocallyIntegrable μ area := by
    apply (locallyIntegrable_const (μ := area) (1 : ℝ)).mono hμ.aestronglyMeasurable
    filter_upwards [hnorm] with x hx
    change ‖μ x‖ = S.indicator (fun _ => (1 : ℝ)) x at hx
    rw [hx]
    by_cases h : x ∈ S <;> simp [h]
  have hLeb : ∀ᵐ x ∂area, IsLebesguePoint μ x := by
    filter_upwards [ae_lebesgue_point μ hμloc] with x hx
    refine ⟨⟨1, zero_lt_one, ?_⟩, hx⟩
    exact (hμloc.integrableOn_isCompact (isCompact_closedBall x 1)).mono_set
      Metric.ball_subset_closedBall
  -- Natural thresholds make the unboundedness condition a countable set operation.
  let bad : Set ℂ :=
    S ∩ ({0}ᶜ ∩ ⋂ k : ℕ, ⋃ j : ℕ, ⋃ (_ : 0 < j), {x | (k : ℝ) < Gap c j x})
  have hbad : NullMeasurableSet bad area := by
    refine hS.inter ((measurableSet_singleton (0 : ℂ)).compl.nullMeasurableSet.inter ?_)
    apply MeasurableSet.nullMeasurableSet
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ =>
        measurableSet_lt measurable_const
          ((measurable_orbitLogModulus c j).sub (measurable_priorLogMax c j))
  have hzero : area bad = 0 := by
    by_contra hz
    have hmarks : ∀ᵐ x ∂(Measure.restrict area bad), IsLebesguePoint μ x ∧ ‖μ x‖ = 1 := by
      filter_upwards [ae_restrict_of_ae hLeb, ae_restrict_of_ae hnorm, ae_restrict_mem₀ hbad]
        with x hx hn hb
      exact ⟨hx, hn.trans (indicator_of_mem hb.1 _)⟩
    obtain ⟨E, hEb, hEc, hEbounded, hEpos, hEmarks⟩ :=
      exists_positive_compact_subset bad _ hbad (pos_iff_ne_zero.mpr hz) hmarks
    obtain ⟨R, hR⟩ := hEbounded.subset_ball (0 : ℂ)
    have hEgaps : ∀ x ∈ E, x ≠ 0 ∧ ∀ q : ℝ, ∃ j : ℕ, 0 < j ∧ q < Gap c j x := by
      intro x hx
      have hb := (hEb hx).2
      refine ⟨by simpa using hb.1, ?_⟩
      intro q
      obtain ⟨k, hk⟩ := exists_nat_gt q
      have h := mem_iInter.mp hb.2 k
      simp only [mem_iUnion, mem_ofPred_eq] at h
      obtain ⟨j, hj, hkj⟩ := h
      exact ⟨j, hj, hk.trans hkj⟩
    have hnull := null_of_unbounded_gaps c μ E R hc hinv
      hEc.measurableSet.nullMeasurableSet (fun x hx => ⟨hSJ (hEb hx).1, hR hx⟩)
      (fun x => (hEmarks x x.property).1) (fun x => (hEmarks x x.property).2) hEgaps
    exact (ne_of_gt hEpos) hnull
  have havoid : ∀ᵐ x ∂area, x ∉ bad := by
    rw [ae_iff]
    simpa using hzero
  filter_upwards [hnorm, havoid] with x hn hx
  intro hx0 hxunit
  have hxS : x ∈ S := by
    by_contra hs
    change ‖μ x‖ = S.indicator (fun _ => (1 : ℝ)) x at hn
    rw [indicator_of_notMem hs, hxunit] at hn
    exact one_ne_zero hn
  by_contra! h
  apply hx
  refine ⟨hxS, by simpa using hx0, mem_iInter.mpr fun k => ?_⟩
  obtain ⟨j, hj, hkj⟩ := h (k : ℝ)
  exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hkj⟩⟩

end YeChenExp
