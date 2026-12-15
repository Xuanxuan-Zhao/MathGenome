import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Pointed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

open Filter
open scoped NNReal Topology

namespace Geo05

universe u v

theorem IsPointedApproximation.restrict {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {o : X} {p : Y} {S R : ℝ} {δ ε : ℝ≥0}
    {f : Metric.closedBall o S → Y} (hf : IsPointedApproximation o p S δ f)
    (hRS : R ≤ S) (hR : 0 < R) (hε : 0 < ε) (hεR : (ε : ℝ) < R)
    (hmargin : 2 * (δ : ℝ) ≤ (ε : ℝ)) :
    IsPointedApproximation o p R ε
      (fun x => f ⟨x.val, Metric.closedBall_subset_closedBall hRS x.property⟩) := by
  let incl : Metric.closedBall o R → Metric.closedBall o S :=
    fun x => ⟨x.val, Metric.closedBall_subset_closedBall hRS x.property⟩
  have hδε : (δ : ℝ) ≤ (ε : ℝ) := by linarith [δ.coe_nonneg]
  change IsPointedApproximation o p R ε (f ∘ incl)
  refine ⟨hR, hε, hεR, hf.map_basepoint, ?_, ?_⟩
  · apply distortion_le_iff.mpr
    intro x x'
    exact (distortion_le_iff.mp hf.distortion_le (incl x) (incl x')).trans hδε
  · apply isDenseWithin_range_iff.mpr
    intro y hy
    have hyr : dist y p ≤ R - (ε : ℝ) := Metric.mem_closedBall.mp hy
    have hyS : y ∈ Metric.closedBall p (S - (δ : ℝ)) :=
      Metric.mem_closedBall.mpr (by linarith)
    obtain ⟨x, hxy⟩ := isDenseWithin_range_iff.mp hf.denseWithin y hyS
    let base : Metric.closedBall o S := ⟨o, Metric.mem_closedBall_self hf.radius_pos.le⟩
    have hbase : f base = p := hf.map_basepoint
    have hdist := distortion_le_iff.mp hf.distortion_le x base
    rw [hbase] at hdist
    have hx : dist (x : X) o ≤ dist (f x) p + (δ : ℝ) := by
      have h := (abs_le.mp hdist).1
      change -(δ : ℝ) ≤ dist (f x) p - dist (x : X) o at h
      linarith
    have hxR : (x : X) ∈ Metric.closedBall o R := Metric.mem_closedBall.mpr <| calc
      dist (x : X) o ≤ dist (f x) p + (δ : ℝ) := hx
      _ ≤ R := by linarith [dist_triangle (f x) y p]
    exact ⟨⟨x.val, hxR⟩, hxy.trans hδε⟩

private abbrev levelRadius (n : ℕ) : ℝ := (n : ℝ) + 2

private noncomputable abbrev levelError (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 2)

private theorem levelRadius_tendsto : Tendsto levelRadius atTop atTop := by
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)

private theorem levelError_tendsto :
    Tendsto (fun n => (levelError n : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat, levelError,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)

private theorem levelError_pos (n : ℕ) : 0 < levelError n := by
  unfold levelError
  positivity

private theorem levelError_lt (n : ℕ) : (levelError n : ℝ) < levelRadius n := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : 0 < (n : ℝ) + 2 := by linarith
  change ((1 / ((n : ℝ≥0) + 2) : ℝ≥0) : ℝ) < (n : ℝ) + 2
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat]
  exact ((div_le_iff₀ hden).2 (by linarith) : 1 / ((n : ℝ) + 2) ≤ 1).trans_lt (by linarith)

private theorem exists_diagonal_level {P : ℕ → ℕ → Prop}
    (h : ∀ n, ∀ᶠ i in atTop, P n i) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ i in atTop, P (k i) i := by
  choose N hN using fun n => eventually_atTop.mp (h n)
  let k (i : ℕ) := Nat.findGreatest (fun n => N n ≤ i) i
  refine ⟨k, tendsto_atTop.2 fun n => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (max n (N n))] with i hi
    exact Nat.le_findGreatest ((le_max_left _ _).trans hi) ((le_max_right _ _).trans hi)
  · filter_upwards [eventually_ge_atTop (N 0)] with i hi
    exact hN (k i) i (Nat.findGreatest_spec (P := fun n => N n ≤ i) (Nat.zero_le i) hi)

/-- Pointed convergence is equivalent to eventual approximations with growing
radii and vanishing positive errors. -/
theorem pointedApproxConverges_iff_exists_expanding_approximations
    {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    {o : ∀ i, X i} {p : Y} :
    PointedApproxConverges X Y o p ↔
      ∃ (R : ℕ → ℝ) (ε : ℕ → ℝ≥0),
        Tendsto R atTop atTop ∧ (∀ i, 0 < ε i) ∧
        Tendsto (fun i => (ε i : ℝ)) atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, ∃ f : Metric.closedBall (o i) (R i) → Y,
          IsPointedApproximation (o i) p (R i) (ε i) f := by
  constructor
  · intro h
    have hr (n : ℕ) : 0 < levelRadius n := by
      unfold levelRadius
      positivity
    have hlevels (n : ℕ) := h (levelRadius n) (hr n)
      (levelError n) (levelError_pos n) (levelError_lt n)
    obtain ⟨k, hk, hmaps⟩ := exists_diagonal_level hlevels
    exact ⟨levelRadius ∘ k, levelError ∘ k, levelRadius_tendsto.comp hk,
      fun i => levelError_pos (k i), levelError_tendsto.comp hk, hmaps⟩
  · rintro ⟨S, δ, hS, _, hδ, hmaps⟩ R hR ε hε hεR
    have hhalf : (0 : ℝ) < (ε : ℝ) / 2 := by
      exact half_pos (NNReal.coe_pos.mpr hε)
    filter_upwards [hS.eventually_ge_atTop R, hδ.eventually (gt_mem_nhds hhalf), hmaps]
      with i hiR hiδ hi
    obtain ⟨f, hf⟩ := hi
    have hmargin : 2 * (δ i : ℝ) ≤ (ε : ℝ) := by
      change (δ i : ℝ) < (ε : ℝ) / 2 at hiδ
      linarith
    exact ⟨_, IsPointedApproximation.restrict hf hiR hR hε hεR hmargin⟩

/-- Frequent availability at each approximation level yields one strictly
increasing subsequence that converges to the prescribed pointed space. -/
theorem exists_pointedApproxConverges_subsequence
    {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    {o : ∀ i, X i} {p : Y}
    (h : ∀ n : ℕ, ∃ᶠ i in atTop, ∃ f : Metric.closedBall (o i) ((n : ℝ) + 2) → Y,
      IsPointedApproximation (o i) p ((n : ℝ) + 2) (1 / ((n : ℝ≥0) + 2)) f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ n : ℕ, ∃ f : Metric.closedBall (o (φ n)) ((n : ℝ) + 2) → Y,
        IsPointedApproximation (o (φ n)) p ((n : ℝ) + 2) (1 / ((n : ℝ≥0) + 2)) f) ∧
      PointedApproxConverges (fun n => X (φ n)) Y (fun n => o (φ n)) p := by
  choose next hlt hmaps using fun n => frequently_atTop'.mp (h n)
  let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun n prev => next (n + 1) prev)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n => hlt (n + 1) (φ n)
  have hφmaps (n : ℕ) : ∃ f : Metric.closedBall (o (φ n)) (levelRadius n) → Y,
      IsPointedApproximation (o (φ n)) p (levelRadius n) (levelError n) f := by
    cases n with
    | zero => exact hmaps 0 0
    | succ n => exact hmaps (n + 1) (φ n)
  refine ⟨φ, hφ, hφmaps, pointedApproxConverges_iff_exists_expanding_approximations.mpr ?_⟩
  exact ⟨levelRadius, levelError, levelRadius_tendsto, levelError_pos, levelError_tendsto,
    Eventually.of_forall hφmaps⟩

end Geo05
