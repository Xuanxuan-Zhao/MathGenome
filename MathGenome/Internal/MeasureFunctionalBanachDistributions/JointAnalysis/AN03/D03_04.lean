import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Radon
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UrysohnsLemma

open Set MeasureTheory Filter
open scoped ENNReal Topology CompactlySupported
universe u
namespace JointAnalysis.AN03.D03_04

local instance {S : Type u} [TopologicalSpace S] : MeasurableSpace S := borel S
local instance {S : Type u} [TopologicalSpace S] : BorelSpace S := ⟨rfl⟩

private lemma tail_bound {S : Type u} [TopologicalSpace S]
    (ρ : Measure S) [IsFiniteMeasure ρ] (h : BoundedContinuousFunction S ℝ)
    (g : C_c(S, ℝ)) (hg : ∀ x, g x ≤ 1) :
    dist (∫ x, h x ∂ρ) (∫ x, h x * g x ∂ρ) ≤
      ‖h‖ * (ρ.real univ - ∫ x, g x ∂ρ) := by
  have ig : Integrable g ρ := g.toBoundedContinuousFunction.integrable ρ
  have ip : Integrable (fun x => h x * g x) ρ :=
    (h.continuous.mul g.continuous).integrable_of_hasCompactSupport
      (g.hasCompactSupport.mul_left (f := ⇑h))
  have it := (integrable_const (μ := ρ) (1 : ℝ)).sub ig
  rw [dist_eq_norm, ← integral_sub (h.integrable ρ) ip]
  calc
    _ ≤ ∫ x, ‖h‖ * (1 - g x) ∂ρ := by
      apply norm_integral_le_of_norm_le (it.const_mul ‖h‖)
      apply Eventually.of_forall
      intro x
      change ‖h x - h x * g x‖ ≤ ‖h‖ * (1 - g x)
      rw [← mul_one_sub, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hg x))]
      exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm x) (sub_nonneg.mpr (hg x))
    _ = _ := by
      rw [integral_const_mul, integral_sub (integrable_const _) ig, integral_const,
        smul_eq_mul, mul_one]

theorem vague_mass_iff :
  ∀ {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    (ν : ℕ → Measure S) (μ : Measure S) [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ],
    (∀ n, D11.Ch18.isRadon (ν n)) → D11.Ch18.isRadon μ →
    ((∀ h : BoundedContinuousFunction S ℝ,
      Tendsto (fun n => ∫ x, h x ∂ν n) atTop (𝓝 (∫ x, h x ∂μ))) ↔
     (∀ g : C_c(S, ℝ), Tendsto (fun n => ∫ x, g x ∂ν n) atTop (𝓝 (∫ x, g x ∂μ))) ∧
     Tendsto (fun n => ν n univ) atTop (𝓝 (μ univ))) := by
  intro S _ _ _ ν μ _ _ _ hμ
  have mass := ENNReal.tendsto_toReal_iff (fi := atTop) (f := fun n => ν n univ)
    (fun n => measure_ne_top _ _) (measure_ne_top μ univ)
  constructor
  · intro hw
    refine ⟨fun g => hw g.toBoundedContinuousFunction, mass.mp ?_⟩
    simpa [measureReal_def] using hw (1 : BoundedContinuousFunction S ℝ)
  rintro ⟨hv, hm⟩ h
  have : Measure.Regular μ := (D11.Ch18.isRadon_iff_regular μ).mp hμ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (2 * ‖h‖ + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K, -, hK, hk⟩ := MeasurableSet.univ.exists_isCompact_lt_add
    (measure_ne_top μ univ) (ENNReal.ofReal_pos.mpr hd).ne'
  obtain ⟨φ, hone, hc, -, hg⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hK isOpen_univ (subset_univ K)
  let g : C_c(S, ℝ) := ⟨φ, hc⟩
  let p : C_c(S, ℝ) := ⟨⟨fun x => h x * g x, h.continuous.mul g.continuous⟩,
    g.hasCompactSupport.mul_left (f := ⇑h)⟩
  have hkg : μ.real K ≤ ∫ x, g x ∂μ := by
    rw [← integral_indicator_one hK.measurableSet]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet)
      (g.toBoundedContinuousFunction.integrable μ) ?_
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (hone hx).ge
    · rw [indicator_of_notMem hx]
      exact (hg x).1
  have hk' := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).mpr hk
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hd.le] at hk'
  let t := fun ρ : Measure S => ‖h‖ * (ρ.real univ - ∫ x, g x ∂ρ)
  have ht : t μ + 0 + t μ < ε := by
    change μ.real univ < μ.real K + δ at hk'
    have he : δ * (2 * ‖h‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
    unfold t
    nlinarith [mul_le_mul_of_nonneg_left (show μ.real univ - (∫ x, g x ∂μ) ≤ δ by
      linarith) (norm_nonneg h)]
  have tt : Tendsto (fun n => t (ν n)) atTop (𝓝 (t μ)) :=
    ((mass.mpr hm).sub (hv g)).const_mul _
  have tp := (hv p).dist (tendsto_const_nhds (x := ∫ x, p x ∂μ))
  rw [dist_self] at tp
  filter_upwards [((tt.add tp).add_const (t μ)).eventually (gt_mem_nhds ht)] with n hn
  have hg1 : ∀ x, g x ≤ 1 := fun x => (hg x).2
  refine lt_of_le_of_lt ((dist_triangle4 _ (∫ x, p x ∂ν n) (∫ x, p x ∂μ) _).trans
    (add_le_add (add_le_add (tail_bound (ν n) h g hg1) le_rfl) ?_)) hn
  rw [dist_comm]
  exact tail_bound μ h g hg1

end JointAnalysis.AN03.D03_04
