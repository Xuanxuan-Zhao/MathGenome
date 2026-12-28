import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter
open scoped Topology ENNReal

namespace FourVolumeAnalysis.AN02.D02_06

def BochnerIntegrableSlice {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y) : Prop := Integrable u μ

theorem simpleLimit_iff {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y) :
    AEStronglyMeasurable u μ ↔
      (∃ f : ℕ → SimpleFunc S Y, ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x))) := by
  constructor
  · rintro ⟨v, hv, huv⟩
    refine ⟨hv.approx, ?_⟩
    filter_upwards [huv] with x hx
    rw [hx]
    exact hv.tendsto_approx x
  · rintro ⟨f, hf⟩
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (f n).stronglyMeasurable.aestronglyMeasurable) hf

theorem cauchyRepresentative {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y) (f : ℕ → SimpleFunc S Y)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    MeasurableSet {x | CauchySeq (fun n => f n x)} ∧
      ∃ v : S → Y, StronglyMeasurable v ∧ u =ᵐ[μ] v ∧
        (∀ x, CauchySeq (fun n => f n x) → Tendsto (fun n => f n x) atTop (𝓝 (v x))) ∧
        (∀ x, ¬ CauchySeq (fun n => f n x) → v x = 0) := by
  let C := {x | CauchySeq (fun n => f n x)}
  have hf : ∀ n, StronglyMeasurable (fun x => f n x) := fun n => (f n).stronglyMeasurable
  have hC : MeasurableSet C := by
    have e : C = {x | ∃ c, Tendsto (fun n => f n x) atTop (𝓝 c)} := by
      ext x
      exact ⟨cauchySeq_tendsto_of_complete, fun ⟨_, ht⟩ => ht.cauchySeq⟩
    rw [e]
    exact StronglyMeasurable.measurableSet_exists_tendsto hf
  let g := fun x => limUnder atTop (fun n => f n x)
  have hg : StronglyMeasurable g := StronglyMeasurable.limUnder hf
  refine ⟨hC, C.indicator g, hg.indicator hC, ?_, ?_, ?_⟩
  · filter_upwards [h] with x hx
    rw [Set.indicator_of_mem (show x ∈ C from hx.cauchySeq)]
    exact hx.limUnder_eq.symm
  · intro x hx
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hx
    rw [Set.indicator_of_mem (show x ∈ C from hx)]
    change Tendsto _ _ (𝓝 (limUnder atTop (fun n => f n x)))
    rw [hc.limUnder_eq]
    exact hc
  · intro x hx
    exact Set.indicator_of_notMem (show x ∉ C from hx) g

theorem normIntegral_congr {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (v w : S → Y) (h : v =ᵐ[μ] w) :
    (∫⁻ x, ‖v x‖ₑ ∂μ) = ∫⁻ x, ‖w x‖ₑ ∂μ := by
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  simp only [hx]

theorem integrable_iff {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y) :
    Integrable u μ ↔
      (∃ f : ℕ → SimpleFunc S Y, ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x))) ∧
      ∃ v : S → Y, StronglyMeasurable v ∧ u =ᵐ[μ] v ∧ (∫⁻ x, ‖v x‖ₑ ∂μ) < ∞ := by
  constructor
  · intro hu
    obtain ⟨f, hf⟩ := (simpleLimit_iff μ u).mp hu.1
    obtain ⟨_, v, hv, he, _⟩ := cauchyRepresentative μ u f hf
    refine ⟨⟨f, hf⟩, v, hv, he, ?_⟩
    rw [← normIntegral_congr μ u v he]
    exact hasFiniteIntegral_iff_enorm.mp hu.2
  · rintro ⟨hf, v, _, he, hv⟩
    refine ⟨(simpleLimit_iff μ u).mpr hf, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    rw [normIntegral_congr μ u v he]
    exact hv

theorem norm_bound {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y) (hu : Integrable u μ) :
    ‖∫ x, u x ∂μ‖ ≤ ∫ x, ‖u x‖ ∂μ := by
  exact norm_integral_le_integral_norm u

theorem map_integral {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (T : Y →L[ℝ] Z) (hu : Integrable u μ) :
    Integrable (fun x => T (u x)) μ ∧ (∫ x, T (u x) ∂μ) = T (∫ x, u x ∂μ) := by
  exact ⟨T.integrable_comp hu, T.integral_comp_comm hu⟩

theorem operator_complete {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    CompleteSpace (P →L[ℝ] Y) := by
  infer_instance

theorem integral_apply {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (L : S → P →L[ℝ] Y) (hL : Integrable L μ) (v : P) :
    (∫ x, L x ∂μ) v = ∫ x, L x v ∂μ := by
  exact ContinuousLinearMap.integral_apply hL v

theorem dominated_convergence {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y) (f : ℕ → S → Y) (b : S → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (f n) μ) (hb : Integrable b μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ b x)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
  exact tendsto_integral_of_dominated_convergence b hm hb hle h

end FourVolumeAnalysis.AN02.D02_06
