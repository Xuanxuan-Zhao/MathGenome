import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Specs.FourVolumeAnalysis.AN02.D02_06

def sliceType := ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y], (S → Y) → Prop

def BochnerIntegrableSlice {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y) : Prop := Integrable u μ

def simpleLimit_iff : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y),
    AEStronglyMeasurable u μ ↔
      (∃ f : ℕ → SimpleFunc S Y, ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x)))

def cauchyRepresentative : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y) (f : ℕ → SimpleFunc S Y)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x))),
    MeasurableSet {x | CauchySeq (fun n => f n x)} ∧
      ∃ v : S → Y, StronglyMeasurable v ∧ u =ᵐ[μ] v ∧
        (∀ x, CauchySeq (fun n => f n x) → Tendsto (fun n => f n x) atTop (𝓝 (v x))) ∧
        (∀ x, ¬ CauchySeq (fun n => f n x) → v x = 0)

def normIntegral_congr : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (v w : S → Y) (h : v =ᵐ[μ] w),
    (∫⁻ x, ‖v x‖ₑ ∂μ) = ∫⁻ x, ‖w x‖ₑ ∂μ

def integrable_iff : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y),
    Integrable u μ ↔
      (∃ f : ℕ → SimpleFunc S Y, ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x))) ∧
      ∃ v : S → Y, StronglyMeasurable v ∧ u =ᵐ[μ] v ∧ (∫⁻ x, ‖v x‖ₑ ∂μ) < ∞

def norm_bound : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y) (hu : Integrable u μ),
    ‖∫ x, u x ∂μ‖ ≤ ∫ x, ‖u x‖ ∂μ

def map_integral : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (T : Y →L[ℝ] Z) (hu : Integrable u μ),
    Integrable (fun x => T (u x)) μ ∧ (∫ x, T (u x) ∂μ) = T (∫ x, u x ∂μ)

def operator_complete : Prop :=
  ∀ {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    CompleteSpace (P →L[ℝ] Y)

def integral_apply : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (L : S → P →L[ℝ] Y) (hL : Integrable L μ) (v : P),
    (∫ x, L x ∂μ) v = ∫ x, L x v ∂μ

def dominated_convergence : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : S → Y) (f : ℕ → S → Y) (b : S → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (f n) μ) (hb : Integrable b μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ b x)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x))),
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ))

end Specs.FourVolumeAnalysis.AN02.D02_06
