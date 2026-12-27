import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.UnitVolume
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.RCLike.Basic

noncomputable section
open MeasureTheory Set Function
open scoped unitInterval ENNReal
namespace Specs.JointAnalysis.AN03.DyadicIntervals
open UnitVolume
universe u

/-- Index k represents the source interval numbered k+1. -/
def JType := ℕ → Set CompletedValue
def JValue (k : ℕ) : Set CompletedValue :=
  (Subtype.val : I → ℝ) ⁻¹' Ioc ((1/2 : ℝ)^(k+1)) ((1/2 : ℝ)^k)

def measurable_J : Prop := ∀ k, MeasurableSet (JValue k)
def disjoint_J : Prop := Pairwise (Disjoint on JValue)
def volume_J : Prop := ∀ k, lebesgueVolumeValue (JValue k) =
  ENNReal.ofReal ((1/2 : ℝ)^(k+1))
def union_J : Prop := (⋃ k, JValue k) = {x : CompletedValue | 0 < (x : I).val}

def stepType := {E : Type u} → [NormedAddCommGroup E] → (ℕ → E) → CompletedValue → E
def stepValue {E : Type u} [NormedAddCommGroup E] (v : ℕ → E) (x : CompletedValue) : E :=
  ∑' k, (JValue k).indicator (fun _ => v k) x

def step_mem : Prop := ∀ {F : Type u} [NormedAddCommGroup F] (v : ℕ → F)
  {k : ℕ} {x : CompletedValue}, x ∈ JValue k → stepValue v x = v k
def step_zero : Prop := ∀ {F : Type u} [NormedAddCommGroup F] (v : ℕ → F),
  stepValue v (0 : I) = 0
def stronglyMeasurable_step : Prop := ∀ {F : Type u} [NormedAddCommGroup F] (v : ℕ → F),
  StronglyMeasurable (stepValue v)
def norm_integral : Prop := ∀ {F : Type u} [NormedAddCommGroup F] (v : ℕ → F)
  {A : Set CompletedValue}, MeasurableSet A →
  (∫⁻ x in A, ‖stepValue v x‖ₑ ∂lebesgueVolumeValue) =
    ∑' k, lebesgueVolumeValue (A ∩ JValue k) * ‖v k‖ₑ
def scalar_integral : Prop := ∀ {𝕜 : Type} [RCLike 𝕜] {F : Type u}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] (v : ℕ → F) (L : F →L[𝕜] 𝕜)
  {A : Set CompletedValue}, MeasurableSet A →
  IntegrableOn (fun x => L (stepValue v x)) A lebesgueVolumeValue →
  HasSum (fun k => (lebesgueVolumeValue (A ∩ JValue k)).toReal • L (v k))
    (∫ x in A, L (stepValue v x) ∂lebesgueVolumeValue)
end Specs.JointAnalysis.AN03.DyadicIntervals
