import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
universe u v

namespace Specs.JointAnalysis.AN08.ChangeBochner

def null_inter_pos : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ ν : Measure Ω) (h : Ω → ℝ),
    Measurable h → ν = μ.withDensity (fun x => ENNReal.ofReal (h x)) →
    ∀ N : Set Ω, ν N = 0 → μ (N ∩ {x | 0 < h x}) = 0

def changeBochner : Prop :=
  ∀ {Ω : Type u} {E : Type v} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Ω → ℝ),
    (∀ x, 0 ≤ h x) → Measurable h → Integrable h μ →
    ν = μ.withDensity (fun x => ENNReal.ofReal (h x)) →
    ∀ f : Ω → E, Integrable f ν →
      Integrable (fun x => h x • f x) μ ∧
      (∀ x, h x = 0 → h x • f x = 0) ∧
      (∫ x, ‖h x • f x‖ ∂μ) = (∫ x, ‖f x‖ ∂ν) ∧
      ∀ A : Set Ω, MeasurableSet A →
        (∫ x in A, h x • f x ∂μ) = ∫ x in A, f x ∂ν

end Specs.JointAnalysis.AN08.ChangeBochner
