import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CollapseExpansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits.CollapseSpec

open ShiftSpec CollapseTransformSpec

noncomputable section

def zeroLaw : ProcessLaw ℂ :=
  ⟨Measure.dirac (fun _ : ℤ => (0 : ℂ)), Measure.dirac.isProbabilityMeasure⟩

abbrev zeroLawType := type_of% zeroLaw

def arctanIntegral : Prop :=
  ∀ x : ℝ, IntegrableOn (fun s : ℝ => Real.exp (-s) * Real.sin (s * x) / s) (Set.Ioi 0) ∧
    (∫ s : ℝ in Set.Ioi 0, Real.exp (-s) * Real.sin (s * x) / s) = Real.arctan x

def multiplicativeCollapse : Prop :=
  ∀ (f : Positive → ℂ), f 1 = 1 → IsMultiplicative f →
    ∀ (W : ℝ → ℝ), IsCollapseWeight W →
      ∀ (N : ℕ → Positive), Tendsto (fun j => (N j : ℕ)) atTop atTop →
        (IsOrdinaryShiftLimitAlong f N zeroLaw ↔
          Tendsto (fun j => collapseTest f W (N j)) atTop (𝓝 0))

/-- The finite Euler product from the geometric factors at nonzero primes. -/
def geometricTransform (f : Positive → ℂ) (W : ℝ → ℝ) (N : Positive) (s : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ,
    collapseWeightMellin W (1 + (v : ℂ) * Complex.I) *
      ((N : ℕ) : ℂ) ^ ((v : ℂ) * Complex.I) *
      ∏ p ∈ (Finset.Icc 1 N).filter (fun (p : Positive) => Nat.Prime (p : ℕ) ∧ f p ≠ 0),
        (1 - CollapseExpansionSpec.livePhase s (f p) *
          ((p : ℕ) : ℂ) ^ (-(1 + (v : ℂ) * Complex.I)))⁻¹

abbrev geometricTransformType := type_of% geometricTransform

def completelyMultiplicativeCollapse : Prop :=
  ∀ (f : Positive → ℂ), f 1 = 1 → IsCompletelyMultiplicative f →
    ∀ (W : ℝ → ℝ), IsCollapseWeight W →
      ∀ (N : ℕ → Positive), Tendsto (fun j => (N j : ℕ)) atTop atTop →
        (IsOrdinaryShiftLimitAlong f N zeroLaw ↔
          Tendsto (fun j => geometricTransform f W (N j) 0 / 2 + (1 / (Real.pi : ℂ)) *
            ((∫ s : ℝ in Set.Ioi (0 : ℝ),
              Real.exp (-s) * (geometricTransform f W (N j) s).im / s : ℝ) : ℂ)) atTop (𝓝 0))

def identicallyZeroCollapse : Prop :=
  IsFullShiftLimit (extend (fun _ : Positive => (0 : ℂ))) zeroLaw

/-- The nonzero-prime part of the paper's radial summability condition. -/
def radialSummable (f : Positive → ℂ) : Prop :=
  Summable fun p : {p : Positive // Nat.Prime (p : ℕ) ∧ f p ≠ 0} =>
    min 1 (Real.log ‖f p.1‖ ^ 2) / ((p.1 : ℕ) : ℝ)

abbrev radialSummableType := type_of% radialSummable

def reciprocalExample : Prop :=
  IsCompletelyMultiplicative (fun n : Positive => ((n : ℕ) : ℂ)⁻¹) ∧
  ¬ radialSummable (fun n : Positive => ((n : ℕ) : ℂ)⁻¹) ∧
  IsFullShiftLimit (extend (fun n : Positive => ((n : ℕ) : ℂ)⁻¹)) zeroLaw

def naturalExample : Prop :=
  IsCompletelyMultiplicative (fun n : Positive => ((n : ℕ) : ℂ)) ∧
  ¬ radialSummable (fun n : Positive => ((n : ℕ) : ℂ)) ∧
  ∀ (N : ℕ → Positive) (μ : ProcessLaw ℂ),
    ¬ IsOrdinaryShiftLimitAlong (fun n => ((n : ℕ) : ℂ)) N μ

end
end ComplexShiftLimits.CollapseSpec
