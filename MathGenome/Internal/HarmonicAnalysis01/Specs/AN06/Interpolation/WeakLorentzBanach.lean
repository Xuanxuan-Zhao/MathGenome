import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Rearrangement
import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The weak Lorentz norm in Proposition 8.6 of AN06. -/

open MeasureTheory Set
open scoped ENNReal

namespace AN06.Interpolation.WeakLorentzBanachSpec

set_option linter.checkUnivs false in
abbrev NormType := ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
  Measure X → ℝ → (X → E) → ℝ≥0∞

/-- The extended value of N, with exponent `1 / p - 1`.
An empty collection of test sets has supremum zero. -/
noncomputable def normValue {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (p : ℝ) (f : X → E) : ℝ≥0∞ :=
  ⨆ A : Set X, ⨆ (_ : MeasurableSet A), ⨆ (_ : 0 < μ A), ⨆ (_ : μ A < ∞),
    (μ A) ^ (1 / p - 1) * ∫⁻ x in A, ‖f x‖ₑ ∂μ

/-- Both inequalities are extended inequalities, without any finiteness hypothesis on f. -/
def Comparison : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) [SigmaFinite μ] (p : ℝ), 1 < p →
    ∀ (f : X → E), AEMeasurable (fun x => ‖f x‖) μ →
      RearrangementSpec.lorentzSizeValue μ p ∞ f ≤ normValue μ p f ∧
      normValue μ p f ≤ ENNReal.ofReal (p / (p - 1)) *
        RearrangementSpec.lorentzSizeValue μ p ∞ f

/-- The norm is on precisely the weak Lorentz a.e. classes, with inherited vector
operations and with metric induced by N on those classes. -/
def Banach : Prop :=
  ∀ {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) [SigmaFinite μ] (p : ℝ), 1 < p →
    ∃ S : Submodule 𝕜 (X →ₘ[μ] 𝕜),
      (∀ f, f ∈ S ↔ RearrangementSpec.lorentzSizeValue μ p ∞ f < ∞) ∧
      let scalar : SMul 𝕜 S := inferInstance
      ∃ G : NormedAddCommGroup S,
        G.toAddCommGroup = (inferInstance : AddCommGroup S) ∧
        letI := G
        (∃ M : NormedSpace 𝕜 S,
          M.toModule.toDistribMulAction.toMulAction.toSemigroupAction.toSMul = scalar) ∧
          (∀ f : S, ‖f‖ = (normValue μ p (f : X →ₘ[μ] 𝕜)).toReal) ∧
          CompleteSpace S

def ZeroMeasure : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (p : ℝ) (f : X → E), normValue (0 : Measure X) p f = 0

end AN06.Interpolation.WeakLorentzBanachSpec
