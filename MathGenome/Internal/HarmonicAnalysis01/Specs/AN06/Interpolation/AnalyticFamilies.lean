import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Interpolation.RieszThorin
import Mathlib.MeasureTheory.Function.LpSpace.Complete

noncomputable section

open MeasureTheory
open scoped ENNReal
open Complex.HadamardThreeLines (verticalClosedStrip verticalStrip)

universe u v

namespace AN06.Interpolation

open _root_.ExpandedFA.Interpolation (finiteSimpleSubmodule finiteSimple_memLp)
open _root_.ExpandedFA.Interpolation.RieszThorinSpec (Interpolates)

/-- Simple inputs are pointwise functions, and outputs are measurable functions
modulo a.e. equality. The family is totalized off the closed strip, where no
conditions are imposed. -/
abbrev AnalyticFamily {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) :=
  ℂ → (finiteSimpleSubmodule μ →ₗ[ℂ] (Y →ₘ[ν] ℂ))

/-- Membership and the norm bound for the action of a single operator
on the finite-support simple class. -/
def SimpleBound {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    (T : finiteSimpleSubmodule μ →ₗ[ℂ] (Y →ₘ[ν] ℂ)) (p q : ℝ≥0∞) (M : ℝ) : Prop :=
  ∀ f : finiteSimpleSubmodule μ, MemLp (T f) q ν ∧
    eLpNorm (T f) q ν ≤ ENNReal.ofReal M * eLpNorm f.val p μ

/-- The hypotheses on fixed scalar bilinear pairings. -/
def AnalyticFamily.Admissible {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} (T : AnalyticFamily μ ν) : Prop :=
  ∀ (f : finiteSimpleSubmodule μ) (g : finiteSimpleSubmodule ν),
    (∀ z ∈ verticalClosedStrip 0 1, Integrable (fun y => T z f y * g.val y) ν) ∧
    let A : ℂ → ℂ := fun z => ∫ y, T z f y * g.val y ∂ν
    ContinuousOn A (verticalClosedStrip 0 1) ∧
    DifferentiableOn ℂ A (verticalStrip 0 1) ∧
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖A z‖ ≤ C * Real.exp (B * |z.im|)

end AN06.Interpolation

namespace Specs.AN06.Interpolation

open _root_.AN06.Interpolation
open _root_.ExpandedFA.Interpolation (finiteSimpleSubmodule finiteSimple_memLp)
open _root_.ExpandedFA.Interpolation.RieszThorinSpec (Interpolates)

/-- Sharp interpolation of an analytic family on simple inputs, with its
unique continuous linear extension at finite interpolated input exponents. -/
def AnalyticFamilyInterpolation : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (p₀ p₁ q₀ q₁ p q : ℝ≥0∞)
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (θ M₀ M₁ : ℝ),
    0 < θ → θ < 1 → 0 ≤ M₀ → 0 ≤ M₁ →
    Interpolates p₀ p₁ p θ → Interpolates q₀ q₁ q θ →
    ∀ T : AnalyticFamily μ ν, T.Admissible →
      (∀ t : ℝ, SimpleBound (T ((t : ℂ) * Complex.I)) p₀ q₀ M₀) →
      (∀ t : ℝ, SimpleBound (T (1 + (t : ℂ) * Complex.I)) p₁ q₁ M₁) →
      SimpleBound (T (θ : ℂ)) p q (M₀ ^ (1 - θ) * M₁ ^ θ) ∧
      (p ≠ ∞ → ∃ S : Lp ℂ p μ →L[ℂ] Lp ℂ q ν,
        let Agrees (U : Lp ℂ p μ → Lp ℂ q ν) := ∀ f : finiteSimpleSubmodule μ,
          (U ((finiteSimple_memLp μ f p).toLp f.val) : Y →ₘ[ν] ℂ) = T (θ : ℂ) f
        Agrees S ∧ ‖S‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ ∧
          ∀ U : Lp ℂ p μ → Lp ℂ q ν, Continuous U → Agrees U → U = S)

end Specs.AN06.Interpolation
