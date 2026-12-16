import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LogClassical
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PartialLog

open Filter OrdinaryV89
open scoped Topology

namespace ShiftLimits.Classical.LogarithmicSpec

universe u v

/-- Corollary 7.2 for fixed mixed affine products. The slot `j` supplies
both positive arity and the factor satisfying the six tests. -/
def affineStatement : Prop :=
  ∀ (k : ℕ) (L : Fin k → AffineForm) (b : Fin k → ArithmeticSequence) (j : Fin k),
    Function.Injective (fun i => (L i).ratio) →
    (∀ i, OneBounded (b i)) → (∀ i, Multiplicative (b i)) →
    OrdinaryClassicalSpec.AllSix.{v} (b j) →
    ∀ (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
      (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
      ∀ (f : C(Y, ℂ)) (a : ArithmeticSequence), BoundedPeriodic a →
        Tendsto (fun p : ℝ × ℝ => ⨆ y : Y, ‖logAverage p.1 p.2
          (fun n => affineProduct L b (n : ℤ) * a n * f ((T^[n]) y))‖)
          logWindows (𝓝 0)

/-- Logarithmic Chowla with arbitrary positive powers and at least one odd power. -/
def affinePowersStatement : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (L : Fin k → AffineForm)
    (f : Fin k → ArithmeticSequence) (e : Fin k → ℕ),
    Function.Injective (fun i => (L i).ratio) →
    (∀ i, f i = liouville ∨ f i = moebius) →
    (∀ i, 0 < e i) → (∃ i, Odd (e i)) →
    ∀ a : ArithmeticSequence, BoundedPeriodic a →
      UniformLogConvergence
        (fun n => a n * affineProduct L (fun i m => f i m ^ e i) (n : ℤ)) 0

/-- All factors except a chosen classical odd power may be replaced by
arbitrary fixed one-bounded multiplicative functions. -/
def mixedAffinePowersStatement : Prop :=
  ∀ (k : ℕ) (L : Fin k → AffineForm) (g : Fin k → ArithmeticSequence)
    (j : Fin k) (f : ArithmeticSequence) (e : ℕ),
    Function.Injective (fun i => (L i).ratio) →
    (f = liouville ∨ f = moebius) → 0 < e → Odd e →
    g j = (fun n => f n ^ e) →
    (∀ i, i ≠ j → OneBounded (g i)) →
    (∀ i, i ≠ j → Multiplicative (g i)) →
    ∀ a : ArithmeticSequence, BoundedPeriodic a →
      UniformLogConvergence (fun n => a n * affineProduct L g (n : ℤ)) 0

/-- Logarithmic Sarnak for either classical function with a fixed bounded periodic weight. -/
def uniformSarnakStatement : Prop :=
  ∀ (b : ArithmeticSequence), (b = liouville ∨ b = moebius) →
    LogClassicalSpec.UniformLogOrbit.{v} b

/-- Uniform partial summation for arbitrary uniformly bounded families with
a common uniform prefix limit, for both lower endpoint conventions. -/
def uniformLogLimitOfPrefixStatement : Prop :=
  ∀ {ι : Type u} (a : ι → ArithmeticSequence) (L : ℂ) (M : ℝ), 0 ≤ M →
    (∀ i n, 0 < n → ‖a i n‖ ≤ M) →
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ i, ‖prefixAverage (N : ℝ) (a i) - L‖ < ε) →
    ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℝ, 2 ≤ W₀ ∧
      ∀ X W : ℝ, W₀ ≤ W → W ≤ X → ∀ i,
        ‖logAverage X W (a i) - L‖ < ε ∧
          ‖LocalUniformity.logAverage X W (a i) - L‖ < ε

/-- Including the lower endpoint changes the normalized mean by at most
the uniform bound on the sequence divided by `log W`. -/
def endpointBoundStatement : Prop :=
  ∀ (X W : ℝ) (a : ArithmeticSequence) (C : ℝ),
    0 ≤ C → (∀ n : ℕ, 0 < n → ‖a n‖ ≤ C) → 1 < W →
    ‖LocalUniformity.logAverage X W a - logAverage X W a‖ ≤ C / Real.log W

end ShiftLimits.Classical.LogarithmicSpec
