import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LogProduct
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrdinaryClassical

open Filter
open scoped Topology

namespace OrdinaryV89.LogClassicalSpec

universe v

/-- Logarithmic orthogonality to every zero-entropy system, uniformly in the
initial point and for the cutoffs `X ≥ W` as `W → ∞`. -/
def UniformLogOrbit (B : ArithmeticSequence) : Prop :=
  ∀ (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
    ∀ (f : C(Y, ℂ)) (a : ArithmeticSequence), BoundedPeriodic a →
      Tendsto (fun p : ℝ × ℝ =>
        ⨆ y : Y, ‖logAverage p.1 p.2 (fun n => B n * a n * f ((T^[n]) y))‖)
        logWindows (𝓝 0)

/-- Corollary 1.7 for a product of arity at least one. The factor satisfying
the six conditions may occupy any slot. -/
def affineStatement : Prop :=
  ∀ (k : ℕ) (L : Fin k → AffineForm) (b : Fin k → ArithmeticSequence) (j : Fin k),
    Function.Injective (fun i => (L i).ratio) →
    (∀ i, OneBounded (b i)) → (∀ i, Multiplicative (b i)) →
    OrdinaryClassicalSpec.AllSix.{v} (b j) →
    UniformLogOrbit.{v} (fun n => affineProduct L b (n : ℤ))

/-- The logarithmic version of the classical affine Chowla assertion. -/
def affinePowersStatement : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (L : Fin k → AffineForm)
    (f : Fin k → ArithmeticSequence) (e : Fin k → ℕ),
    Function.Injective (fun i => (L i).ratio) →
    (∀ i, f i = liouville ∨ f i = moebius) →
    (∀ i, 0 < e i) → (∃ i, Odd (e i)) →
    ∀ a : ArithmeticSequence, BoundedPeriodic a →
      UniformLogConvergence (fun n => a n * affineProduct L (fun i m => f i m ^ e i) (n : ℤ)) 0

/-- The logarithmic Chowla assertion with arbitrary one-bounded multiplicative
functions in the slots other than the designated odd power. -/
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

/-- The logarithmic version of uniform Sarnak for Liouville and Möbius. -/
def uniformSarnakStatement : Prop :=
  ∀ (b : ArithmeticSequence), (b = liouville ∨ b = moebius) → UniformLogOrbit.{v} b

end OrdinaryV89.LogClassicalSpec
