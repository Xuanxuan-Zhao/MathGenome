import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrdinaryClassical

open Filter
open scoped Topology

namespace ShiftLimits.Classical.OrdinarySpec

open OrdinaryV89
open OrdinaryV89.OrdinaryClassicalSpec (AllSix ProductConclusion)

universe u

/-- Both classical sign functions satisfy (D), (U), (C), (O), (M), and (E). -/
def classicalConditions : Prop :=
  AllSix.{u} liouville ∧ AllSix.{u} moebius

/-- A summable prime distance to a fixed negative character twist suffices. -/
def nearNegativeConditions : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (β : ℝ),
      Summable (fun p : ℕ => if p.Prime then
        (1 + (b p * star (characterTwist ψ β p)).re) / (p : ℝ) else 0) →
      AllSix.{u} b

/-- The nonnegative radial prime defects have divergent sum. -/
def radialDefectConditions : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    (¬ Summable (fun p : ℕ => if p.Prime then (1 - ‖b p‖) / (p : ℝ) else 0)) →
      AllSix.{u} b

/-- The classical affine product has weighted prefix cancellation and satisfies (M). -/
def affinePowers : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (L : Fin k → AffineForm)
    (f : Fin k → ArithmeticSequence) (e : Fin k → ℕ),
    Function.Injective (fun i => (L i).ratio) →
    (∀ i, f i = liouville ∨ f i = moebius) →
    (∀ i, 0 < e i) → (∃ i, Odd (e i)) →
    ProductConclusion.{u} (fun n => affineProduct L (fun i m => f i m ^ e i) (n : ℤ))

/-- The same conclusions hold with a classical odd power in any designated slot. -/
def mixedAffinePowers : Prop :=
  ∀ (k : ℕ) (L : Fin k → AffineForm) (g : Fin k → ArithmeticSequence)
    (j : Fin k) (f : ArithmeticSequence) (e : ℕ),
    Function.Injective (fun i => (L i).ratio) →
    (f = liouville ∨ f = moebius) → 0 < e → Odd e →
    g j = (fun n => f n ^ e) →
    (∀ i, i ≠ j → OneBounded (g i)) →
    (∀ i, i ≠ j → Multiplicative (g i)) →
    ProductConclusion.{u} (fun n => affineProduct L g (n : ℤ))

/-- Weighted prefix cancellation is uniform over all initial points. -/
def uniformSarnak : Prop :=
  ∀ (b : ArithmeticSequence), (b = liouville ∨ b = moebius) →
    ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
      (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
      ∀ (f : C(Y, ℂ)) (a : ArithmeticSequence), BoundedPeriodic a →
        Tendsto (fun N : ℕ => ⨆ y : Y,
          ‖orbitAverage T (fun n => a n * b n) f y N‖) atTop (𝓝 0)

end ShiftLimits.Classical.OrdinarySpec
