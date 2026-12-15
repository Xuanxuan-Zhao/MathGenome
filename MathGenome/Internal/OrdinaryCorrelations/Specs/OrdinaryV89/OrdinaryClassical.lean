import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.NearNegative
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SixConditions

open Filter
open scoped Topology

namespace OrdinaryV89.OrdinaryClassicalSpec

universe v

/-- The six assertions of the characterization, asserted simultaneously. -/
def AllSix (b : ArithmeticSequence) : Prop :=
  D b ∧ U b ∧ C b ∧ O.{v} b ∧ M.{v} b ∧ E b

/-- The two classical functions in Theorem 1.6. -/
def classicalConditionsStatement : Prop :=
  AllSix.{v} liouville ∧ AllSix.{v} moebius

/-- The near-negative condition with a fixed character and a fixed real phase. -/
def nearNegativeConditionsStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (β : ℝ),
      Summable (fun p : ℕ => if p.Prime then
        (1 + (b p * star (characterTwist ψ β p)).re) / (p : ℝ) else 0) →
      AllSix.{v} b

/-- The case of a divergent sum of radial prime defects. -/
def radialDefectConditionsStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    (¬ Summable (fun p : ℕ => if p.Prime then (1 - ‖b p‖) / (p : ℝ) else 0)) →
      AllSix.{v} b

/-- Ordinary weighted cancellation together with the full partition estimate.
The product is zero if any affine argument is nonpositive. -/
def ProductConclusion (B : ArithmeticSequence) : Prop :=
  (∀ a : ArithmeticSequence, BoundedPeriodic a →
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n => a n * B n))
      atTop (𝓝 (0 : ℂ))) ∧ M.{v} B

def affinePowersStatement : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (L : Fin k → AffineForm)
    (f : Fin k → ArithmeticSequence) (e : Fin k → ℕ),
    Function.Injective (fun i => (L i).ratio) →
    (∀ i, f i = liouville ∨ f i = moebius) →
    (∀ i, 0 < e i) → (∃ i, Odd (e i)) →
    ProductConclusion.{v} (fun n => affineProduct L (fun i m => f i m ^ e i) (n : ℤ))

def mixedAffinePowersStatement : Prop :=
  ∀ (k : ℕ) (L : Fin k → AffineForm) (g : Fin k → ArithmeticSequence)
    (j : Fin k) (f : ArithmeticSequence) (e : ℕ),
    Function.Injective (fun i => (L i).ratio) →
    (f = liouville ∨ f = moebius) → 0 < e → Odd e →
    g j = (fun n => f n ^ e) →
    (∀ i, i ≠ j → OneBounded (g i)) →
    (∀ i, i ≠ j → Multiplicative (g i)) →
    ProductConclusion.{v} (fun n => affineProduct L g (n : ℤ))

/-- The supremum is over all initial points of the system, for each prefix. -/
def uniformSarnakStatement : Prop :=
  ∀ (b : ArithmeticSequence), (b = liouville ∨ b = moebius) →
    ∀ (Y : Type v) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
      (T : Y → Y), Continuous T → LocalUniformity.HasZeroOrbitBallEntropy T →
      ∀ (f : C(Y, ℂ)) (a : ArithmeticSequence), BoundedPeriodic a →
        Tendsto (fun N : ℕ => ⨆ y : Y,
          ‖orbitAverage T (fun n => a n * b n) f y N‖) atTop (𝓝 0)

end OrdinaryV89.OrdinaryClassicalSpec
