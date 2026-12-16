import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.MomentBound
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrbitWords
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter
open scoped BigOperators NNReal Topology

namespace ShiftLimits.Classical.ProductSpec

open OrdinaryV89

universe u

/-- The arithmetic and dynamical tests in Theorem 1.3. -/
def mixedIffProduct : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b → (E b ↔ J.{u} b)

def primeIffProduct : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b → (D b ↔ J.{u} b)

/-- Each of the six tests in Theorem 1.1 is equivalent to the product test. -/
def sixIffProduct : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    (D b ↔ J.{u} b) ∧ (U b ↔ J.{u} b) ∧ (C b ↔ J.{u} b) ∧
    (O.{u} b ↔ J.{u} b) ∧ (M.{u} b ↔ J.{u} b) ∧ (E b ↔ J.{u} b)

def mixedToProduct : Prop :=
  ∀ b : ArithmeticSequence, E b → J.{u} b

def productToMixed : Prop :=
  ∀ b : ArithmeticSequence, J.{u} b → E b

def productToPiecewise : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b → J.{u} b → M.{u} b

def productToPointwise : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b → J.{u} b → O.{u} b

/-- The opening three-factor example, with its ordinary average and its full partition test. -/
def threeShifts : Prop :=
  ∀ b f g : ArithmeticSequence,
    OneBounded b → Multiplicative b → OneBounded f → Multiplicative f →
    OneBounded g → Multiplicative g → D b →
    let B : ArithmeticSequence := fun n => b n * f (n + 1) * g (n + 2)
    (Tendsto (fun N : ℕ => prefixAverage (N : ℝ) B) atTop (𝓝 0)) ∧ M.{u} B

/-- Translating the forms of the two-site example makes the first translated form
coincide with the second of the original forms. -/
def translatedOverlap : Prop :=
  let L₀ : AffineForm := ⟨1, 0, Nat.one_pos⟩
  let L₁ : AffineForm := ⟨1, 1, Nat.one_pos⟩
  L₀.ratio ≠ L₁.ratio ∧
    ∀ n : ℤ, L₀.eval (n + 1) = n + 1 ∧ L₁.eval n = n + 1

/-- The moment estimate of Section 30 for a fixed word in one residue class. -/
def residueMoment : Prop := MomentBoundSpec.momentBoundStatement

/-- A finite sup-metric net of normalized orbit words, with centers among the words,
bounds the ordinary upper mean at the given length and moment order. -/
def normalizedOrbitCoverBound : Prop :=
  ∀ {Y : Type u} [Nonempty Y] (T : Y → Y) (a : ArithmeticSequence) (f : Y → ℂ),
    OneBounded a → (∀ y, ‖f y‖ ≤ 1) →
    ∀ {b : ArithmeticSequence} {k m r d Kₘ : ℕ} (F : MixedAffineFamily b k),
      E b → 0 < r → r ≤ m → 0 < d →
      (∀ i j, |(F.forms i).ratio - (F.forms j).ratio| < (d : ℚ)) →
      ∀ (ε : ℝ≥0) (C : Finset (BlockIndex m → ℂ)),
      let W := OrbitWordsSpec.orbitWordFamily T a f m
      let B : ArithmeticSequence := fun n => affineProduct F.forms F.factors (n : ℤ)
      (↑C : Set (BlockIndex m → ℂ)) ⊆ W → Metric.IsCover ε W (↑C : Set _) →
      C.card ≤ Kₘ →
      let bound := (ε : ℝ) + (d : ℝ) * ((Kₘ : ℝ) ^ (1 / ((2 * r : ℕ) : ℝ)) *
        Real.sqrt (2 * Real.exp 1 * (r : ℝ) / (m : ℝ)))
      (limsup (wordPrefixAverage B W) atTop ≤ bound) ∧
        (limsup (fun N : ℕ => (∑ n ∈ prefixIndices (N : ℝ),
          ⨆ y : Y, ‖wordCorrelation B n
            (fun t : BlockIndex m => a (n + t.val) * f ((T^[t.val]) y))‖) / (N : ℝ))
          atTop ≤ bound)

/-- The logarithm of the orbit-word covering number is sublinear at every fixed radius. -/
def orbitCoverGrowth : Prop := OrbitWordsSpec.orbitWordGrowthStatement.{u}

/-- The interval endpoint error on normalized data is at most two word lengths per piece. -/
def partitionEndpointBound : Prop := OrbitWordsSpec.partitionWordEstimateStatement.{u}

end ShiftLimits.Classical.ProductSpec
