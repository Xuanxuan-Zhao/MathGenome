import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators Topology
open Filter

namespace OrdinaryV89

noncomputable section

/-- An integer affine form with positive slope and signed intercept. -/
structure AffineForm where
  a : ℕ
  c : ℤ
  a_pos : 0 < a

/-- Affine evaluation on integer arguments. -/
def AffineForm.eval (L : AffineForm) (n : ℤ) : ℤ :=
  (L.a : ℤ) * n + L.c

/-- The intercept divided by the slope, used to test proportionality. -/
def AffineForm.ratio (L : AffineForm) : ℚ :=
  (L.c : ℚ) / (L.a : ℚ)

/-- The product with the paper's zero convention at nonpositive arguments. -/
def affineProduct {k : ℕ} (L : Fin k → AffineForm)
    (f : Fin k → ArithmeticSequence) : IntegerSequence :=
  fun n => ∏ i, zeroExtend (f i) ((L i).eval n)

/-- Fixed data for a mixed correlation, with the distinguished factor in slot zero. -/
structure MixedAffineFamily (b : ArithmeticSequence) (k : ℕ) where
  arity_pos : 0 < k
  forms : Fin k → AffineForm
  factors : Fin k → ArithmeticSequence
  first_factor : factors ⟨0, arity_pos⟩ = b
  oneBounded : ∀ i, OneBounded (factors i)
  multiplicative : ∀ i, Multiplicative (factors i)
  distinct_ratios : Function.Injective (fun i => (forms i).ratio)

/-- Condition (E), using the ordinary real-cutoff prefix convention. -/
def E (b : ArithmeticSequence) : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ F : MixedAffineFamily b k,
    Tendsto (fun X : ℝ => prefixAverage X (fun n => affineProduct F.forms F.factors n))
      atTop (𝓝 (0 : ℂ))

/-- The weighted ordinary prefix, summing only where all affine arguments are positive. -/
def positiveAffinePrefixAverage {k : ℕ} (X : ℝ) (L : Fin k → AffineForm)
    (f : Fin k → ArithmeticSequence) (ψ : ArithmeticSequence) : ℂ :=
  (∑ n ∈ (prefixIndices X).filter (fun n : ℕ => ∀ i, 0 < (L i).eval (n : ℤ)),
    ψ n * ∏ i, f i ((L i).eval n).toNat) / (X : ℂ)

/-- The conclusion of (Eₖ) for one fixed family, for all fixed bounded periodic weights. -/
def WeightedAffineCancellation {k : ℕ} (L : Fin k → AffineForm)
    (f : Fin k → ArithmeticSequence) : Prop :=
  ∀ ψ : ArithmeticSequence, BoundedPeriodic ψ →
    Tendsto (fun X : ℝ => positiveAffinePrefixAverage X L f ψ) atTop (𝓝 (0 : ℂ))

namespace FormsDefsSpec

def affineFormType := Type
abbrev affineFormValue := AffineForm
def evalType := AffineForm → ℤ → ℤ
def ratioType := AffineForm → ℚ
def affineProductType := ∀ {k : ℕ}, (Fin k → AffineForm) →
  (Fin k → ArithmeticSequence) → IntegerSequence
def mixedAffineFamilyType := ArithmeticSequence → ℕ → Type
abbrev mixedAffineFamilyValue := MixedAffineFamily
def eType := ArithmeticSequence → Prop
def positiveAffinePrefixAverageType := ∀ {k : ℕ}, ℝ → (Fin k → AffineForm) →
  (Fin k → ArithmeticSequence) → ArithmeticSequence → ℂ
def weightedAffineCancellationType := ∀ {k : ℕ}, (Fin k → AffineForm) →
  (Fin k → ArithmeticSequence) → Prop

def affineProductNonpositiveStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ArithmeticSequence)
    (n : ℤ) (i : Fin k), (L i).eval n ≤ 0 → affineProduct L f n = 0

def positiveAffinePrefixAverageEqStatement : Prop :=
  ∀ {k : ℕ} (X : ℝ) (L : Fin k → AffineForm) (f : Fin k → ArithmeticSequence)
    (ψ : ArithmeticSequence),
    positiveAffinePrefixAverage X L f ψ =
      prefixAverage X (fun n => ψ n * affineProduct L f n)

def prefixAverageTendstoIffNatStatement : Prop :=
  ∀ u : ArithmeticSequence,
    Tendsto (fun X : ℝ => prefixAverage X u) atTop (𝓝 (0 : ℂ)) ↔
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) u) atTop (𝓝 (0 : ℂ))

end FormsDefsSpec

end
end OrdinaryV89
