import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailCriteria
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleReadings
import Mathlib.Analysis.MeanInequalitiesPow

open Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.RareDivisorsSpec

noncomputable section
open Classical in
/-- Restriction of the signed tail to any set of divisor indices, including the full tail. -/
def divisorSubtail (J f : ℕ → ℂ) (S : Set ℕ) (D n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors.filter (fun d => D < d ∧ d ∈ S), J d * f (n / d)

open Classical in
/-- Sum of the absolute values of the individual terms in a divisor sub-tail. -/
def absoluteConvolutionSubtail (J f : ℕ → ℂ) (S : Set ℕ) (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => D < d ∧ d ∈ S), ‖J d * f (n / d)‖

def HasPrefixMomentBound (α : ℝ) (N : ℕ → ℕ) (f : ℕ → ℕ → ℂ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ j x : ℕ, 1 ≤ x → (x : ℝ) ≤ A * N j →
      (∑ n ∈ Finset.Icc 1 x, ‖f j n‖ ^ α) ≤ C * x

def affineSubtail (a c d : ℕ+) (b : ℤ) (J f : ℕ → ℂ) (S : Set ℕ) (D n : ℕ) : ℂ :=
  ScaleReadingsSpec.signedScaleReading 0 c d (divisorSubtail J f S D)
    ((a : ℕ) * (n : ℤ) + b)

abbrev divisorSubtailType := type_of% @divisorSubtail
abbrev absoluteConvolutionSubtailType := type_of% @absoluteConvolutionSubtail
abbrev HasPrefixMomentBoundType := type_of% @HasPrefixMomentBound
abbrev affineSubtailType := type_of% @affineSubtail

def divisorSubtail_univStatement : Prop :=
  ∀ (J f : ℕ → ℂ) (D n : ℕ),
    divisorSubtail J f Set.univ D n = TailCriteriaSpec.truncationError J f D n

def affineSubtail_univStatement : Prop :=
  ∀ (a c d : ℕ+) (b : ℤ) (default : ℂ) (J f : ℕ → ℂ) (D n : ℕ),
    let z : ℤ := (a : ℕ) * (n : ℤ) + b
    affineSubtail a c d b J f Set.univ D n =
      ScaleReadingsSpec.signedScaleReading default c d (CoreSpec.dirichletConvolution J f) z -
        ScaleReadingsSpec.signedScaleReading default c d (TailCriteriaSpec.truncatedConvolution J f D) z

def absoluteConvolutionSubtail_momentStatement : Prop :=
  ∀ (α : ℝ) (J f : ℕ → ℂ) (S : Set ℕ) (D M : ℕ) (C : ℝ),
    0 < α → α ≤ 1 → 0 < M → 0 ≤ C →
    (∀ x : ℕ, 1 ≤ x → x ≤ M → (∑ n ∈ Finset.Icc 1 x, ‖f n‖ ^ α) ≤ C * x) →
    Summable (fun d : ℕ => ‖J d‖ ^ α / (d : ℝ)) →
    CoreSpec.prefixAverage M (fun n => absoluteConvolutionSubtail J f S D n ^ α) ≤
      C * ∑' d : ℕ, if D < d then ‖J d‖ ^ α / (d : ℝ) else 0

def absoluteConvolutionSubtail_enlargedMomentStatement : Prop :=
  ∀ (α : ℝ) (N : ℕ → ℕ) (J : ℕ → ℂ) (f : ℕ → ℕ → ℂ),
    0 < α → α ≤ 1 → (∀ j, 0 < N j) → HasPrefixMomentBound α N f →
    Summable (fun d : ℕ => ‖J d‖ ^ α / (d : ℝ)) →
    ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j D : ℕ) (S : Set ℕ),
        CoreSpec.prefixAverage ⌊A * N j⌋₊
          (fun n => absoluteConvolutionSubtail J (f j) S D n ^ α) ≤
            C * ∑' d : ℕ, if D < d then ‖J d‖ ^ α / (d : ℝ) else 0

def divisorSubtail_event_subsetStatement : Prop :=
  ∀ (J f : ℕ → ℂ) (S : Set ℕ) (D : ℕ) (ε : ℝ), 0 < ε →
    {n | ε < ‖divisorSubtail J f S D n‖} ⊆
      {n | ∃ d ∈ Function.support J, D < d ∧ d ∣ n}

def affineSubtail_rareStatement : Prop :=
  ∀ (N : ℕ → ℕ) (J : ℕ → ℂ) (f : ℕ → ℕ → ℂ)
    (S : ℕ → ℕ → Set ℕ) (a c d : ℕ+) (b : ℤ),
    CoreSpec.IsCutoffSequence N →
    Tendsto (TailCriteriaSpec.rareDivisorDelta (Function.support J)) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε →
      TailCriteriaSpec.TailEventsNegligible N
        (fun j D => {n | ε < ‖affineSubtail a c d b J (f j) (S j D) D n‖})

def affineSubtail_mixedStatement : Prop :=
  ∀ (α : ℝ) (N : ℕ → ℕ) (J₀ J₁ : ℕ → ℂ) (f : ℕ → ℕ → ℂ)
    (S : ℕ → ℕ → Set ℕ) (a c d : ℕ+) (b : ℤ),
    0 < α → α ≤ 1 → CoreSpec.IsCutoffSequence N →
    HasPrefixMomentBound α N f →
    Summable (fun d : ℕ => ‖J₀ d‖ ^ α / (d : ℝ)) →
    Tendsto (TailCriteriaSpec.rareDivisorDelta (Function.support J₁)) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε →
      TailCriteriaSpec.TailEventsNegligible N
        (fun j D => {n | ε < ‖affineSubtail a c d b (J₀ + J₁) (f j) (S j D) D n‖})

end
end ArithmeticShiftLaws.RareDivisorsSpec
