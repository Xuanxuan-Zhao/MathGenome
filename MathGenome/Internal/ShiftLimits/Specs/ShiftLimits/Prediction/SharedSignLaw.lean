import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.Erasure
import Mathlib.Probability.Distributions.Bernoulli

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate

namespace ShiftLimits.SharedSignLawSpec

open ProcessSpec StructureSpec ErasureSpec

noncomputable section

/-- Draw a single phase and use it at every site. -/
def constantPhaseLaw (ν : ProbabilityMeasure Circle) : ProcessLaw Circle :=
  ν.map (fun v _ => v)

/-- The sign law of mean c, with mass (1+c)/2 at +1. -/
def biasedSignLaw (c : Set.Ioo (0 : ℝ) 1) : ProbabilityMeasure Circle :=
  ⟨bernoulliMeasure 1 (-1) ⟨(1 + (c : ℝ)) / 2, by
    have hc := c.property
    exact ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩, inferInstance⟩

/-- Multiply the single Haar phase by signs drawn independently at every site. -/
def sharedSignLaw (c : Set.Ioo (0 : ℝ) 1) : ProcessLaw Circle :=
  representedLaw (constantPhaseLaw circleHaar) (biasedSignLaw c)

abbrev constantPhaseLawType := type_of% @constantPhaseLaw
abbrev biasedSignLawType := type_of% @biasedSignLaw
abbrev sharedSignLawType := type_of% @sharedSignLaw

def constantPhaseStationaryStatement : Prop :=
  ∀ ν, Stationary (constantPhaseLaw ν)

def constantPhaseEntropyStatement : Prop :=
  ∀ ν, EntropySpec.processEntropy (constantPhaseLaw ν) = 0

def sharedSignStationaryStatement : Prop :=
  ∀ (c : Set.Ioo (0 : ℝ) 1), Stationary (sharedSignLaw c)

def sharedSignMarginalStatement : Prop :=
  ∀ (c : Set.Ioo (0 : ℝ) 1) i, marginal i (sharedSignLaw c) = circleHaar

def sharedSignPastAverageStatement : Prop :=
  ∀ (c : Set.Ioo (0 : ℝ) 1),
    ∀ᵐ p ∂(productRealization (constantPhaseLaw circleHaar) (biasedSignLaw c)).toMeasure,
      ∀ i : ℤ, Tendsto
        (fun n : ℕ =>
          (∑ k ∈ Finset.range n, (multiplyPaths p (i - ((k : ℤ) + 1)) : ℂ)) / (n : ℂ))
        atTop (𝓝 ((c : ℝ) * (p.1 i : ℂ)))

def sharedSignConditionalMeanStatement : Prop :=
  ∀ (c : Set.Ioo (0 : ℝ) 1),
    let Y := constantPhaseLaw circleHaar
    let ν := biasedSignLaw c
    ∀ᵐ p ∂(productRealization Y ν).toMeasure, ∀ (i : ℤ) (past : Bool),
      phaseMean Y ν past i p = (c : ℝ) * (p.1 i : ℂ)

def sharedSignPredictionNormStatement : Prop :=
  ∀ (c : Set.Ioo (0 : ℝ) 1),
    ‖MomentsSpec.fourierMoment (biasedSignLaw c) 1‖ = (c : ℝ)

def sharedSignSquaredErrorStatement : Prop :=
  ∀ (c : Set.Ioo (0 : ℝ) 1) i,
    let Y := constantPhaseLaw circleHaar
    let ν := biasedSignLaw c
    ∫ p, ‖(multiplyPaths p i : ℂ) - phaseMean Y ν true i p‖ ^ 2
      ∂(productRealization Y ν).toMeasure = 1 - (c : ℝ) ^ 2

def sharedSignMomentsStatement : Prop :=
  ∀ (c : Set.Ioo (0 : ℝ) 1),
    let μ := (sharedSignLaw c).toMeasure
    (∫ x, (x 0 : ℂ) ∂μ) = 0 ∧
    (∫ x, (x 0 : ℂ) * conj (x 1 : ℂ) ∂μ) = (c : ℝ) ^ 2 ∧
    (∫ x, (x 0 : ℂ) ^ 2 * conj ((x 1 : ℂ) ^ 2) ∂μ) = 1

def iidHaarComparisonStatement : Prop :=
  Stationary (iid circleHaar) ∧
  (∀ i, marginal i (iid circleHaar) = circleHaar) ∧
  (∀ (i : ℤ) (past : Bool),
    siteConditionalExpectation (iid circleHaar).toMeasure (observedSites past i)
      (fun x => x) i (fun z : Circle => (z : ℂ)) =ᵐ[(iid circleHaar).toMeasure] 0)

end

end ShiftLimits.SharedSignLawSpec
