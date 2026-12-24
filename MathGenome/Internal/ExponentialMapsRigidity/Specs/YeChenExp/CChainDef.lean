import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Specs.YeChenExp.CChainDef

open Base (T unitDisk)
open Geometry (conformalRadius green normalizedRiemannPair)

abbrev IsChainDomain_type := Set ℂ → Prop

/-- A proper simply connected plane domain containing the common mark zero. -/
def IsChainDomain : IsChainDomain_type :=
  fun U => IsOpen U ∧ IsSimplyConnected U ∧ U ≠ univ ∧ 0 ∈ U

abbrev IsFiniteDomainChain_type := ∀ {n : ℕ}, (Fin (n + 1) → Set ℂ) → Prop

def IsFiniteDomainChain : IsFiniteDomainChain_type :=
  fun {_} Ω => Antitone Ω ∧ ∀ i, IsChainDomain (Ω i)

abbrev chainInitialRadius_type := ∀ {n : ℕ}, (Fin (n + 1) → Set ℂ) → ℝ

def chainInitialRadius : chainInitialRadius_type :=
  fun {_} Ω => conformalRadius (Ω 0) 0

abbrev chainTime_type := ∀ {n : ℕ}, (Fin (n + 1) → Set ℂ) → Fin (n + 1) → ℝ

def chainTime : chainTime_type :=
  fun {_} Ω i => Real.log (chainInitialRadius Ω / conformalRadius (Ω i) 0)

abbrev chainEndTime_type := ∀ {n : ℕ}, (Fin (n + 1) → Set ℂ) → ℝ

def chainEndTime : chainEndTime_type :=
  fun {n} Ω => chainTime Ω (Fin.last n)

abbrev IsChainInterpolation_type :=
  ∀ {n : ℕ}, (Fin (n + 1) → Set ℂ) → (ℝ → Set ℂ) → Prop

/-- The interpolating family is constrained on the closed parameter interval
and has to realize each domain at its specified time. -/
def IsChainInterpolation : IsChainInterpolation_type :=
  fun {_} Ω U =>
    AntitoneOn U (Icc 0 (chainEndTime Ω)) ∧
    (∀ K ∈ Icc 0 (chainEndTime Ω),
      IsChainDomain (U K) ∧ conformalRadius (U K) 0 = chainInitialRadius Ω * Real.exp (-K)) ∧
    ∀ i, U (chainTime Ω i) = Ω i

abbrev chainMap_type := (ℝ → Set ℂ) → ℝ → ℂ → ℂ

/-- The centered normalized Riemann map from the current domain to the disk. -/
def chainChart : chainMap_type :=
  fun U K => (normalizedRiemannPair (U K) 0).2

/-- The inverse of the centered normalized Riemann map on the unit disk. -/
def chainInverseChart : chainMap_type :=
  fun U K => (normalizedRiemannPair (U K) 0).1

abbrev chainTransition_type := (ℝ → Set ℂ) → ℝ → ℝ → ℂ → ℂ

/-- The transition from the disk coordinates at L to those at K, used for K ≤ L. -/
def chainTransition : chainTransition_type :=
  fun U K L => chainChart U K ∘ chainInverseChart U L

/-- The transition from the disk coordinates at K to those at zero. -/
def chainInitialTransition : chainMap_type :=
  fun U K => chainTransition U 0 K

abbrev chainPoissonKernel_type := ℂ → ℂ → ℝ

/-- The disk Poisson kernel, evaluated for an interior point and a unit-circle direction. -/
def chainPoissonKernel : chainPoissonKernel_type :=
  fun z ξ => (1 - ‖z‖ ^ 2) / ‖ξ - z‖ ^ 2

abbrev ChainDrivingKernel_type := Type

/-- A measurable family of measures on the unit circle. The driving probability
condition is IsChainDrivingProbability. -/
abbrev ChainDrivingKernel : ChainDrivingKernel_type := Kernel ℝ T

abbrev IsChainDrivingProbability_type := ChainDrivingKernel → Prop

/-- The Markov condition gives a probability measure at every time. A kernel on
a time interval can be represented on the real line by extending it constantly
outside the interval. -/
def IsChainDrivingProbability : IsChainDrivingProbability_type :=
  fun ν => IsMarkovKernel ν

abbrev chainTimeMeasure_type := ℝ → Measure ℝ

def chainTimeMeasure : chainTimeMeasure_type :=
  fun J => volume.restrict (Icc 0 J)

abbrev chainDrivingMeasure_type := ℝ → ChainDrivingKernel → Measure (ℝ × T)

/-- The driving measure dν_K(ξ) dK on the parameter interval times the circle. -/
def chainDrivingMeasure : chainDrivingMeasure_type :=
  fun J ν => (chainTimeMeasure J).compProd ν

abbrev ChainInverseLipschitz_type := (ℝ → Set ℂ) → ℝ → Prop

/-- The inverse maps are Lipschitz in time with one bound per compact subset of the disk. -/
def ChainInverseLipschitz : ChainInverseLipschitz_type :=
  fun U J => ∀ S : Set ℂ, IsCompact S → S ⊆ unitDisk →
    ∃ C : ℝ≥0, ∀ z ∈ S, LipschitzOnWith C (fun K => chainInverseChart U K z) (Icc 0 J)

abbrev ChainMarkedLipschitz_type := (ℝ → Set ℂ) → ℝ → Prop

/-- Lipschitz bounds on every closed interval on which the marked points are available. -/
def ChainMarkedLipschitz : ChainMarkedLipschitz_type :=
  fun U J => ∀ A B : ℝ, 0 ≤ A → A < B → B ≤ J → ∀ x ∈ U B,
    (∃ C : ℝ≥0, LipschitzOnWith C (fun K => Real.log (conformalRadius (U K) x)) (Icc A B)) ∧
    ∀ y ∈ U B, x ≠ y →
      ∃ C : ℝ≥0, LipschitzOnWith C (fun K => (green (U K) x y).toReal) (Icc A B)

abbrev ChainVariationFormulas_type := (ℝ → Set ℂ) → ℝ → ChainDrivingKernel → Prop

/-- The conformal-radius and Green variation identities. The quantifiers over
intervals and marks lie inside the almost-everywhere statement. -/
def ChainVariationFormulas : ChainVariationFormulas_type :=
  fun U J ν => ∀ᵐ K ∂chainTimeMeasure J,
    ∀ A B : ℝ, 0 ≤ A → A < B → B ≤ J → K ∈ Ioo A B → ∀ x ∈ U B,
      HasDerivAt (fun t => Real.log (conformalRadius (U t) x))
        (-(∫ ξ : T, (chainPoissonKernel (chainChart U K x) ξ.val) ^ 2 ∂ν K)) K ∧
      ∀ y ∈ U B, x ≠ y →
        HasDerivAt (fun t => (green (U t) x y).toReal)
          (-(∫ ξ : T,
            chainPoissonKernel (chainChart U K x) ξ.val *
              chainPoissonKernel (chainChart U K y) ξ.val ∂ν K)) K

abbrev HasChainVariation_type := (ℝ → Set ℂ) → ℝ → ChainDrivingKernel → Prop

def HasChainVariation : HasChainVariation_type :=
  fun U J ν => IsChainDrivingProbability ν ∧ ChainInverseLipschitz U J ∧
    ChainMarkedLipschitz U J ∧ ChainVariationFormulas U J ν

/-- Borel kernels in particular have measurable integrals against continuous circle tests. -/
def chainDrivingKernel_weaklyMeasurable_type : Prop :=
  ∀ (ν : ChainDrivingKernel) (f : T → ℝ), Continuous f →
    Measurable (fun K => ∫ ξ, f ξ ∂ν K)

/-- The center factor in the Green variation is one in every boundary direction. -/
def chainPoissonKernel_zero_type : Prop :=
  ∀ ξ : T, chainPoissonKernel 0 ξ.val = 1

end Specs.YeChenExp.CChainDef
