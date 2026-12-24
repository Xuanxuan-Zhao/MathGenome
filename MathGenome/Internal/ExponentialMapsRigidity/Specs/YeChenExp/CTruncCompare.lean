import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHarmonicBoundary

noncomputable section

open Set MeasureTheory Metric

namespace Specs.YeChenExp.CTruncCompare

open Base (unitDisk)
open Geometry (conformalRadius)
open CChainDef CTruncDef CHarmonicBoundary Green

abbrev chainInnerTransitionDomain_type := (ℝ → Set ℂ) → ℝ → ℝ → ℝ → Set ℂ
/-- The analytic inner image of the transition at step (h). -/
def chainInnerTransitionDomain (U : ℝ → Set ℂ) (K h t : ℝ) : Set ℂ :=
  chainTransition U K (K + h) '' ball 0 t

abbrev chainInnerTransitionMeasure_type := (ℝ → Set ℂ) → ℝ → ℝ → ℝ → ProbabilityMeasure ℂ
/-- Harmonic measure at zero, given by pushing angular measure through the transition. -/
def chainInnerTransitionMeasure (U : ℝ → Set ℂ) (K h t : ℝ) : ProbabilityMeasure ℂ :=
  riemannCircleMeasure (chainTransition U K (K + h)) t

abbrev chainTruncationStepMeasure_type := (ℝ → Set ℂ) → ℝ → ℝ → Measure ℂ
/-- The Green-weighted measure for the inner radius (e^{-h^2}). -/
def chainTruncationStepMeasure (U : ℝ → Set ℂ) (K h : ℝ) : Measure ℂ :=
  (chainInnerTransitionMeasure U K h (Real.exp (-(h ^ 2))) : Measure ℂ).withDensity
    (fun z => ENNReal.ofReal (planeGreen unitDisk 0 z / (h + h ^ 2)))

def chainInnerTransitionGeometry_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ {K h t : ℝ}, K ∈ Icc 0 (chainEndTime Ω) → 0 < h → h ≤ chainEndTime Ω - K →
      t ∈ Ioo 0 1 →
      IsChainDomain (chainInnerTransitionDomain U K h t) ∧
      closure (chainInnerTransitionDomain U K h t) ⊆ unitDisk ∧
      conformalRadius (chainInnerTransitionDomain U K h t) 0 = t * Real.exp (-h) ∧
      (chainInnerTransitionMeasure U K h t : Measure ℂ).support ⊆
        frontier (chainInnerTransitionDomain U K h t)

def chainInnerTransitionGreenMean_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ {K h t : ℝ}, K ∈ Icc 0 (chainEndTime Ω) → 0 < h → h ≤ chainEndTime Ω - K →
      t ∈ Ioo 0 1 →
      (∫ z, planeGreen unitDisk 0 z ∂(chainInnerTransitionMeasure U K h t : Measure ℂ)) =
        h - Real.log t

def chainTruncationComparison_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ {r K h t : ℝ}, 0 < r → K ∈ Icc 0 (chainEndTime Ω) → 0 < h →
      h ≤ chainEndTime Ω - K → t ∈ Ioo 0 1 →
      let d := Real.log (conformalRadius (chainTruncatedComponent U r K) 0 /
        conformalRadius (chainTruncatedComponent U r (K+h)) 0)
      let m := ∫ z, planeGreen (chainTruncatedDisk U r K) 0 z
        ∂(chainInnerTransitionMeasure U K h t : Measure ℂ)
      0 ≤ d ∧ d ≤ m ∧ m ≤ h - Real.log t

def chainTruncationLoss_step_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ {r K h : ℝ}, 0 < r → K ∈ Icc 0 (chainEndTime Ω) → 0 < h →
      h ≤ chainEndTime Ω - K →
      chainTruncationLoss U r K - chainTruncationLoss U r (K+h) ∈ Icc 0 h

def chainTruncationStepMeasure_probability_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ {K h : ℝ}, K ∈ Icc 0 (chainEndTime Ω) → 0 < h → h ≤ chainEndTime Ω - K →
      IsProbabilityMeasure (chainTruncationStepMeasure U K h)

def chainTruncationLoss_differenceQuotient_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ {r K h : ℝ}, 0 < r → K ∈ Icc 0 (chainEndTime Ω) → 0 < h →
      h ≤ chainEndTime Ω - K →
      (1+h) * (∫ z, chainFractionalGreenLoss U r K z ∂chainTruncationStepMeasure U K h) - h ≤
        (chainTruncationLoss U r K - chainTruncationLoss U r (K+h)) / h

end Specs.YeChenExp.CTruncCompare
