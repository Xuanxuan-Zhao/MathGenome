import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Definitions for the quadratic transport cost in D03.02. -/

open MeasureTheory

universe u

namespace Geo05.Specs.MCouplings

def couplingsType :=
  ∀ {X : Type u} [MeasurableSpace X],
    ProbabilityMeasure X → ProbabilityMeasure X → Set (ProbabilityMeasure (X × X))

/-- The probabilities with the prescribed first and second marginals. -/
noncomputable def couplingsValue : couplingsType.{u} :=
  fun {X} [MeasurableSpace X] μ ν => {π | π.map Prod.fst = μ ∧ π.map Prod.snd = ν}

def transportCostType :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    ProbabilityMeasure (X × X) → ℝ

/-- The squared-distance integral is finite on the compact Borel base. -/
noncomputable def transportCostValue : transportCostType.{u} :=
  fun {X} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] π =>
    ∫ z : X × X, dist z.1 z.2 ^ (2 : ℕ) ∂π.toMeasure

def optimalCostType :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    ProbabilityMeasure X → ProbabilityMeasure X → ℝ

/-- The infimum of costs over the feasible endpoint couplings. -/
noncomputable def optimalCostValue : optimalCostType.{u} :=
  fun {X} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] μ ν =>
    sInf (transportCostValue '' couplingsValue μ ν)

def w2Type :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    ProbabilityMeasure X → ProbabilityMeasure X → ℝ

noncomputable def w2Value : w2Type.{u} :=
  fun {X} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] μ ν =>
    Real.sqrt (optimalCostValue μ ν)

def isOptimalCouplingType :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    ProbabilityMeasure X → ProbabilityMeasure X → ProbabilityMeasure (X × X) → Prop

noncomputable def isOptimalCouplingValue : isOptimalCouplingType.{u} :=
  fun {X} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] μ ν π =>
    π ∈ couplingsValue μ ν ∧ transportCostValue π = optimalCostValue μ ν

/-- A type copy whose metric can be attached independently of the narrow topology
on `ProbabilityMeasure X`. -/
structure WassersteinLaw (X : Type u) [MeasurableSpace X] where
  law : ProbabilityMeasure X

def wassersteinSpaceType := ∀ (X : Type u) [MeasurableSpace X], Type u

def wassersteinSpaceValue : wassersteinSpaceType.{u} := WassersteinLaw

def wassersteinEquivType :=
  ∀ (X : Type u) [MeasurableSpace X], wassersteinSpaceValue X ≃ ProbabilityMeasure X

def wassersteinEquivValue : wassersteinEquivType.{u} :=
  fun _ _ =>
    { toFun := WassersteinLaw.law
      invFun := WassersteinLaw.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }

end Geo05.Specs.MCouplings
