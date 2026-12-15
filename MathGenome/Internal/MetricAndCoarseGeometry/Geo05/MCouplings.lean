import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings

/-! Couplings and quadratic transport for probabilities on compact metric spaces. -/

open MeasureTheory

universe u

namespace Geo05

/-- Probabilities on the square with first marginal `μ` and second marginal `ν`. -/
noncomputable def couplings {X : Type u} [MeasurableSpace X] (μ ν : ProbabilityMeasure X) :
    Set (ProbabilityMeasure (X × X)) :=
  {π | π.map Prod.fst = μ ∧ π.map Prod.snd = ν}

variable {X : Type u}

/-- The integral of the squared distance between the coordinates. -/
noncomputable def transportCost [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (π : ProbabilityMeasure (X × X)) : ℝ :=
  ∫ z : X × X, dist z.1 z.2 ^ (2 : ℕ) ∂π.toMeasure

/-- The infimum of the quadratic cost over all couplings of the two probabilities. -/
noncomputable def optimalCost [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ ν : ProbabilityMeasure X) : ℝ :=
  sInf (transportCost '' couplings μ ν)

/-- The quadratic Wasserstein distance between two laws on the compact base. -/
noncomputable def W2 [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ ν : ProbabilityMeasure X) : ℝ :=
  Real.sqrt (optimalCost μ ν)

/-- An optimal coupling has the prescribed marginals and attains the cost infimum. -/
noncomputable def IsOptimalCoupling [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ ν : ProbabilityMeasure X)
    (π : ProbabilityMeasure (X × X)) : Prop :=
  π ∈ couplings μ ν ∧ transportCost π = optimalCost μ ν

/-- A separate carrier for the Wasserstein metric on probability laws. -/
abbrev WassersteinSpace (X : Type u) [MeasurableSpace X] :=
  Specs.MCouplings.WassersteinLaw X

/-- Recover the underlying law, which carries the narrow topology in Mathlib. -/
def WassersteinSpace.equivProbabilityMeasure (X : Type u) [MeasurableSpace X] :
    WassersteinSpace X ≃ ProbabilityMeasure X where
  toFun := Specs.MCouplings.WassersteinLaw.law
  invFun := Specs.MCouplings.WassersteinLaw.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

end Geo05
