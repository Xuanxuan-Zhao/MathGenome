import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ParameterModels

noncomputable section

open Function Set

namespace Specs.YeChenExp.AdditivePeriods

abbrev additivePeriodLocus_type := ℕ → Set ℂ

/-- Parameters for which the additive exponential has an attracting orbit of least period `p`. -/
def additivePeriodLocus : additivePeriodLocus_type := fun p =>
  {c | ∃ z : ℂ, ((0 < p ∧ (ParameterModels.additiveExp c)^[p] z = z) ∧
    ‖deriv ((ParameterModels.additiveExp c)^[p]) z‖ < 1) ∧
    ∀ j : ℕ, 0 < j → j < p → (ParameterModels.additiveExp c)^[j] z ≠ z}

def isOpen_additivePeriodLocus_type : Prop :=
  ∀ p : ℕ, IsOpen (additivePeriodLocus p)

def pairwiseDisjoint_additivePeriodLocus_type : Prop :=
  (Set.univ : Set ℕ).PairwiseDisjoint additivePeriodLocus

def iUnion_additivePeriodLocus_type : Prop :=
  (⋃ p : ℕ, additivePeriodLocus p) = {c : ℂ | ParameterModels.additiveHyperbolic c}

def additivePeriodLocus_zero_type : Prop :=
  additivePeriodLocus 0 = ∅

end Specs.YeChenExp.AdditivePeriods
