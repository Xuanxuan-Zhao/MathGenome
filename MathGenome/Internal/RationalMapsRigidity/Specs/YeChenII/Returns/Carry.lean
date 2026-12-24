import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTwo
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Filter Set
open scoped Topology ContDiff

namespace YeChenII.CarrySpec

open DiskSpec (S)
open RtTwoSpec
open LimitSpec (TendstoLocallyUniformlyOn)

def returnNumerator_lt_type : Prop :=
  ∀ h k : ℕ, ReturnTimes h k → returnNumerator h k < returnDenominator h k

def returnIterateRelation_type : Prop :=
  ∀ (f : S → S) (h k : ℕ), ReturnTimes h k →
    (f^[k])^[returnDenominator h k] = (f^[h])^[returnNumerator h k]

def carryRemainder_bounds_type : Prop :=
  ∀ h k : ℕ, ReturnTimes h k → ∀ j : ℤ,
    0 ≤ carryRemainder h k j ∧ carryRemainder h k j < (h : ℤ)

def carryRemainder_eq_zero_iff_type : Prop :=
  ∀ h k : ℕ, ReturnTimes h k → ∀ j : ℤ,
    carryRemainder h k j = 0 ↔ (returnDenominator h k : ℤ) ∣ j

def carryIncrement_cases_type : Prop :=
  ∀ h k : ℕ, ReturnTimes h k → ∀ j : ℤ,
    carryIncrement h k j = 0 ∨ carryIncrement h k j = 1

def carry_periodic_type : Prop :=
  ∀ h k : ℕ, ReturnTimes h k →
    Function.Periodic (carryRemainder h k) (returnDenominator h k : ℤ) ∧
    Function.Periodic (carryIncrement h k) (returnDenominator h k : ℤ)

def carry_step_type : Prop :=
  ∀ h k : ℕ, ReturnTimes h k → ∀ j : ℤ,
    carryRemainder h k j + (k : ℤ) =
      carryRemainder h k (j + 1) + carryIncrement h k j * (h : ℤ)

-- The filter specializes to either the fixed-map or the successive return filter.
def returnDenominator_tendsto_atTop_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (f : ι → S → S) (h k : ι → ℕ) (p : ι → ℂ),
    (∀ᶠ i in l, ReturnTimes (h i) (k i)) →
    TwoReturnConvergence l f h k p →
    Tendsto (fun i => returnDenominator (h i) (k i)) l atTop

def returnScale_ratio_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (f : ι → S → S) (k : ι → ℕ) (p s : ι → ℂ),
    TendstoLocallyUniformlyOn l dist
      (fun i => normalizedReturnDomain (f i) (k i) (p i) (s i))
      (fun i => normalizedReturn (f i) (k i) (p i) (s i)) univ (fun u => u + 1) →
    Tendsto (fun i => s i / returnStep (f i) (k i) (p i)) l (𝓝 1) ∧
    Tendsto (fun i => returnStep (f i) (k i) (p i) / s i) l (𝓝 1)

abbrev returnCutoff_type := ℝ → ℝ

noncomputable def returnCutoff : returnCutoff_type :=
  fun x => Real.smoothTransition (2 * x - 1 / 2)

def returnCutoff_properties_type : Prop :=
  ContDiff ℝ ∞ returnCutoff ∧
    (∀ x, 0 ≤ returnCutoff x ∧ returnCutoff x ≤ 1) ∧
    (∀ x ≤ 1 / 4, returnCutoff x = 0) ∧
    (∀ x ≥ 3 / 4, returnCutoff x = 1)

end YeChenII.CarrySpec
