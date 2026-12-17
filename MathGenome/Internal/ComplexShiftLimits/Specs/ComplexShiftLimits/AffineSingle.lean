import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineIndependence
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineLocal

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.AffineSingleSpec

open ShiftSpec ResidueSpec AffineFactorsSpec AffineSplitSpec
open AffineIndependenceSpec AffineLocalSpec
open ShiftLimits.ProcessSpec (iid)

noncomputable section

open FourierTestsSpec (UnitDisc)

local instance : BorelSpace (UnitDisc : Type) :=
  inferInstance

local instance (k : ℕ) : BorelSpace (ResidualAlphabet k) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (TwistAlphabet k) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (Path (ResidualAlphabet k)) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (Path (TwistAlphabet k)) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (ℝ × Path (TwistAlphabet k)) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (Background k) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (Sample k) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (ResidualAlphabet k × Background k) := Prod.borelSpace


/-- The large-prime mean on a convergent affine extraction. The hypothesis on
the split is its mean absolute error on the original prefix with small primes
deleted. The residual means are taken from the common joint limiting law. -/
def affineSingleStatement : Prop :=
  ∀ {k : ℕ} (D : Positive) (N : ℕ → Positive) (Y : ℕ)
    (H r : ℕ → Fin k → Positive → ℂ) (t : ℕ → Fin k → ℝ)
    (h u : Fin k → Positive → ℂ) (w : Fin k → Phase)
    (hr : ∀ i j n, ‖r i j n‖ ≤ 1)
    (ν : ProbabilityMeasure (ResidualAlphabet k)) (ρ : ProbabilityMeasure (Background k)),
    Tendsto (fun i => (N i).val) atTop atTop →
    3 ≤ Y →
    (∀ j, IsMultiplicative (h j)) → (∀ j, h j 1 = 1) → (∀ j n, ‖h j n‖ ≤ 1) →
    (∀ j, IsMultiplicative (u j)) → (∀ j, u j 1 = 1) → (∀ j n, ‖u j n‖ ≤ 1) →
    (∀ j n, h j n = (w j n.val : ℂ) * u j n) →
    (∀ j p, u j (affinePrimePower p 1) = (‖u j (affinePrimePower p 1)‖ : ℂ)) →
    (∀ j, Summable (fun p : Nat.Primes =>
      (1 - (u j (affinePrimePower p 1)).re) / (p.val : ℝ))) →
    (∀ j, AdmissiblePhase (w j)) →
    (∀ j, Tendsto (fun i =>
      (∑ m ∈ Finset.range (N i).val,
        splitError Y (H i j) (w j) (u j) (r i j) ⟨m + 1, Nat.succ_pos _⟩) /
          ((N i).val : ℝ)) atTop (𝓝 0)) →
    Tendsto (fun i => (uniformPrefix (D * N i)).map
      (fullSample (D * N i) (r i) (hr i) (t i))) atTop (𝓝 (productLaw (iid ν) ρ)) →
    ρ.map (fun b => (b.1, b.2.1)) = ResidueSamplingSpec.residuePositionLaw →
    ∀ j, Tendsto (fun i => affineLargePrimeMean (H i j) (N i) Y -
      (largePrimeCentre (w j) Y (N i).val : ℂ) * siteMeans ν j *
        centredLargePrimeMean (h j) (w j) Y) atTop (𝓝 0)

end
end ComplexShiftLimits.AffineSingleSpec
