import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecords
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingModel
import Mathlib.Topology.ContinuousMap.Bounded.Basic

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace OrdinaryV89.AffineModelSpec

open AffineRecords CodingModelSpec

noncomputable section

variable {k : ℕ}

/-- A prefix model on the positive finite-time records of Section 17.
The prefix-model interface supplies both the dilation law and the measurable inverse
on the divisible residue class. -/
structure Model (v : Factors k) where
  prefixModel : PrefixModel (PositiveRecord k)
  time_eq : ∀ y, prefixModel.u y = time y.val
  residue_eq : ∀ y, prefixModel.z y = y.val.2.1
  shift_eq : ∀ y, (prefixModel.S y).val = shift y.val
  dilate_eq : ∀ c y, (prefixModel.D c y).val = dilate v c y.val
  readings_ae : ∀ᵐ y ∂prefixModel.toPrefixData.reference,
    (∀ j a b, ‖(y.val.2.2.2 j a b : ℂ)‖ = 1) ∧
    (∀ j (a c : ℕ+) (b : ℤ), y.val.2.2.2 j (a * c) ((c : ℕ) * b) = y.val.2.2.2 j a b)

/-- View a positive-time prefix law as a law on the compactified records. -/
def compactLaw {v : Factors k} (A : Model v) (t : Cutoff) : Measure (Record k) :=
  Measure.map Subtype.val (A.prefixModel.M t)

/-- Realization along a single sequence, with weak convergence at each positive
real cutoff. The test functions live on the compactified space. -/
def Realizes {v : Factors k} (A : Model v) (N : ℕ → ℝ) : Prop :=
  Tendsto N atTop atTop ∧
    ∀ (t : Cutoff) (f : Record k →ᵇ ℝ),
      Tendsto (fun l => ∫ y, f y ∂finiteLaw v (N l) t.val) atTop
        (𝓝 (∫ y, f y ∂compactLaw A t))

/-- The normalized distinct shifts and a one-bounded periodic weight of Section 17. -/
structure CorrelationData (k : ℕ) where
  shifts : Fin k → ℤ
  distinct : Function.Injective shifts
  first_zero : ∀ j : Fin k, j.val = 0 → shifts j = 0
  weight : ArithmeticSequence
  oneBounded : OneBounded weight
  period : ℕ+
  periodic : ∀ n : ℕ, 0 < n → weight (n + period) = weight n

/-- The correlation at the original ordinary endpoint, represented by cutoff (1/4). -/
def correlation {v : Factors k} (A : Model v) (d : CorrelationData k) : ℂ :=
  A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
    (fun y => shiftedObservable d.weight d.period d.shifts y.val)

def modelType := ∀ {k : ℕ}, Factors k → Type
def modelValue : modelType := @Model
def compactLawType := ∀ {k : ℕ} {v : Factors k}, Model v → Cutoff → Measure (Record k)
def realizesType := ∀ {k : ℕ} {v : Factors k}, Model v → (ℕ → ℝ) → Prop
def correlationDataType := ℕ → Type
def correlationDataValue : correlationDataType := CorrelationData
def correlationType := ∀ {k : ℕ} {v : Factors k}, Model v → CorrelationData k → ℂ

end

end OrdinaryV89.AffineModelSpec
