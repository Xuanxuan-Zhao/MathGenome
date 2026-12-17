import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineSplit
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TwistLimits
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointRows
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FourierTests
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivision

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ComplexShiftLimits.AffineIndependenceSpec

open ShiftSpec hiding extend
open ResidueSpec AffineDataSpec AffineSplitSpec
open ShiftLimits.ProcessSpec (iid shiftedRow)
open FourierTestsSpec (UnitDisc)

noncomputable section

abbrev ResidualAlphabet (k : ℕ) := Fin k → UnitDisc
abbrev TwistAlphabet (k : ℕ) := Fin k → Circle
abbrev Background (k : ℕ) := ProfiniteInt × ℝ × Path (TwistAlphabet k)
abbrev Sample (k : ℕ) := Path (ResidualAlphabet k) × Background k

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

def residualLetter (f : Positive → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (a : ℤ) : UnitDisc :=
  ⟨ShiftSpec.extend f a, mem_closedBall_zero_iff.mpr (by
    by_cases ha : 0 < a
    · simpa [ShiftSpec.extend, ha] using hf ⟨a.toNat, Int.pos_iff_toNat_pos.mp ha⟩
    · simp [ShiftSpec.extend, ha])⟩

def residualRow {k : ℕ} (f : Fin k → Positive → ℂ)
    (hf : ∀ j n, ‖f j n‖ ≤ 1) : Path (ResidualAlphabet k) :=
  fun a j => residualLetter (f j) (hf j) a

def twistRow {k : ℕ} (t : Fin k → ℝ) : Path (TwistAlphabet k) :=
  jointRow (fun j n => twist (t j) n.val)

def fullSample {k : ℕ} (M : Positive) (f : Fin k → Positive → ℂ)
    (hf : ∀ j n, ‖f j n‖ ≤ 1) (t : Fin k → ℝ) (m : ℕ) : Sample k :=
  (shiftedRow (residualRow f hf) m,
    (m : ProfiniteInt), (m : ℝ) / (M.val : ℝ), shiftedRow (twistRow t) m)

def quotient (D : Positive) (z : ProfiniteInt) : ProfiniteInt := by
  classical
  letI : NeZero D.val := ⟨D.ne_zero⟩
  exact if h : z ∈ OrdinaryV89.ApDivisionSpec.zeroClass D.val then
      (OrdinaryV89.ApDivision.divisionHomeomorph D.val).symm ⟨z, h⟩
    else 0

def divisible {k : ℕ} (D : Positive) : Set (Background k) :=
  haveI : NeZero D.val := ⟨D.ne_zero⟩
  {b | b.1 ∈ OrdinaryV89.ApDivisionSpec.zeroClass D.val}

def dividedBackground {k : ℕ} (D : Positive) (b : Background k) : Background k :=
  (quotient D b.1, b.2)

def slopeQuotient {k : ℕ} (L : AffineForms k) (D : Positive)
    (hD : ∀ j, (L.slope j).val ∣ D.val) (j : Fin k) : Positive :=
  ⟨D.val / (L.slope j).val, Nat.div_pos (Nat.le_of_dvd D.pos (hD j)) (L.slope j).pos⟩

def affineTime {k : ℕ} (L : AffineForms k) (D : Positive) (j : Fin k) : ℤ :=
  ((D.val / (L.slope j).val : ℕ) : ℤ) * L.intercept j

def productLaw {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : ProbabilityMeasure A) (ρ : ProbabilityMeasure B) : ProbabilityMeasure (A × B) :=
  ⟨(ν : Measure A).prod (ρ : Measure B), inferInstance⟩

def siteMeans {k : ℕ} (ν : ProbabilityMeasure (ResidualAlphabet k)) (j : Fin k) : ℂ :=
  ∫ v : ResidualAlphabet k, (v j : ℂ) ∂(ν : Measure (ResidualAlphabet k))

def fullLimitStatement : Prop :=
  ∀ {k : ℕ} (L : AffineForms k) (D : Positive) (hD : ∀ j, (L.slope j).val ∣ D.val)
    (N : ℕ → Positive) (r : ℕ → Fin k → Positive → ℂ) (t : ℕ → Fin k → ℝ)
    (hr : ∀ i j n, ‖r i j n‖ ≤ 1),
    Tendsto (fun i => (N i).val) atTop atTop →
    (∀ i j, IsCompletelyMultiplicative (r i j)) →
    (∀ j n, ∀ᶠ i in atTop, r i j n = 1) →
    (∃ B : ℝ, ∀ i j, residualPrimeDistance (D * N i).val (r i j) ≤ B) →
    (∃ (C : ℝ) (K : ℕ), ∀ i j, |t i j| ≤ C * ((N i).val : ℝ) ^ K) →
    ∃ (σ : ℕ → ℕ) (ν : ProbabilityMeasure (ResidualAlphabet k))
      (ρ : ProbabilityMeasure (Background k)) (c : Fin k → Circle),
      StrictMono σ ∧
      Tendsto (fun i => (uniformPrefix (D * N (σ i))).map
        (fullSample (D * N (σ i)) (r (σ i)) (hr (σ i)) (t (σ i))))
        atTop (𝓝 (productLaw (iid ν) ρ)) ∧
      ρ.map (fun b => (b.1, b.2.1)) = ResidueSamplingSpec.residuePositionLaw ∧
      Tendsto (fun i j => twist (-t (σ i) j) (slopeQuotient L D hD j).val) atTop (𝓝 c)

def affineReadingsStatement : Prop :=
  ∀ {k : ℕ} (L : AffineForms k) (D : Positive) (hD : ∀ j, (L.slope j).val ∣ D.val),
    Function.Injective (affineTime L D) ∧
    (∀ (f : Fin k → Positive → ℂ), (∀ j, IsCompletelyMultiplicative (f j)) →
      (∀ j, f j (slopeQuotient L D hD j) = 1) → ∀ (n : ℕ) j,
      ShiftSpec.extend (f j) (affineArgument L j n) =
        ShiftSpec.extend (f j) ((D.val * n : ℕ) + affineTime L D j)) ∧
    ∀ (t : Fin k → ℝ) (n : ℕ) j, 0 < affineArgument L j n →
      twist (t j) (affineArgument L j n).toNat =
        twist (-t j) (slopeQuotient L D hD j).val *
          twistRow t ((D.val * n : ℕ) + affineTime L D j) j

/-- The empirical affine sample keeps every twist word at the dilated index,
along with the undilated residue and the original rescaled position. -/
def affineLimitStatement : Prop :=
  ∀ {k : ℕ} (L : AffineForms k) (D : Positive) (hD : ∀ j, (L.slope j).val ∣ D.val)
    (N : ℕ → Positive) (r : ℕ → Fin k → Positive → ℂ) (t : ℕ → Fin k → ℝ)
    (hr : ∀ i j n, ‖r i j n‖ ≤ 1) (ν : ProbabilityMeasure (ResidualAlphabet k))
    (ρ : ProbabilityMeasure (Background k)),
    (∀ i j, IsCompletelyMultiplicative (r i j)) →
    (∀ j, ∀ᶠ i in atTop, r i j (slopeQuotient L D hD j) = 1) →
    Tendsto (fun i => (uniformPrefix (D * N i)).map
      (fullSample (D * N i) (r i) (hr i) (t i))) atTop (𝓝 (productLaw (iid ν) ρ)) →
    ρ.map (fun b => (b.1, b.2.1)) = ResidueSamplingSpec.residuePositionLaw →
    ∃ ρD : ProbabilityMeasure (Background k),
      (ρD : Measure _) = Measure.map (dividedBackground D)
        ((D.val : ℝ≥0∞) • (ρ : Measure _).restrict (divisible (k := k) D)) ∧
      ρD.map (fun b => (b.1, b.2.1)) = ResidueSamplingSpec.residuePositionLaw ∧
      Tendsto (fun i => (uniformPrefix (N i)).map fun n : ℕ =>
        ((fun j => residualLetter (r i j) (hr i j) (affineArgument L j n)),
          (n : ProfiniteInt), (n : ℝ) / ((N i).val : ℝ), shiftedRow (twistRow (t i)) (D.val * n)))
        atTop (𝓝 (productLaw
          (⟨Measure.pi (fun j : Fin k => (ν.map (fun v => v j) : Measure UnitDisc)), inferInstance⟩ :
            ProbabilityMeasure (ResidualAlphabet k)) ρD))

def prefixMeansStatement : Prop :=
  ∀ {k : ℕ} (D : Positive) (N : ℕ → Positive) (r : ℕ → Fin k → Positive → ℂ)
    (t : ℕ → Fin k → ℝ) (hr : ∀ i j n, ‖r i j n‖ ≤ 1)
    (ν : ProbabilityMeasure (ResidualAlphabet k)) (ρ : ProbabilityMeasure (Background k)),
    Tendsto (fun i => (uniformPrefix (D * N i)).map
      (fullSample (D * N i) (r i) (hr i) (t i))) atTop (𝓝 (productLaw (iid ν) ρ)) →
    ρ.map (fun b => (b.1, b.2.1)) = ResidueSamplingSpec.residuePositionLaw →
    ∀ j, Tendsto (fun i =>
      (∑ n ∈ Finset.Icc 1 (N i).val, ShiftSpec.extend (r i j) (n : ℤ)) / ((N i).val : ℂ))
      atTop (𝓝 (siteMeans ν j))

end
end ComplexShiftLimits.AffineIndependenceSpec
