import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GaussianLaw
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Entropy
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw
import Mathlib.MeasureTheory.Measure.DiracProba

open Filter MeasureTheory ProbabilityTheory Set
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open scoped Topology ENNReal

namespace ArithmeticShiftLaws.ParitySignSpec

open ResidueSpecs
noncomputable section

/-- Both possible conventions at zero give values in the two-point sign alphabet. -/
def sign (positiveAtZero : Bool) (y : ℝ) : ℝ :=
  if y < 0 then -1 else if 0 < y ∨ positiveAtZero = true then 1 else -1

def fairSign : ProbabilityMeasure ℝ :=
  ⟨(2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1,
    ⟨by simp [← two_mul, ENNReal.mul_inv_cancel]⟩⟩

def standardNormal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩

abbrev Sample := profiniteIntValue × Path ℝ

def sample (ρ : ProbabilityMeasure ℝ) : ProbabilityMeasure Sample :=
  ⟨haarValue.prod (iid ρ : Measure (Path ℝ)), inferInstance⟩

def parity (z : profiniteIntValue) : ZMod 2 := residueValue 2 z

def masked (x : Sample) (h : ℤ) : ℝ :=
  if parity x.1 + (h : ZMod 2) = 0 then x.2 h else 0

def signLimit : ProcessLaw ℝ := (sample fairSign).map masked

def gaussianLimit : ProcessLaw ℝ := iid standardNormal

/-- The lifted law records the translating residues along with the observation. -/
def liftedSignLimit : ProcessLaw (profiniteIntValue × ℝ) :=
  (sample fairSign).map (fun x => pairPaths (fun h => translateValue h x.1) (masked x))

def centreParity (x : Path (profiniteIntValue × ℝ)) : ZMod 2 := parity (x 0).1

def signConvergenceStatement : Prop :=
  ∀ (positiveAtZero : Bool) (default : ℝ) (N : ℕ → ℕ+),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ShiftLawSpec.IsOrdinaryShiftLimitAlong default
      (fun j => CountRowsSpec.parityMaskedOmegaSign positiveAtZero (N j : ℕ)) N signLimit

def gaussianConvergenceStatement : Prop :=
  ∀ (default : ℝ) (N : ℕ → ℕ+), Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ShiftLawSpec.IsOrdinaryShiftLimitAlong default
      (fun j => CountRowsSpec.centeredOmega (N j : ℕ)) N gaussianLimit

def parityRecoveryStatement : Prop :=
  (∀ r : ZMod 2, haarValue {z | parity z = r} = (2 : ℝ≥0∞)⁻¹) ∧
  (∀ᵐ x ∂(sample fairSign : Measure Sample), ∀ h : ℤ,
    masked x h ≠ 0 ↔ parity x.1 + (h : ZMod 2) = 0) ∧
  ∃ D : Path ℝ → ZMod 2, Measurable D ∧
    ∀ᵐ x ∂(liftedSignLimit : Measure (Path (profiniteIntValue × ℝ))),
      D (fun h => (x h).2) = centreParity x

def pinskerStatement : Prop :=
  secondProcessMarginal liftedSignLimit = signLimit ∧
  IsPinskerField liftedSignLimit
    (MeasurableSpace.comap (fun (x : Path (profiniteIntValue × ℝ)) h => (x h).2)
      (inferInstance : MeasurableSpace (Path ℝ)))
    (completedField (liftedSignLimit : Measure (Path (profiniteIntValue × ℝ)))
      (MeasurableSpace.comap centreParity inferInstance))

def entropyStatement : Prop :=
  processEntropy signLimit = (2 : ℝ≥0∞)⁻¹ ∧ processEntropy gaussianLimit = ⊤

end
end ArithmeticShiftLaws.ParitySignSpec
