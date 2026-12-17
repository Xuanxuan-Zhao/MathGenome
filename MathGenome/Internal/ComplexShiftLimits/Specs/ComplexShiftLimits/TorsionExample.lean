import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RandomFibres
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TorusFibre
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Basis.Basic

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ComplexShiftLimits.TorsionExampleSpec

open ShiftSpec NoiseSpec LatticeSpec LatticeKernelSpec TorusFibreSpec
open ResidueSpec ResidueSamplingSpec RandomFibresSpec

noncomputable section

def differenceRow (k : ℤ) : ExponentVector 2 := ![k, -k]

def differenceLattice (k : ℤ) : Submodule ℤ (ExponentVector 2) :=
  Submodule.span ℤ (Set.range fun _ : Fin 1 => differenceRow k)

def differenceBasis (k : ℤ) (hk : k ≠ 0) :
    Module.Basis (Fin 1) ℤ (differenceLattice k) := by
  have hi : LinearIndependent ℤ (fun _ : Fin 1 => differenceRow k) := by
    rw [linearIndependent_unique_iff]
    intro h
    exact hk (congrFun h 0)
  exact Module.Basis.span hi

abbrev Signs := circleRoots 2

def negativeSign : Signs := ⟨-1, by change (-1 : Circle) ^ 2 = 1; simp [pow_two]⟩

def fairSigns : ProbabilityMeasure Signs :=
  ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac negativeSign), ⟨by
    simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (show (2 : ℝ≥0∞) ≠ 0 by norm_num) (by norm_num)⟩⟩

def signedLetter (p : Signs × Circle) : Torus 2 :=
  ![(p.1 : Circle) * p.2, p.2]

def signedWord : ProcessLaw (Torus 2) :=
  ShiftLimits.ProcessSpec.iid
    (ProbabilityMeasure.map (⟨fairSigns.toMeasure.prod ShiftLimits.ProcessSpec.circleHaar.toMeasure,
      inferInstance⟩ : ProbabilityMeasure (Signs × Circle)) signedLetter)

def signedMarkedWord : MarkedLaw (Torus 2) :=
  ProbabilityMeasure.map (⟨residuePositionLaw.toMeasure.prod signedWord.toMeasure, inferInstance⟩ :
    ProbabilityMeasure ((ProfiniteInt × ℝ) × Path (Torus 2)))
      (fun p => (p.1.1, p.1.2, p.2))

def constantPhase (_ : Positive) : Torus 1 := 1

def saturationStatement : Prop :=
  ∀ w : ExponentVector 2,
    w ∈ differenceLattice 1 ↔ ∃ k : ℤ, k ≠ 0 ∧ k • w ∈ differenceLattice 2

def signedLiftStatement : Prop :=
  torusLiftLaw (differenceBasis 2 (by decide))
    (⟨Measure.dirac (1 : Path (Torus 1)), inferInstance⟩ : ProcessLaw (Torus 1)) = signedWord

def marginalStatement : Prop :=
  ∀ i : Fin 2, processMarginal i signedWord =
    ShiftLimits.ProcessSpec.iid ShiftLimits.ProcessSpec.circleHaar

def diagonalComparisonStatement : Prop :=
  (∀ᵐ x ∂(torusLiftLaw (differenceBasis 1 (by decide))
    (⟨Measure.dirac (1 : Path (Torus 1)), inferInstance⟩ : ProcessLaw (Torus 1))).toMeasure,
    ∀ h : ℤ, x h 0 = x h 1) ∧
  ∀ h : ℤ, signedWord.toMeasure {x | x h 0 = x h 1} = (2 : ℝ≥0∞)⁻¹

def characterLatticeStatement : Prop :=
  characterLattice signedWord = differenceLattice 2

/-- For every cutoff sequence tending to infinity, almost every primewise Haar lift
of the constant projected phase yields the signed model, jointly with both marks. -/
def realizationStatement : Prop :=
  ∀ N : ℕ → Positive, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    let b := differenceBasis 2 (by decide)
    ∀ᵐ e ∂primeTagMeasure b,
      IsCompletelyMultiplicative (primeLift b constantPhase e) ∧
      (∀ n, torusProjection b (primeLift b constantPhase e n) = 1) ∧
      IsMarkedShiftLimitAlong (fun _ => ShiftSpec.extend (primeLift b constantPhase e)) N signedMarkedWord ∧
      IsOrdinaryShiftLimitAlong (primeLift b constantPhase e) N signedWord

end

end ComplexShiftLimits.TorsionExampleSpec
