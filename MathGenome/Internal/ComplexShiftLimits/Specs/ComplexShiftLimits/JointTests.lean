import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerCorrection
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineData

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.JointTestSpec

noncomputable section

open ShiftSpec (Positive Phase IsFullShiftLimit extend jointRow)
open ResidueSpec (ModelCharacter characterStar AdmissiblePhase centreRotation)
open PowerCorrectionSpec (canonicalPrimePhase canonicalPhase)

/-- The hypothesis is convergence of each entire modulus word through all cutoffs. -/
def FullModulusWords {s : ℕ} (f : Fin s → Positive → ℂ) : Prop :=
  ∀ j, ∃ μ, IsFullShiftLimit (extend (fun n => ‖f j n‖)) μ

/-- The zero word denotes a path identically zero at every site. -/
def ModulusWordTendsToZero (f : Positive → ℂ) : Prop :=
  IsFullShiftLimit (extend (fun n => ‖f n‖))
    ⟨Measure.dirac (0 : ShiftSpec.Path ℝ), Measure.dirac.isProbabilityMeasure⟩

open Classical in
/-- Retain the coordinates whose limiting modulus words are not identically zero. -/
def retainedCoordinates {s : ℕ} (f : Fin s → Positive → ℂ) : Finset (Fin s) :=
  Finset.univ.filter (fun j => ¬ ModulusWordTendsToZero (f j))

def retainedTuple {s : ℕ} (f : Fin s → Positive → ℂ) :
    ↥(retainedCoordinates f) → Positive → ℂ :=
  fun j => f j.val

open Classical in
/-- Test every coordinate of the supplied tuple for liveness, including those
with exponent zero. In the joint criterion the supplied tuple is the retained one. -/
def maskedCharacter {ι : Type*} [Fintype ι] (f : ι → Positive → ℂ) (v : ι → ℤ)
    (n : Positive) : ℂ :=
  if ∀ j, f j n ≠ 0 then
    ((∏ j, canonicalPrimePhase (f j) n ^ v j : Circle) : ℂ)
  else 0

/-- The character product of completely multiplicative circle phases. -/
def phaseCharacter {ι : Type*} [Fintype ι] (g : ι → Phase) (v : ι → ℤ) : Phase :=
  ∏ j, g j ^ v j

/-- Strong aperiodicity against every fixed primitive character, uniformly in
the full interval of frequencies at each sufficiently large cutoff. -/
def StronglyAperiodicPhase (F : Phase) : Prop :=
  ∀ (χ : ModelCharacter) (A : ℝ), ∀ᶠ N : Positive in atTop,
    ∀ t : ℝ, |t| ≤ ((N : ℕ) : ℝ) →
      A ≤ AffineDataSpec.affineDistance (N : ℕ) (fun n => (F (n : ℕ) : ℂ)) χ t

/-- The zero-frequency character factorization with a convergent centre. -/
def HasExactCharacterCentre (F : Phase) : Prop :=
  ∃ (χ : ModelCharacter) (w : Phase) (η : Circle),
    F = characterStar χ * w ∧ AdmissiblePhase w ∧
      Tendsto (fun N : Positive => centreRotation w (N : ℕ)) atTop (𝓝 η)

/-- Clause (i) for the supplied tuple. -/
def FullJointWords {ι : Type*} [Fintype ι] (f : ι → Positive → ℂ) : Prop :=
  ∃ μ, IsFullShiftLimit (jointRow f) μ

/-- Clause (ii), with exponents over the retained coordinates. -/
def FullMaskedCharacterWords {s : ℕ} (f : Fin s → Positive → ℂ) : Prop :=
  ∀ v : ↥(retainedCoordinates f) → ℤ,
    ∃ μ, IsFullShiftLimit (extend (maskedCharacter (retainedTuple f) v)) μ

/-- Clause (iii), using the canonical extensions of the retained functions. -/
def JointPrimeCharacterTests {s : ℕ} (f : Fin s → Positive → ℂ) : Prop :=
  ∀ v : ↥(retainedCoordinates f) → ℤ,
    let F := phaseCharacter (fun j => canonicalPhase (retainedTuple f j)) v
    HasExactCharacterCentre F ∨ StronglyAperiodicPhase F

abbrev FullModulusWordsType := type_of% @FullModulusWords
abbrev ModulusWordTendsToZeroType := type_of% ModulusWordTendsToZero
abbrev retainedCoordinatesType := type_of% @retainedCoordinates
abbrev retainedTupleType := type_of% @retainedTuple
abbrev maskedCharacterType := type_of% @maskedCharacter
abbrev phaseCharacterType := type_of% @phaseCharacter
abbrev StronglyAperiodicPhaseType := type_of% StronglyAperiodicPhase
abbrev HasExactCharacterCentreType := type_of% HasExactCharacterCentre
abbrev FullJointWordsType := type_of% @FullJointWords
abbrev FullMaskedCharacterWordsType := type_of% @FullMaskedCharacterWords
abbrev JointPrimeCharacterTestsType := type_of% @JointPrimeCharacterTests

end
end ComplexShiftLimits.JointTestSpec
