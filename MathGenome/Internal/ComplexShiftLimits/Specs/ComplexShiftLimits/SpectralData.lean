import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RawCoordinates
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace ComplexShiftLimits.SpectralDataSpec

noncomputable section

open ShiftSpec (Path Phase)
open PhaseModelSpec (PhaseModelData)
open RadialSpec (RadialLogWeights)
open ResidueSpec (ModelCharacter)
open RawCoordinatesSpec (RawResidueCoordinates coordinateConductor liveCoordinateCRT)

/-- The signed powers of the left shift act by addition on the site index. -/
def shiftPower {E : Type*} (n : ℤ) (x : Path E) : Path E :=
  fun h => x (h + n)

/-- An eigenvalue is witnessed by a nonzero complex square-integrable observable. -/
def IsShiftEigenvalue {E : Type*} [MeasurableSpace E]
    (μ : Measure (Path E)) (eigenvalue : ℂ) : Prop :=
  ∃ F : Lp ℂ 2 μ, F ≠ 0 ∧
    ∀ᵐ x ∂μ, F (ShiftSpec.shift x) = eigenvalue * F x

/-- The signed moment of a finite nonnegative measure on the circle. -/
def circleMoment (σ : FiniteMeasure Circle) (n : ℤ) : ℂ :=
  ∫ z, (z : ℂ) ^ n ∂(σ : Measure Circle)

/-- The spectral measure of an observable in the convention linear in its first
argument. This predicate is used with a shift-invariant measure `μ`. -/
def IsSpectralMeasure {E : Type*} [MeasurableSpace E]
    {μ : Measure (Path E)} (F : Lp ℂ 2 μ) (σ : FiniteMeasure Circle) : Prop :=
  ∀ n : ℤ, circleMoment σ n =
    ∫ x, F (shiftPower n x) * star (F x) ∂μ

open Classical in
/-- Extend a live-modulus displacement to the raw residue group by zero on
active good primes and on bad primes outside the live modulus. -/
def extendLiveDisplacement {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (k : ℕ)
    (b : ZMod (LiveModulusSpec.liveModulus B k (coordinateConductor phase) : ℕ)) :
    RawResidueCoordinates a phase :=
  (0, fun p =>
    if hp : p.val ∈ LiveModulusSpec.liveModulusPrimes B k (coordinateConductor phase) then
      liveCoordinateCRT B k (coordinateConductor phase) b ⟨p.val, hp⟩
    else 0)

private def selfTestPairs {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (k : ℕ+) (χ : ModelCharacter) (w : Phase)
    (hq : coordinateConductor phase = χ.level) :
    Set (RawResidueCoordinates a phase × Circle) :=
  let hL : (CosetTestSpec.comparisonModulus B k χ χ : ℕ) =
      (LiveModulusSpec.liveModulus B k (coordinateConductor phase) : ℕ) := by
    have hlcm : χ.level.lcm χ.level = χ.level := Subtype.ext (Nat.lcm_self _)
    simp [CosetTestSpec.comparisonModulus, hq, hlcm]
  (fun c : ZMod (CosetTestSpec.comparisonModulus B k χ χ : ℕ) × Path Circle =>
      (extendLiveDisplacement a phase k (ZMod.ringEquivCongr hL c.1),
        TopCoordinatesSpec.leadingDifference ((k : ℕ) - 1) c.2)) ''
    {c ∈ CosetTestSpec.comparisonCandidates B k χ χ w w |
      TopCoordinatesSpec.iteratedPhaseDifference k c.2 = 1}

/-- The set `𝒟ₖ` in a positive-root-order phase model. The parameter `k` is the
positive degree of the test. At degree one the retained difference is the
value of the constant candidate polynomial. -/
def spectralPairs {B : Set Nat.Primes} (a : RadialLogWeights B) :
    (phase : PhaseModelData) → ℕ+ → Set (RawResidueCoordinates a phase × Circle)
  | .haar, _ => ∅
  | .fixed r χ w t η, k => selfTestPairs a (.fixed r χ w t η) k χ w rfl
  | .moving r χ w d β ρ, k => selfTestPairs a (.moving r χ w d β ρ) k χ w rfl

abbrev shiftPowerType := type_of% @shiftPower
abbrev IsShiftEigenvalueType := type_of% @IsShiftEigenvalue
abbrev circleMomentType := type_of% @circleMoment
abbrev IsSpectralMeasureType := type_of% @IsSpectralMeasure
abbrev extendLiveDisplacementType := type_of% @extendLiveDisplacement
abbrev spectralPairsType := type_of% @spectralPairs

end
end ComplexShiftLimits.SpectralDataSpec
