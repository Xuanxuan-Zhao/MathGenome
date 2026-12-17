import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RawCoordinates
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexAsMask
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.CoordinateClassesSpec

noncomputable section

open RawCoordinatesSpec TopCoordinatesSpec
open ShiftSpec (Path Phase)
open ResidueSpec (ProfiniteInt ModelCharacter residueHaar translate localFactorPath)
open PhaseModelSpec (PhaseModelData)
open RadialSpec (RadialLogWeights AdmissibleRadial)
open ComplexAsMaskSpec (RepresentsRadialMask)
open AbstractMaskSpec (ResidueMask MaskNoise maskSiteKernel haarMaskSiteKernel)

@[instance_reducible]
def phaseCoordinateMeasurableSpace : (phase : PhaseModelData) →
    MeasurableSpace (RawPhaseCoordinates phase)
  | .haar => inferInstanceAs (MeasurableSpace Unit)
  | .fixed .. | .moving .. => MeasurableSpace.pi

attribute [local instance] phaseCoordinateMeasurableSpace

def updateCoefficients {k : ℕ} (A : Fin (k + 1) → Circle) : Fin (k + 1) → Circle :=
  fun j => if hj : j.val < k then A j * A ⟨j.val + 1, Nat.succ_lt_succ hj⟩ else A j

def updatePhase : (phase : PhaseModelData) → RawPhaseCoordinates phase → RawPhaseCoordinates phase
  | .haar, A => A
  | .fixed .., A | .moving .., A => updateCoefficients A

def coordinateShift {B : Set Nat.Primes} {a : RadialLogWeights B} {phase : PhaseModelData}
    (C : RawCoordinates a phase) : RawCoordinates a phase :=
  (C.1 + 1, updatePhase phase C.2)

def coordinateTop : (phase : PhaseModelData) → RawPhaseCoordinates phase → Option Circle
  | .haar, _ => none
  | .fixed .., A | .moving .., A => some (topCoefficient A)

def coordinateShiftStatement : Prop :=
  ∀ B a phase,
    Measurable (coordinateShift (B := B) (a := a) (phase := phase)) ∧
    (∀ z A, coordinateShift (rawCoordinates a phase z A) =
      rawCoordinates a phase (translate 1 z) (updatePhase phase A)) ∧
    (∀ C : RawCoordinates a phase, coordinateTop phase (coordinateShift C).2 =
      coordinateTop phase C.2) ∧
    ∀ C C' : RawCoordinates a phase,
      rawCoordinateRelation a phase (coordinateShift C) (coordinateShift C') ↔
        rawCoordinateRelation a phase C C'

def coefficientShiftStatement : Prop :=
  ∀ (k : ℕ) (A : Fin (k + 1) → Circle) (h : ℤ),
    binomialPhase (updateCoefficients A) h = binomialPhase A (h + 1)

def representativesStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ : ModelCharacter) (w : Phase)
    (z z' : BadResidueCoordinates B χ.level) (P P' : Path Circle)
    (n : ℤ), (n : ZMod (CosetTestSpec.comparisonModulus B k χ χ : ℕ)) =
      selfComparisonResidue k χ z →
    (phaseCoordinatesRelated k χ w z z' P P' ↔
      SameBadPrimeResidues z z' ∧
        ∀ h : ℤ, IsUnit ((n + h : ℤ) : ZMod (CosetTestSpec.comparisonModulus B k χ χ : ℕ)) →
          P' h / P h = CosetTestSpec.comparisonRatio B k χ χ w w
            (selfComparisonResidue k χ z' - selfComparisonResidue k χ z) (n + h : ℤ))

def coordinateRelationStatement : Prop :=
  ∀ B a phase,
    Equivalence (rawCoordinateRelation (B := B) a phase) ∧
    MeasurableSet {CC' : RawCoordinates a phase × RawCoordinates a phase |
      rawCoordinateRelation a phase CC'.1 CC'.2} ∧
    ∀ C : RawCoordinates a phase, {C' | rawCoordinateRelation a phase C C'}.Finite

/-- The representative may also be chosen in any fixed top fibre. -/
def coordinateClassCodeStatement : Prop :=
  ∀ B a phase (t : Option Circle),
    let X := RawCoordinates (B := B) a phase
    (∃ encode : X → X, Measurable encode ∧
      (∀ C, rawCoordinateRelation a phase C (encode C)) ∧
      ∀ C C', encode C = encode C' ↔ rawCoordinateRelation a phase C C') ∧
    ∃ encode : {C : X // coordinateTop phase C.2 = t} → {C : X // coordinateTop phase C.2 = t},
      Measurable encode ∧
      (∀ C, rawCoordinateRelation a phase C.val (encode C).val) ∧
      ∀ C C', encode C = encode C' ↔ rawCoordinateRelation a phase C.val C'.val

/-- One-site conditional law as a probability measure, in the Haar branch. -/
def haarSiteLaw (M : ResidueMask) (z : ProfiniteInt) (h : ℤ) : ProbabilityMeasure ℂ :=
  ⟨haarMaskSiteKernel M h z, inferInstance⟩

/-- One-site conditional law as a probability measure, in a phase branch. -/
def phaseSiteLaw (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (z : ProfiniteInt)
    (P : Path Circle) (h : ℤ) : ProbabilityMeasure ℂ :=
  ⟨maskSiteKernel M r ρ h (z, P), inferInstance⟩

/-- Blank the live signal at erased sites. -/
def liveSignal (M : ResidueMask) (χ : ModelCharacter) (w : Phase)
    (z : ProfiniteInt) (P : Path Circle) (h : ℤ) : Circle ⊕ Unit :=
  if 0 < M.radius (translate h z) then Sum.inl (localFactorPath χ w z h * P h) else Sum.inr ()

/-- The radius, live signal and conditional one-site laws descend to the
raw background and are constant on its finite classes. The conull set is
uniform in the coefficients, so the assertion applies also with fixed top. -/
def CoordinateObservationFactors {B : Set Nat.Primes} (a : RadialLogWeights B)
    (phase : PhaseModelData) (M : ResidueMask)
    (signal : ProfiniteInt → RawPhaseCoordinates phase → Path (Circle ⊕ Unit))
    (law : ProfiniteInt → RawPhaseCoordinates phase → Path (ProbabilityMeasure ℂ)) : Prop :=
  ∃ F : RawCoordinates a phase → Path (ℝ × (Circle ⊕ Unit) × ProbabilityMeasure ℂ),
    Measurable F ∧
    (∀ C C', rawCoordinateRelation a phase C C' → F C = F C') ∧
    ∀ᵐ z ∂residueHaar, ∀ A h,
      F (rawCoordinates a phase z A) h =
        ((M.radius (translate h z) : ℝ), signal z A h, law z A h)

def coordinateObservationStatement : Prop :=
  ∀ (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (phase : PhaseModelData),
    AdmissibleRadial B a →
    match phase with
    | .haar =>
      ∀ M, RepresentsRadialMask M B a ℓ (fun _ => 1) →
        CoordinateObservationFactors a phase M (fun _ _ _ => Sum.inr ()) (fun z _ => haarSiteLaw M z)
    | .fixed r χ w t η =>
      ResidueSpec.AdmissiblePhase w → (∀ p ∈ B, w p.val = 1) →
      ∀ M (ρ : MaskNoise), RepresentsRadialMask M B a ℓ (ResidueSpec.localFactor χ w) →
        ρ.val = ComplexAsMaskSpec.fixedNoise →
        CoordinateObservationFactors a (.fixed r χ w t η) M
          (fun z A => liveSignal M χ w z (binomialPhase A))
          (fun z A => phaseSiteLaw M r ρ z (binomialPhase A))
    | .moving r χ w d β ρ =>
      ResidueSpec.AdmissiblePhase w → (∀ p ∈ B, w p.val = 1) →
      ∀ M (σ : MaskNoise), RepresentsRadialMask M B a ℓ (ResidueSpec.localFactor χ w) →
        σ.val = ρ →
        CoordinateObservationFactors a (.moving r χ w d β ρ) M
          (fun z A => liveSignal M χ w z (binomialPhase A))
          (fun z A => phaseSiteLaw M r σ z (binomialPhase A))

abbrev phaseCoordinateMeasurableSpaceType := type_of% phaseCoordinateMeasurableSpace
abbrev updateCoefficientsType := type_of% @updateCoefficients
abbrev updatePhaseType := type_of% updatePhase
abbrev coordinateShiftType := type_of% @coordinateShift
abbrev coordinateTopType := type_of% coordinateTop

end
end ComplexShiftLimits.CoordinateClassesSpec
