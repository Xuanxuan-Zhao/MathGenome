import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ReadPhase
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ObservablePowers
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerLift
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrimitiveParts

open MeasureTheory ShiftLimits.StructureSpec

namespace ComplexShiftLimits.NormalizePowerSpec

open ShiftSpec ResidueSpec NoiseSpec PhaseModelSpec PowerLiftSpec PowerIndexSpec

noncomputable section

/-- The stabilizer is either the whole circle (when the Fourier support
generates only zero), or exactly the roots of unity of its finite order. -/
def finiteNoiseStabilizerStatement : Prop :=
  ∀ ρ : ProbabilityMeasure Circle, stabilizer ρ = Set.univ ∨
    ∃ m : Positive, stabilizer ρ = {z | z ^ (m : ℕ) = 1} ∧
      Set.Finite (stabilizer ρ) ∧ (stabilizer ρ).ncard = (m : ℕ)

def normalizeNoiseLiftStatement : Prop :=
  ∀ (b m : Positive) (Y A : ProcessLaw Circle) (ρ : ProbabilityMeasure Circle),
    IsNoiseRepresentation Y A ρ →
    stabilizer ρ = {z | z ^ (m : ℕ) = 1} →
    let X := liftProcessLaw b Y
    let W := powerLaw (m : ℕ) Y
    let ρ' := ρ.map (fun z => z ^ (m : ℕ))
    stabilizer ρ' = {1} ∧
      powerIndex W = 1 ∧
      X = liftProcessLaw (m * b) W ∧
      powerIndex X = (m : ℕ) * (b : ℕ)

def fullNoiseLiftStatement : Prop :=
  ∀ (b : Positive) (Y A : ProcessLaw Circle) (ρ : ProbabilityMeasure Circle),
    IsNoiseRepresentation Y A ρ → stabilizer ρ = Set.univ →
    liftProcessLaw b Y = ShiftLimits.ProcessSpec.iid ShiftLimits.ProcessSpec.circleHaar

/-- The new residual is the quotient by the primitive extension of the
powered character. Its angle difference from the unwrapped power has
absolutely summable centering, including the finite conductor corrections. -/
def primitivePowerLocalFactorStatement : Prop :=
  ∀ (χ : ModelCharacter) (w : Phase) (m : Positive), AdmissiblePhase w →
    letI : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
    let ξ := PrimitivePartsSpec.primitiveModel (χ.character ^ (m : ℕ))
    let w' := (characterStar χ * w) ^ (m : ℕ) / characterStar ξ
    let Δ := fun p : Nat.Primes => (m : ℝ) * principalAngle w p - principalAngle w' p
    let c := Circle.exp (-(∑' p : Nat.Primes, Δ p * valuationMean p))
    AdmissiblePhase w' ∧
      (∀ p : Nat.Primes, ¬ p.val ∣ (χ.level : ℕ) → ∃ k : ℤ,
        Δ p = (k : ℝ) * (2 * Real.pi)) ∧
      Summable (fun p : Nat.Primes =>
        if ¬ p.val ∣ (χ.level : ℕ) ∧ Δ p ≠ 0 then (p.val : ℝ)⁻¹ else 0) ∧
      Summable (fun p : Nat.Primes => |Δ p * valuationMean p|) ∧
      ∀ᵐ z ∂residueHaar, ∀ h : ℤ,
        (localFactorPath χ w z h) ^ (m : ℕ) = c * localFactorPath ξ w' z h

/-- Normalize the moving prediction, retaining the actual residue and
position and absorbing the deterministic correction into the uniform
constant coefficient of the polynomial. -/
def normalizeMovingPredictionStatement : Prop :=
  ∀ (b m : Positive) (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (ρ : ProbabilityMeasure Circle),
    AdmissiblePhase w → ρ ∈ circleNoise →
    stabilizer ρ = {z | z ^ (m : ℕ) = 1} →
    letI : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
    let ξ := PrimitivePartsSpec.primitiveModel (χ.character ^ (m : ℕ))
    let w' := (characterStar χ * w) ^ (m : ℕ) / characterStar ξ
    let ρ' := ρ.map (fun z => z ^ (m : ℕ))
    let Y := poweredPhaseMarkedLaw χ w (PolynomialSpec.polynomialPhasePositionLaw d β) ρ
    let a := PhaseModelData.moving (m * b) ξ w' d ((m : ℝ) * β) ρ'
    IsAdmissiblePhaseModel a ∧
      Y.map (fun x => (x.1, x.2.1, powerPath (m : ℕ) x.2.2)) =
        poweredPhaseMarkedLaw ξ w' (PolynomialSpec.polynomialPhasePositionLaw d ((m : ℝ) * β)) ρ' ∧
      liftMarkedPhase b Y = phaseModelMarkedLaw a ∧
      powerIndex (phaseModelLaw a) = (m : ℕ) * (b : ℕ)

def normalizeFullNoisePredictionStatement : Prop :=
  ∀ (b : Positive) (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (ρ : ProbabilityMeasure Circle),
    AdmissiblePhase w → stabilizer ρ = Set.univ →
    liftMarkedPhase b
      (poweredPhaseMarkedLaw χ w (PolynomialSpec.polynomialPhasePositionLaw d β) ρ) =
      phaseModelMarkedLaw .haar

/-- A fixed prediction already has the trivial stabilizer, so its lift order
is unchanged. -/
def normalizeFixedPredictionStatement : Prop :=
  ∀ (b : Positive) (χ : ModelCharacter) (w : Phase) (t : ℝ) (η : Circle),
    AdmissiblePhase w → η ∈ cutoffClusterSet (fixedPhaseCentre w t) →
    let ρ : ProbabilityMeasure Circle := ⟨Measure.dirac 1, inferInstance⟩
    stabilizer ρ = {1} ∧
      IsAdmissiblePhaseModel (.fixed b χ w t η) ∧
      powerIndex (phaseModelLaw (.fixed b χ w t η)) = (b : ℕ)

end
end ComplexShiftLimits.NormalizePowerSpec
