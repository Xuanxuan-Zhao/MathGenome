import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopCoordinates
import Mathlib.NumberTheory.Padics.PadicVal.Defs

open MeasureTheory

namespace ComplexShiftLimits.FrozenDataSpec

noncomputable section

/-- Freeze the last binomial coefficient, keeping all lower coefficients. -/
def frozenPhasePath (k : ℕ) (τ : Circle) (A : Fin k → Circle) : ShiftSpec.Path Circle :=
  TopCoordinatesSpec.binomialPhase (Fin.snoc A τ)

/-- The lower coefficients are independent Haar phases. The position in this
input is a dummy coordinate used by the marked-law construction and is discarded
in the observed law. -/
def frozenPhaseInputLaw (k : ℕ) (τ : Circle) :
    ProbabilityMeasure (ℝ × ShiftSpec.Path Circle) :=
  let lower : ProbabilityMeasure (Fin k → Circle) :=
    ⟨Measure.pi (fun _ => (ShiftLimits.ProcessSpec.circleHaar : Measure Circle)), inferInstance⟩
  lower.map (fun A => (0, frozenPhasePath k τ A))

/-- The canonical observed model at a specified label. Its parameters may be
the normalized ones, with the degree-zero point noise absorbed into the label.
The residue used in the phase and radius is the same draw. -/
def frozenComplexLaw (B : Set Nat.Primes) (a : RadialSpec.RadialLogWeights B) (ℓ : ℝ)
    (r : ShiftSpec.Positive) (χ : ResidueSpec.ModelCharacter) (w : ShiftSpec.Phase)
    (k : ℕ) (τ : Circle) (ρ : ProbabilityMeasure Circle) : ShiftSpec.ProcessLaw ℂ :=
  (ComplexModelSpec.radialPhaseMarkedLaw B a ℓ
    (PhaseModelSpec.liftMarkedPhase r
      (PhaseModelSpec.poweredPhaseMarkedLaw χ w (frozenPhaseInputLaw k τ) ρ))).map
        (fun x => x.2.2)

/-- The probability law of a deterministic circle innovation. -/
def pointNoise (v : Circle) : ProbabilityMeasure Circle :=
  ⟨Measure.dirac v, inferInstance⟩

open Classical in
/-- Absorb point noise into the invariant label in degree zero. -/
def normalizeFrozenPhase (k : ℕ) (τ : Circle) (ρ : ProbabilityMeasure Circle) :
    Circle × ProbabilityMeasure Circle :=
  if k = 0 then
    if h : ∃ v, ρ = pointNoise v then (τ * h.choose, pointNoise 1) else (τ, ρ)
  else (τ, ρ)

/-- The phase centres accessible at the specified finite radial centre, along
one common sequence of positive cutoffs. -/
def frozenCentreCluster (B : Set Nat.Primes) (a : RadialSpec.RadialLogWeights B)
    (ℓ : ℝ) (w : ShiftSpec.Phase) : Set Circle :=
  {ζ | (ℓ, ζ) ∈ ShiftSpec.cutoffClusterSet
    (fun N => (RadialSpec.radialCentre B a N, ResidueSpec.centreRotation w N))}

open Classical in
/-- The order of the allowed group of phase changes in the realization test. -/
def dyadicRotationOrder (q : ShiftSpec.Positive) (B : Set Nat.Primes) : ℕ :=
  let e := padicValNat 2 (q : ℕ)
  if (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ B then
    if 4 ≤ e then 4 else if e = 2 ∨ e = 3 then 2 else 1
  else 1

/-- The group Γ(q,B) of allowed phase changes, inside the circle. -/
def dyadicRotationGroup (q : ShiftSpec.Positive) (B : Set Nat.Primes) : Subgroup Circle :=
  (powMonoidHom (α := Circle) (dyadicRotationOrder q B)).ker

def frozenPhasePathTopStatement : Prop :=
  ∀ k τ A, TopCoordinatesSpec.topCoefficient (Fin.snoc (n := k) A τ) = τ ∧
    frozenPhasePath k τ A ∈ TopCoordinatesSpec.phasePolynomialFiber k τ

def frozenPhasePathZeroStatement : Prop :=
  ∀ τ A, frozenPhasePath 0 τ A = fun _ => τ

def normalizeFrozenPhasePointStatement : Prop :=
  ∀ τ v, normalizeFrozenPhase 0 τ (pointNoise v) = (τ * v, pointNoise 1)

def frozenPointNoiseWordStatement : Prop :=
  ∀ χ w z τ v (A : Fin 0 → Circle),
    PhaseModelSpec.poweredPhaseWord χ w z (frozenPhasePath 0 τ A) (fun _ => v) =
    PhaseModelSpec.poweredPhaseWord χ w z (frozenPhasePath 0 (τ * v) A) (fun _ => 1)

def memDyadicRotationGroupStatement : Prop :=
  ∀ q B ζ, ζ ∈ dyadicRotationGroup q B ↔ ζ ^ dyadicRotationOrder q B = 1

abbrev frozenPhasePathType := type_of% @frozenPhasePath
abbrev frozenPhaseInputLawType := type_of% @frozenPhaseInputLaw
abbrev frozenComplexLawType := type_of% @frozenComplexLaw
abbrev pointNoiseType := type_of% @pointNoise
abbrev normalizeFrozenPhaseType := type_of% @normalizeFrozenPhase
abbrev frozenCentreClusterType := type_of% @frozenCentreCluster
abbrev dyadicRotationOrderType := type_of% @dyadicRotationOrder
abbrev dyadicRotationGroupType := type_of% @dyadicRotationGroup

end
end ComplexShiftLimits.FrozenDataSpec
