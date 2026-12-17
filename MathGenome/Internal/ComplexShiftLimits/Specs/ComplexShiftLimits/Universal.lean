import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GenericPhases
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexModel
import Mathlib.Probability.ProductMeasure

open Filter MeasureTheory Set
open scoped Topology

namespace ComplexShiftLimits.UniversalSpec

open ShiftSpec GenericPhasesSpec PhaseModelSpec RadialSpec ComplexModelSpec

noncomputable section

/-- The prescribed prime moduli. Nonprime indices are padding for the
factorization product. -/
def primeModulus (B : Set Nat.Primes) (a : RadialLogWeights B) (p : ℕ) : ℝ :=
  open Classical in
  if hp : p.Prime then
    if hb : (⟨p, hp⟩ : Nat.Primes) ∈ B then 0 else Real.exp (a ⟨⟨p, hp⟩, hb⟩)
  else 1

/-- The fixed completely multiplicative function with the prescribed radii
and the chosen prime phases. -/
def radialAssignment (B : Set Nat.Primes) (a : RadialLogWeights B)
    (v : PrimeAssignment) (n : Positive) : ℂ :=
  (((n : ℕ).factorization.prod (fun p k => primeModulus B a p ^ k) : ℝ) : ℂ) *
    (assignedPhase v (n : ℕ) : ℂ)

def radialAssignmentDataStatement : Prop :=
  open Classical in
  ∀ B (a : RadialLogWeights B) (v : PrimeAssignment),
    IsCompletelyMultiplicative (radialAssignment B a v) ∧
    ∀ p : Nat.Primes, ‖radialAssignment B a v ⟨p.val, p.property.pos⟩‖ =
      if hp : p ∈ B then 0 else Real.exp (a ⟨p, hp⟩)

/-- Cluster points through cutoffs in the specified unbounded set. -/
def restrictedCluster {E : Type*} [TopologicalSpace E]
    (S : Set Positive) (x : Positive → E) : Set E :=
  {y | MapClusterPt y (atTop ⊓ 𝓟 S) x}

def radialCentres (S : Set Positive) (B : Set Nat.Primes) (a : RadialLogWeights B) : Set ℝ :=
  restrictedCluster S fun N => radialCentre B a N

/-- The radial moving models use the normalization at bad primes from
the complex classification. -/
def IsRadialMovingOrHaar (B : Set Nat.Primes) (p : PhaseModelData) : Prop :=
  IsMovingOrHaar p ∧
    match p with
    | .moving _ _ w _ _ _ => ∀ q ∈ B, w q.val = 1
    | _ => True

def HasNegativeDrift (S : Set Positive) (B : Set Nat.Primes) (a : RadialLogWeights B) : Prop :=
  ∃ N : ℕ → Positive, StrictMono N ∧ (∀ j, N j ∈ S) ∧
    Tendsto (fun j => radialCentre B a (N j)) atTop atBot

def radialTargetLaws (S : Set Positive) (B : Set Nat.Primes) (a : RadialLogWeights B) :
    Set (ProcessLaw ℂ) :=
  {X | (∃ ℓ ∈ radialCentres S B a, ∃ p, IsRadialMovingOrHaar B p ∧
      X = complexModelLaw (.nonzero B a ℓ p)) ∨
    (HasNegativeDrift S B a ∧ X = zeroComplexLaw)}

def RealizesRadialModels (S : Set Positive) (B : Set Nat.Primes)
    (a : RadialLogWeights B) (v : PrimeAssignment) : Prop :=
  let f := radialAssignment B a v
  ∀ ℓ ∈ radialCentres S B a, ∀ p, IsRadialMovingOrHaar B p →
    ∃ N : ℕ → Positive, StrictMono N ∧ (∀ j, N j ∈ S) ∧
      Tendsto (fun j => radialCentre B a (N j)) atTop (𝓝 ℓ) ∧
      IsMarkedShiftLimitAlong (fun _ => extend f) N
        (radialPhaseMarkedLaw B a ℓ (phaseModelMarkedLaw p))

def RadiallyUniversal (S : Set Positive) (B : Set Nat.Primes)
    (a : RadialLogWeights B) (v : PrimeAssignment) : Prop :=
  RealizesRadialModels S B a v ∧
  restrictedCluster S (empiricalLaw (extend (radialAssignment B a v))) = radialTargetLaws S B a

def radialGenericRealizationStatement : Prop :=
  ∀ (S : Set Positive), (∀ D : Positive, ∃ N ∈ S, D < N) →
    ∀ B (a : RadialLogWeights B), AdmissibleRadial B a →
    let U := {v | RadiallyUniversal S B a v ∧ RadiallyUniversal univ B a v}
    Dense U ∧ U ∈ residual PrimeAssignment

def productHaar : Measure PrimeAssignment :=
  Measure.infinitePi fun _ => (ShiftLimits.ProcessSpec.circleHaar : Measure Circle)

def almostSureHaarStatement : Prop :=
  ∀ᵐ v ∂productHaar, Tendsto (markedEmpiricalLaw (assignedPhase v).circleExtend) atTop
    (𝓝 (phaseModelMarkedLaw .haar))

def zeroLimitIffNegativeDriftStatement : Prop :=
  ∀ B (a : RadialLogWeights B) (v : PrimeAssignment) (N : ℕ → Positive),
    AdmissibleRadial B a → Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (IsOrdinaryShiftLimitAlong (radialAssignment B a v) N zeroComplexLaw ↔
      Tendsto (fun j => radialCentre B a (N j)) atTop atBot)

def movingRealizationNullStatement : Prop :=
  productHaar {v | ∀ r χ w d β ρ, IsAdmissiblePhaseModel (.moving r χ w d β ρ) →
    phaseModelLaw (.moving r χ w d β ρ) ∈ shiftLimitSet (assignedPhase v).circleExtend} = 0

def circleGenericRealizationStatement : Prop := genericRealizationStatement

abbrev radialAssignmentType := type_of% @radialAssignment

end
end ComplexShiftLimits.UniversalSpec
