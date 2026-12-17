import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Radial
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel

open MeasureTheory

namespace ComplexShiftLimits.PowerCorrectionSpec

noncomputable section

open ShiftSpec (Positive Phase Path MarkedLaw ProcessLaw)
open ResidueSpec (ProfiniteInt valuation translate)
open RadialSpec (RadialLogWeights)
open PhaseModelSpec (PhaseModelData MarkedPhaseSample)

abbrev PrimePowerTable := Nat.Primes → ℕ → ℂ

def badPrimes (f : Positive → ℂ) : Set Nat.Primes :=
  {p | f ⟨p.val, p.property.pos⟩ = 0}

open Classical in
def canonicalLogWeight (f : Positive → ℂ) (p : Nat.Primes) : ℝ :=
  if p ∈ badPrimes f then 0 else Real.log ‖f ⟨p.val, p.property.pos⟩‖

open Classical in
def canonicalPrimePhase (f : Positive → ℂ) (p : Positive) : Circle :=
  if hp : f p = 0 then 1 else
    ⟨f p / (‖f p‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hp))⟩

def canonicalPhase (f : Positive → ℂ) : Phase :=
  ShiftSpec.ofPrimeValues fun n =>
    if hn : 0 < n then canonicalPrimePhase f ⟨n, hn⟩ else 1

/-- The nonvanishing part removed from a prime-power value. -/
def radialPhasePower (a : Nat.Primes → ℝ) (g : Phase) (p : Nat.Primes) (ν : ℕ) : ℂ :=
  (Real.exp ((ν : ℝ) * a p) : ℂ) * (g p.val : ℂ)^ν

def canonicalCorrection (f : Positive → ℂ) : PrimePowerTable :=
  fun p ν => f (⟨p.val, p.property.pos⟩ ^ ν) /
    radialPhasePower (canonicalLogWeight f) (canonicalPhase f) p ν

/-- Multiplicative extension from the prime-power entries, with empty product at one. -/
def extendPrimePowers (J : PrimePowerTable) (n : Positive) : ℂ :=
  (n : ℕ).factorization.prod fun p ν =>
    if hp : p.Prime then J ⟨p, hp⟩ ν else 1

open Classical in
def IsPowerCorrection (B : Set Nat.Primes) (J : PrimePowerTable) : Prop :=
  (∀ p, J p 0 = 1) ∧ ∀ p, J p 1 = if p ∈ B then 0 else 1

def residueCorrection (J : PrimePowerTable) (z : ProfiniteInt) : ℂ :=
  ∏' p : Nat.Primes, J p (valuation p z)

open Classical in
def correctionLocalDensity (J : PrimePowerTable) (p : Nat.Primes) : ℝ :=
  (1 - 1 / (p.val : ℝ)) *
    ∑' ν : ℕ, if J p ν ≠ 0 then ((p.val : ℝ)⁻¹)^ν else 0

def correctionDensity (J : PrimePowerTable) : ℝ :=
  ∏' p : Nat.Primes, correctionLocalDensity J p

structure PowerCorrectionModelData where
  bad : Set Nat.Primes
  logWeight : Nat.Primes → ℝ
  correction : PrimePowerTable
  drift : ℝ
  phase : PhaseModelData

def allPrimeLogWeights (a : Nat.Primes → ℝ) : RadialLogWeights ∅ :=
  fun p => a p.val

def correctionCentre (a : Nat.Primes → ℝ) (N : Positive) : ℝ :=
  RadialSpec.radialCentre ∅ (allPrimeLogWeights a) (N : ℕ)

/-- The fixed-frequency branch uses one sequence for both centres. -/
def IsAdmissiblePowerCorrectionModel (d : PowerCorrectionModelData) : Prop :=
  Summable (fun p : d.bad => 1 / (p.val.val : ℝ)) ∧
  Summable (fun p : {p : Nat.Primes // p ∉ d.bad} =>
    min 1 ((d.logWeight p.val)^2) / (p.val.val : ℝ)) ∧
  (∀ p ∈ d.bad, d.logWeight p = 0) ∧ IsPowerCorrection d.bad d.correction ∧
  PhaseModelSpec.IsAdmissiblePhaseModel d.phase ∧
  match d.phase with
  | .fixed _ _ w t η =>
      (d.drift, η) ∈ ShiftSpec.cutoffClusterSet
        (fun N => (correctionCentre d.logWeight N, PhaseModelSpec.fixedPhaseCentre w t N))
  | .haar | .moving .. => d.drift ∈ ShiftSpec.cutoffClusterSet (correctionCentre d.logWeight)

def correctionMultiplier (a : Nat.Primes → ℝ) (J : PrimePowerTable)
    (ℓ : ℝ) (z : ProfiniteInt) : ℂ :=
  residueCorrection J z * (Real.exp ℓ : ℂ) *
    (RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights a) z : ℂ)

def powerCorrectionWord (d : PowerCorrectionModelData)
    (z : ProfiniteInt) (Y : Path Circle) : Path ℂ :=
  fun h => correctionMultiplier d.logWeight d.correction d.drift (translate h z) * (Y h : ℂ)

def powerCorrectionMarkedLaw (d : PowerCorrectionModelData) : MarkedLaw ℂ :=
  (PhaseModelSpec.phaseModelMarkedLaw d.phase).map
    (fun x => (x.1, x.2.1, powerCorrectionWord d x.1 x.2.2))

def powerCorrectionLaw (d : PowerCorrectionModelData) : ProcessLaw ℂ :=
  (powerCorrectionMarkedLaw d).map (fun x => x.2.2)

def canonicalLogWeightBadStatement : Prop :=
  ∀ f p, p ∈ badPrimes f → canonicalLogWeight f p = 0

def canonicalPhasePrimeStatement : Prop :=
  ∀ (f : Positive → ℂ) (p : Nat.Primes),
    (canonicalPhase f p.val : ℂ) =
      if f ⟨p.val, p.property.pos⟩ = 0 then 1
      else f ⟨p.val, p.property.pos⟩ / (‖f ⟨p.val, p.property.pos⟩‖ : ℂ)

def canonicalCorrectionConditionsStatement : Prop :=
  ∀ (f : Positive → ℂ), f 1 = 1 →
    IsPowerCorrection (badPrimes f) (canonicalCorrection f)

def extendPrimePowersOneStatement : Prop :=
  ∀ J, extendPrimePowers J 1 = 1

def extendPrimePowersMultiplicativeStatement : Prop :=
  ∀ J, ShiftSpec.IsMultiplicative (extendPrimePowers J)

def extendPrimePowersAtStatement : Prop :=
  ∀ (J : PrimePowerTable) (p : Nat.Primes) (ν : ℕ), J p 0 = 1 →
    extendPrimePowers J (⟨p.val, p.property.pos⟩ ^ ν) = J p ν

def primePowerReconstructionStatement : Prop :=
  ∀ (f : Positive → ℂ), f 1 = 1 → ShiftSpec.IsMultiplicative f →
    f = extendPrimePowers
      (fun p ν => canonicalCorrection f p ν *
        radialPhasePower (canonicalLogWeight f) (canonicalPhase f) p ν)

def measurableResidueCorrectionStatement : Prop :=
  ∀ J, Measurable (residueCorrection J)

def measurablePowerCorrectionSampleStatement : Prop :=
  ∀ d, Measurable (fun x : MarkedPhaseSample =>
    (x.1, x.2.1, powerCorrectionWord d x.1 x.2.2))

abbrev PrimePowerTableType := type_of% PrimePowerTable
abbrev badPrimesType := type_of% @badPrimes
abbrev canonicalLogWeightType := type_of% @canonicalLogWeight
abbrev canonicalPrimePhaseType := type_of% @canonicalPrimePhase
abbrev canonicalPhaseType := type_of% @canonicalPhase
abbrev radialPhasePowerType := type_of% @radialPhasePower
abbrev canonicalCorrectionType := type_of% @canonicalCorrection
abbrev extendPrimePowersType := type_of% @extendPrimePowers
abbrev IsPowerCorrectionType := type_of% @IsPowerCorrection
abbrev residueCorrectionType := type_of% @residueCorrection
abbrev correctionLocalDensityType := type_of% @correctionLocalDensity
abbrev correctionDensityType := type_of% @correctionDensity
abbrev PowerCorrectionModelDataType := type_of% PowerCorrectionModelData
abbrev powerCorrectionModelDataValue : Type := PowerCorrectionModelData
abbrev allPrimeLogWeightsType := type_of% @allPrimeLogWeights
abbrev correctionCentreType := type_of% @correctionCentre
abbrev IsAdmissiblePowerCorrectionModelType := type_of% @IsAdmissiblePowerCorrectionModel
abbrev correctionMultiplierType := type_of% @correctionMultiplier
abbrev powerCorrectionWordType := type_of% @powerCorrectionWord
abbrev powerCorrectionMarkedLawType := type_of% @powerCorrectionMarkedLaw
abbrev powerCorrectionLawType := type_of% @powerCorrectionLaw

end
end ComplexShiftLimits.PowerCorrectionSpec
