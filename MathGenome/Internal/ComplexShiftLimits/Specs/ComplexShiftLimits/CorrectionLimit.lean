import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerCorrection
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueSampling

open Filter MeasureTheory Set
open scoped Topology

namespace ComplexShiftLimits.CorrectionLimitSpec

open PowerCorrectionSpec ResidueSpec ShiftSpec

noncomputable section
open Classical

/-- Read the valuation up to and including the cap, also when the local coordinate is zero. -/
def cappedValuation (p : Nat.Primes) (K : ℕ) (z : ProfiniteInt) : ℕ :=
  if (K : WithTop ℤ) ≤ extendedValuation p z then K else valuation p z

def cappedCorrection (J : PrimePowerTable) (D K : ℕ) (z : ProfiniteInt) : ℂ :=
  ∏ p ∈ primesThrough D, J p (cappedValuation p K z)

def correctionTail (B : Set Nat.Primes) (D : ℕ) : ℝ :=
  (∑' p : {p : B // D < p.val.val}, 1 / (p.val.val.val : ℝ)) +
  (∑' p : {p : Nat.Primes // D < p.val}, 1 / (p.val.val : ℝ)^2)

def capError (D K : ℕ) : ℝ :=
  ∑ p ∈ primesThrough D, 1 / (p.val : ℝ)^K

def shiftedCorrection (J : PrimePowerTable) (h : ℤ) (n : ℕ) : ℂ :=
  extend (extendPrimePowers J) ((n : ℤ) + h)

def observation (v : ℂ) : ℂ × Bool := (v, decide (v ≠ 0))

def finiteProductStatement : Prop :=
  ∀ (B : Set Nat.Primes) (J : PrimePowerTable),
    IsPowerCorrection B J → Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    ∀ᵐ z ∂residueHaar, ∀ h : ℤ, ∃ s : Finset Nat.Primes,
      (∀ p ∉ s, J p (valuation p (translate h z)) = 1) ∧
      residueCorrection J (translate h z) = ∏ p ∈ s, J p (valuation p (translate h z))

def cappedValuationReadingStatement : Prop :=
  ∀ (p : Nat.Primes) (K : ℕ), ∃ F : ZMod (p.val ^ K) → ℕ,
    ∀ z, F (residue (p.val ^ K) z) = cappedValuation p K z

def cappedCorrectionReadingStatement : Prop :=
  ∀ (J : PrimePowerTable) (D K : ℕ),
    ∃ F : ((p : primesThrough D) → ZMod (p.val.val ^ K)) → ℂ,
      ∀ z, F (fun p => residue (p.val.val ^ K) z) = cappedCorrection J D K z

/-- The tail event excludes nonpositive arguments, where the correction is set to one. -/
def arithmeticTailStatement : Prop :=
  ∀ (B : Set Nat.Primes), Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    ∀ (D : ℕ) (h : ℤ) (N : Positive),
      (uniformPrefix N : Measure ℕ).real
        {n | 0 < (n : ℤ) + h ∧ ∃ p : Nat.Primes, D < p.val ∧
          p.val ^ (if p ∈ B then 1 else 2 : ℕ) ∣ ((n : ℤ) + h).toNat}
        ≤ correctionTail B D + (h.natAbs : ℝ) / (N.val : ℝ)

def arithmeticApproximationStatement : Prop :=
  ∀ (B : Set Nat.Primes) (J : PrimePowerTable),
    IsPowerCorrection B J → Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    ∀ (D K : ℕ) (h : ℤ) (N : Positive),
      (uniformPrefix N : Measure ℕ).real
        {n | observation (shiftedCorrection J h n) ≠
          observation (cappedCorrection J D K (translate h (n : ProfiniteInt)))}
        ≤ correctionTail B D + capError D K + (h.natAbs : ℝ) / (N.val : ℝ)

def haarApproximationStatement : Prop :=
  ∀ (B : Set Nat.Primes) (J : PrimePowerTable),
    IsPowerCorrection B J → Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    ∀ (D K : ℕ) (h : ℤ),
      residueHaar.real
        {z | observation (residueCorrection J (translate h z)) ≠
          observation (cappedCorrection J D K (translate h z))}
        ≤ correctionTail B D + capError D K

def jointApproximationStatement : Prop :=
  ∀ (B : Set Nat.Primes) (J : PrimePowerTable),
    IsPowerCorrection B J → Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    ∀ (H : Finset ℤ) {ε : ℝ}, 0 < ε →
      ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ K₀ : ℕ, ∀ K ≥ K₀,
        (∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
          (uniformPrefix ⟨N, hN⟩ : Measure ℕ).real
            {n | ∃ h ∈ H, observation (shiftedCorrection J h n) ≠
              observation (cappedCorrection J D K (translate h (n : ProfiniteInt)))} < ε) ∧
        residueHaar.real {z | ∃ h ∈ H, observation (residueCorrection J (translate h z)) ≠
            observation (cappedCorrection J D K (translate h z))} < ε

def liveDensityStatement : Prop :=
  ∀ (B : Set Nat.Primes) (J : PrimePowerTable),
    IsPowerCorrection B J → Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    0 < correctionDensity J ∧ ∀ h : ℤ,
      residueHaar.real {z | residueCorrection J (translate h z) ≠ 0} = correctionDensity J ∧
      Tendsto (fun N : ℕ =>
        if hN : 0 < N then
          (uniformPrefix ⟨N, hN⟩ : Measure ℕ).real {n | shiftedCorrection J h n ≠ 0}
        else 0) atTop (𝓝 (correctionDensity J))

def logTightnessStatement : Prop :=
  ∀ (B : Set Nat.Primes) (J : PrimePowerTable),
    IsPowerCorrection B J → Summable (fun p : B => 1 / (p.val.val : ℝ)) →
    ∀ (H : Finset ℤ) {ε : ℝ}, 0 < ε → ∃ M : ℝ,
      ∀ N : Positive, (uniformPrefix N : Measure ℕ).real
        {n | ∃ h ∈ H, shiftedCorrection J h n ≠ 0 ∧
          M < |Real.log ‖shiftedCorrection J h n‖|} < ε

def squarefreeCorrection : PrimePowerTable := fun _ ν => if ν ≤ 1 then 1 else 0

def squarefreeCorrectionStatement : Prop :=
  IsPowerCorrection ∅ squarefreeCorrection ∧
    ∀ n : Positive, extendPrimePowers squarefreeCorrection n =
      if Squarefree n.val then 1 else 0

/-- A bad prime with a nonzero higher entry is live at that exact valuation.
The local mass here is the contribution of that exponent to the density factor. -/
def revivalStatement : Prop :=
  ∀ (B : Set Nat.Primes) (J : PrimePowerTable) (p : Nat.Primes) (ν : ℕ),
    IsPowerCorrection B J → p ∈ B → 2 ≤ ν → J p ν ≠ 0 →
    extendPrimePowers J ⟨p.val, p.property.pos⟩ = 0 ∧
    extendPrimePowers J (⟨p.val, p.property.pos⟩ ^ ν) ≠ 0 ∧
    ∀ h : ℤ,
      0 < residueHaar.real {z | valuation p (translate h z) = ν}

abbrev cappedValuationType := type_of% @cappedValuation
abbrev cappedCorrectionType := type_of% @cappedCorrection
abbrev correctionTailType := type_of% @correctionTail
abbrev capErrorType := type_of% @capError
abbrev shiftedCorrectionType := type_of% @shiftedCorrection
abbrev observationType := type_of% @observation
abbrev squarefreeCorrectionType := type_of% @squarefreeCorrection

end
end ComplexShiftLimits.CorrectionLimitSpec
