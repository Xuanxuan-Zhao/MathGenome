import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexModel

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.ComplexNecessitySpec

open ShiftSpec ResidueSpec RadialSpec PhaseModelSpec ComplexModelSpec

noncomputable section

def badPrimeSet (f : Positive → ℂ) : Set Nat.Primes :=
  {p | f ⟨p.val, p.property.pos⟩ = 0}

def goodPrimeLogs (f : Positive → ℂ) : RadialLogWeights (badPrimeSet f) :=
  fun p => Real.log ‖f ⟨p.val.val, p.val.property.pos⟩‖

open Classical in
/-- Keep the prescribed prime values away from the erased primes. -/
def eraseBadPhase (B : Set Nat.Primes) (w : Phase) : Phase :=
  ofPrimeValues fun n => if ∃ p : B, p.val.val = n then 1 else w n

open Classical in
/-- The fixed phase associated with the complex function on its nonzero support. -/
def supportPhase (f : Positive → ℂ) : Phase :=
  ofPrimeValues fun n =>
    if hn : 0 < n then
      if hf : f ⟨n, hn⟩ = 0 then 1 else
        ⟨f ⟨n, hn⟩ / (‖f ⟨n, hn⟩‖ : ℂ), by
          apply mem_sphere_zero_iff_norm.mpr
          change ‖f (⟨n, hn⟩ : Positive) / (‖f (⟨n, hn⟩ : Positive)‖ : ℂ)‖ = 1
          rw [norm_div, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hf)]⟩
    else 1

open Classical in
def badAngleWeight (B : Set Nat.Primes) (w : Phase) (p : Nat.Primes) : ℝ :=
  if p ∈ B then principalAngle w p * valuationMean p else 0

def badAngleCentre (B : Set Nat.Primes) (w : Phase) : ℝ :=
  ∑' p : Nat.Primes, badAngleWeight B w p

/-- Removing bad-prime angles adds their centre to the local factor on live
sites and subtracts it from the cutoff rotation in the limit. -/
def badPhaseCorrectionStatement : Prop :=
  ∀ (B : Set Nat.Primes) w, Summable (fun p : B => 1 / (p.val.val : ℝ)) → AdmissiblePhase w →
    let w' := eraseBadPhase B w
    let c := badAngleCentre B w
    (∀ p ∈ B, w' p.val = 1) ∧ AdmissiblePhase w' ∧
    Summable (fun p => |badAngleWeight B w p|) ∧
    (∀ χ, ∀ᵐ z ∂residueHaar, z ∈ radialLiveSet B →
      localFactor χ w z = localFactor χ w' z * Circle.exp (-c)) ∧
    Tendsto (fun N : ℕ => centreRotation w' N / centreRotation w N) atTop
      (𝓝 (Circle.exp (-c)))

/-- The output word and both sampling marks have the same law after removing
bad-prime angles, with the compensating adjustment in the fixed branch. -/
def normalizeComplexPhaseStatement : Prop :=
  ∀ B a ℓ (N : ℕ → Positive) phase,
    AdmissibleRadial B a → IsAdmissiblePhaseModel phase →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => radialCentre B a (N j)) atTop (𝓝 ℓ) →
    (match phase with
      | .fixed _ _ w t η => Tendsto (fun j => fixedPhaseCentre w t (N j)) atTop (𝓝 η)
      | _ => True) →
    ∃ phase', complexPhaseParameters B a ℓ phase' ∧
      radialPhaseMarkedLaw B a ℓ (phaseModelMarkedLaw phase) =
        radialPhaseMarkedLaw B a ℓ (phaseModelMarkedLaw phase') ∧
      phase' = match phase with
      | .haar => .haar
      | .fixed r χ w t η =>
          .fixed r χ (eraseBadPhase B w) t (η * Circle.exp (-badAngleCentre B w))
      | .moving r χ w d β ρ => .moving r χ (eraseBadPhase B w) d β ρ

def radialNecessityStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (X : ProcessLaw ℂ),
    IsCompletelyMultiplicative f → IsOrdinaryShiftLimitAlong f N X →
    X ≠ zeroComplexLaw →
    let B := badPrimeSet f
    let a := goodPrimeLogs f
    AdmissibleRadial B a ∧
      (X : Measure (Path ℂ)).real {x | x 0 ≠ 0} = radialDensity B ∧
      0 < radialDensity B ∧
      ∃ ℓ : ℝ, Tendsto (fun j => radialCentre B a (N j)) atTop (𝓝 ℓ)

/-- The drift converges on the original cutoffs. A further extraction of the
support phase supplies the complex model on the very same sampling marks. -/
def complexNecessityStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (X : ProcessLaw ℂ),
    IsCompletelyMultiplicative f → IsOrdinaryShiftLimitAlong f N X →
    X ≠ zeroComplexLaw →
    let B := badPrimeSet f
    let a := goodPrimeLogs f
    AdmissibleRadial B a ∧
      (X : Measure (Path ℂ)).real {x | x 0 ≠ 0} = radialDensity B ∧
      0 < radialDensity B ∧
      ∃ (ℓ : ℝ) (phase raw : PhaseModelData) (σ : ℕ → ℕ),
        Tendsto (fun j => radialCentre B a (N j)) atTop (𝓝 ℓ) ∧
        StrictMono σ ∧
        complexPhaseParameters B a ℓ phase ∧
        IsMarkedShiftLimitAlong (fun _ => (supportPhase f).circleExtend) (N ∘ σ)
          (phaseModelMarkedLaw raw) ∧
        radialPhaseMarkedLaw B a ℓ (phaseModelMarkedLaw raw) =
          radialPhaseMarkedLaw B a ℓ (phaseModelMarkedLaw phase) ∧
        IsMarkedShiftLimitAlong (fun _ => extend f) (N ∘ σ)
          (radialPhaseMarkedLaw B a ℓ (phaseModelMarkedLaw phase)) ∧
        X = complexModelLaw (.nonzero B a ℓ phase)

end
end ComplexShiftLimits.ComplexNecessitySpec
