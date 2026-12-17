import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CorrectionLimit

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.CommonLiveSpec

open ShiftSpec ResidueSpec PowerCorrectionSpec CorrectionLimitSpec

noncomputable section
open Classical

/-- The unit part of a correction, set to one at an erased site. -/
def unitPart (v : ℂ) : Circle :=
  if hv : v = 0 then 1 else
    ⟨v / (‖v‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hv))⟩

/-- The correction values, their unit parts, and the common live indicator at one site. -/
def observe {s : ℕ} (v : Fin s → ℂ) : (Fin s → ℂ × Circle) × Bool :=
  (fun i => (v i, unitPart (v i)), decide (∀ i, v i ≠ 0))

def positiveStatement : Prop :=
  ∀ {s : ℕ} (B : Fin s → Set Nat.Primes) (J : Fin s → PrimePowerTable),
    (∀ i, IsPowerCorrection (B i) (J i)) →
    (∀ i, Summable (fun p : B i => 1 / (p.val.val : ℝ))) →
    ∀ h : ℤ, 0 < residueHaar.real {z | ∀ i, residueCorrection (J i) (translate h z) ≠ 0}

/-- One finite list of residues of the starting point determines all capped readings,
including the readings at translated sites. -/
def readingStatement : Prop :=
  ∀ {s : ℕ} (J : Fin s → PrimePowerTable) (D K : ℕ),
    ∃ F : ((p : primesThrough D) → ZMod (p.val.val ^ K)) → ℤ →
        (Fin s → ℂ × Circle) × Bool,
      ∀ z h, F (fun p => residue (p.val.val ^ K) z) h =
        observe (fun i => cappedCorrection (J i) D K (translate h z))

/-- The same caps approximate all entries at all sites of the window, both for Haar
and for the ordinary cutoff law. The mismatch event thus includes errors in either
the unit parts or the common live indicator. -/
def approximationStatement : Prop :=
  ∀ {s : ℕ} (B : Fin s → Set Nat.Primes) (J : Fin s → PrimePowerTable),
    (∀ i, IsPowerCorrection (B i) (J i)) →
    (∀ i, Summable (fun p : B i => 1 / (p.val.val : ℝ))) →
    ∀ (H : Finset ℤ) {ε : ℝ}, 0 < ε →
      ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ K₀ : ℕ, ∀ K ≥ K₀,
        (∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
          (uniformPrefix ⟨N, hN⟩ : Measure ℕ).real
            {n | ∃ h ∈ H, observe (fun i => shiftedCorrection (J i) h n) ≠
              observe (fun i => cappedCorrection (J i) D K (translate h (n : ProfiniteInt)))}
            < ε) ∧
        residueHaar.real
          {z | ∃ h ∈ H, observe (fun i => residueCorrection (J i) (translate h z)) ≠
            observe (fun i => cappedCorrection (J i) D K (translate h z))} < ε

abbrev unitPartType := type_of% @unitPart
abbrev observeType := type_of% @observe

end
end ComplexShiftLimits.CommonLiveSpec
