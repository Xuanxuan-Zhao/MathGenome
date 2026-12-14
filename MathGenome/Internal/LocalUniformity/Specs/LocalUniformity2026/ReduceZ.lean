import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSecondPoisson

namespace LocalUniformity.Eisenstein.ReduceZSpec

open Set
open scoped ContDiff
open FixedSpec RowsSpec FirstPoissonSpec

noncomputable section

/-- The enlarged test interval in the shorter-row supremum. -/
def shorterWindow (I : CompactRatios) : CompactRatios where
  lower := I.lower / 16
  upper := 4 * I.upper
  lower_pos := by linarith [I.lower_pos]
  lower_le_upper := by linarith [I.lower_pos, I.lower_le_upper]

/-- The length constraints of the shorter-row family, including the
non-increase of the row length divided by the target scale. -/
def ShorterParameters (H L F totalScale H' X' F' : ℝ) : Prop :=
  1 ≤ H' ∧ 1 ≤ X' ∧ 1 ≤ F' ∧
  H' ≤ H * L / (totalScale * F) ∧ X' * F' ≤ L ∧
  H' / (X' * F') ≤ H / totalScale

def shorterEnergies {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (I : CompactRatios) (S : Set (Ideal Integer)) (m : ℕ)
    (H L F totalScale : ℝ) : Set ℝ :=
  {a | ∃ (ξ : Character M hm) (W : ℝ → ℂ) (H' X' F' : ℝ),
    ShorterParameters H L F totalScale H' X' F' ∧
    smoothSupported (shorterWindow I) W ∧ HasCjBound m univ W 1 ∧
    a = energyValue S ξ W (shorterWindow I).upper H' X' F' / (X' * F')}

def shorterSupremumType : Type :=
  ∀ {M : NonzeroIdeal} {hm : M.val ≤ principal 3},
    CompactRatios → Set (Ideal Integer) → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ

/-- The supremum of the normalized shorter energies. The real supremum
of the empty set is zero. -/
def shorterSupremumValue : shorterSupremumType :=
  fun {M} {hm} I S m H L F totalScale =>
    sSup (shorterEnergies (M := M) (hm := hm) I S m H L F totalScale)

/-- The estimate after the second Poisson summation, before transferring
back to the original energy. -/
def quadraticBoundStatement : Prop :=
  ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∀ (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ cI C₀ : ℝ),
    BandlimitedMajorant Φ f CΦ → max 1 (4 * CΦ * I.upper ^ 2) ≤ cI →
    1 ≤ C₀ → ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ (D H L F totalScale : ℝ), 2 ≤ D → 1 ≤ H → 1 ≤ L → 1 ≤ F →
        H ≤ totalScale → L * F ≤ totalScale → totalScale ≤ D ^ C₀ →
      ∀ (ξ : Character M hm) (U : ℝ → ℂ) (B : ℝ),
        ContDiff ℝ ∞ U → Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
        0 ≤ B → HasCjBound (2 * m + 4) univ U B →
        quadraticFormValue S ξ Φ U I.upper cI totalScale H L F ≤
          K * D ^ ε * totalScale *
            (1 + shorterSupremumValue (M := M) (hm := hm) I S m H L F totalScale) * B ^ 2

/-- The shorter-row transfer estimate. The derivative bound includes order
zero, and the constant is uniform in all moving lengths and test functions. -/
def transferStatement : Prop :=
  ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∀ (C₀ : ℝ), 1 ≤ C₀ → ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ (D H L F totalScale : ℝ), 2 ≤ D → 1 ≤ H → 1 ≤ L → 1 ≤ F →
        H ≤ totalScale → L * F ≤ totalScale → totalScale ≤ D ^ C₀ →
      ∀ (ξ : Character M hm) (W : ℝ → ℂ) (B : ℝ),
        smoothSupported I W → 0 ≤ B → HasCjBound (4 * m + 12) univ W B →
        energyValue S ξ W I.upper H L F ≤ K * D ^ ε * totalScale *
          (1 + shorterSupremumValue (M := M) (hm := hm) I S m H L F totalScale) * B ^ 2

end
end LocalUniformity.Eisenstein.ReduceZSpec
