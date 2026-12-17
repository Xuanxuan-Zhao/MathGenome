import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayProjection
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineStrata

namespace ComplexShiftLimits.Companion.FiniteReadingsSpec

open MeasureTheory
open OrdinaryV89 (ProfiniteInt)
open OrdinaryV89.AffineRecords (Factors Phases PositiveRecord)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineFieldsSpec (shiftAt)
open OrdinaryV89.AffineStrataSpec (orbitBase stratum)
open OrdinaryV89.CodingModelSpec (Cutoff)
open ArrayProjectionSpec (completedSpace dilationInvariant reference testField)

/-- Companion Lemma C18.3. One modulus suffices for the decoder's direct residue
input. The individual invariant observables may use the entire record. -/
def finiteReadingsStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (V : PositiveRecord k → ℝ)
    (B : Cutoff) (ε : ℝ),
    Measurable[testField A] V → (∀ y, |V y| ≤ 1) → 0 < ε →
    ∃ (q₀ : ℕ+) (r : ℕ) (a : Fin r → ℕ+) (b : Fin r → ℤ)
      (W : Fin r → PositiveRecord k → ℂ)
      (F : ℝ × Phases k × ZMod q₀.val × (Fin r → ℂ) → ℝ),
      (∀ i, b i ≠ 0 ∧ Measurable[dilationInvariant A] (W i) ∧
        (Set.range (W i)).Finite) ∧
      Measurable F ∧
      let f := fun y : PositiveRecord k =>
        F (A.prefixModel.u y, y.val.2.2.1, ProfiniteInt.residue q₀.val (A.prefixModel.z y),
          fun i => W i (shiftAt A (b i) (A.prefixModel.D (a i) y)))
      Measurable[completedSpace A] f ∧
      (∀ y, |f y| ≤ 1) ∧
      (∫ y, |V y - f y| ^ 2 ∂A.prefixModel.M B) < ε

/-- On the stratum where the selected prime part is `d`, a reading of the
orbit representative has intercept `d * h` when read on the original sample. -/
def orbitReadingOnStratumStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes)
    (a d : ℕ+) (h : ℤ) (W : PositiveRecord k → ℂ),
    h ≠ 0 → Measurable[dilationInvariant A] W →
    ∀ᵐ y ∂reference A, y ∈ stratum A J d →
      W (shiftAt A h (A.prefixModel.D a (orbitBase A J y))) =
        W (shiftAt A ((d.val : ℤ) * h) (A.prefixModel.D a y))

end ComplexShiftLimits.Companion.FiniteReadingsSpec
