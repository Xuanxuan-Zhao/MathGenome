import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrimeTable
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.UnknownPhases

namespace ComplexShiftLimits.Companion.PhaseConcentrationSpec

open Filter MeasureTheory
open OrdinaryV89
open CodingBackgroundSpec CodingModelSpec CodingObservableSpec CodingPhaseSpec
open CodingPhaseSingleSpec CodingRowsSpec CodingTableSpec CodingTestsSpec

noncomputable section

universe u

/-- Given the background alone, the three test families have independent uniform phases. -/
def backgroundLawStatement : Prop := ShiftLimits.Coding.UnknownPhasesSpec.backgroundLawStatement.{u}

/-- The first estimate, with the array allowed to depend on the actual message. -/
def firstStatement : Prop := ShiftLimits.Coding.UnknownPhasesSpec.firstStatement.{u}

/-- The intersection estimate with normalization `dvt/(NP)` for every row. -/
def pairStatement : Prop := ShiftLimits.Coding.UnknownPhasesSpec.pairStatement.{u}

/-- The centered test weight evaluated on the rows of step `d*v`. The second family
is nonempty at every allowed table for sufficiently large `N`. -/
def crossStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : Table κ N) (T : Cutoff) (A A' : TestFamily), A ≠ A' →
        ∀ (d : ℕ) (hd : 0 < d), d ∈ insert 1 E →
        letI : NeZero (N * scale a) := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
        letI : NeZero d := ⟨hd.ne'⟩
        ∃ hA' : (FamilyAt B a A').Nonempty,
          ∀ f : ↥(FamilyAt B a A) → Word a Ω,
            (∀ v, ReadableWord V a hκ (f v)) →
            (∀ v y i, |f v y i| ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ)) →
            (∫ y, |crossAverage M.toPrefixData (FamilyAt B a A) (FamilyAt B a A')
              hA' (N * scale a) d f y| ∂M.M (longCutoff a T)) ≤ ε

/-- Centered test weighting of an array dominated by the block weight times the
weight from the final internal family `D_h`. -/
def weightedStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : Table κ N) (C : CodingCodeSpec.Block M ⟨N, hN⟩)
        (A : TestFamily),
        letI : NeZero (N * scale a) := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
        let D := CodingTableSpec.D a (CodingPropagationSpec.lastLevel hκ)
        ∃ (hA : (FamilyAt B a A).Nonempty) (hD : D.Nonempty),
          ∀ f : Word a Ω, ReadableWord V a hκ f →
            (∀ y i, |f y i| ≤ 2 * CodingCodeSpec.blockWeight C (M.z y + (i.val : ProfiniteInt)) *
              primeWeight ℝ D hD (M.z y + (i.val : ProfiniteInt))) →
            (∫ y, |intervalAverage ℝ (N * scale a) (fun i =>
              (primeWeight ℝ (FamilyAt B a A) hA (M.z y + (i.val : ProfiniteInt)) - 1) * f y i)|
              ∂M.M (longCutoff a C.T)) ≤ ε

/-- The first estimate with the larger bound used in the concentration argument. -/
def firstLargeStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ H : ℝ, 0 < H →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : Table κ N) (T : Cutoff) (A : TestFamily)
        (d : ℕ) (hd : 0 < d), d ∈ insert 1 E →
        letI : NeZero (N * scale a) := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
        letI : NeZero d := ⟨hd.ne'⟩
        ∀ f : ↥(FamilyAt B a A) → Word a Ω,
          (∀ v, ReadableWord V a hκ (f v)) →
          (∀ v y i, |f v y i| ≤ H * (N : ℝ) ^ (3 / 8 : ℝ)) →
          (∫ y, |discrepancy M.toPrefixData (FamilyAt B a A) (N * scale a) d f y|
            ∂M.M (longCutoff a T)) ≤ ε

/-- Tail bound under the product law, with the base phase and the hypothetical
message's array fixed before seeing the test phases. -/
def fixedTailStatement : Prop := CodingPhaseSingleSpec.fixedTailStatement

/-- The fixed-array tail bound on events of the initial background. An array and
base phase frozen at a background value can use this bound without conditioning
on the event that the hypothetical message is sent. -/
def backgroundTailStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ H : ℝ, 0 < H →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (a : Table κ N) (A : TestFamily) (d : ℕ), d ∈ insert 1 E →
      ∀ (β : Fin d) (f : ↥(FamilyAt B a A) → Fin (N * scale a) → ℝ),
        (∀ v i, |f v i| ≤ H * (N : ℝ) ^ (3 / 8 : ℝ)) →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixData Ω) (T : Cutoff)
          (S : Set Ω), MeasurableSet[initialInformation P a] S →
          let F := FamilyAt B a A
          let μ := P.M (longCutoff a T)
          μ (S ∩ phases P F ⁻¹' {α |
            (N : ℝ) ^ (-1 / 8 : ℝ) <
              |(∑ v : ↥F, phaseDifference β (α v) (f v)) / (F.card : ℝ)|}) ≤
            μ S * ENNReal.ofReal
              (2 * Real.exp (-c * (scale a : ℝ) / ((N : ℝ) * Real.log (scale a : ℝ))))

end

end ComplexShiftLimits.Companion.PhaseConcentrationSpec
