import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CTables
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CRowData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PhaseConcentration

open Filter MeasureTheory OrdinaryV89
open CodingModelSpec (PrefixModel PrefixData Cutoff)
open CodingObservableSpec (Observable)
open CodingTestsSpec (validBase validDilates)
open CodingPhaseSpec (FamilyAt Word pairDiscrepancy crossAverage)
open CodingPhaseSingleSpec (discrepancy)
-- The specifications use the background joined with the actual padded report.
namespace ArithmeticShiftLaws.C3PhasesSpecs

noncomputable section

universe u

open CTablesSpecs (TableValue scaleValue longCutoffValue lastLevelValue DValue)

def readableWordValue {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω}
    (V : Observable M) {κ : ℝ} {N : ℕ} (a : TableValue κ N) (hκ : 0 < κ)
    (f : Word a Ω) : Prop :=
  ∀ i, Measurable[CTablesSpecs.paddedInformationValue V a hκ] (fun y => f y i)

abbrev readableWordType := type_of% @readableWordValue

/-- Uniform one-family estimate, including the larger bound used in the proof. -/
def firstLargeStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ H : ℝ, 0 < H →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : TableValue κ N) (T : Cutoff) (A : TestFamily)
        (d : ℕ) (hd : 0 < d), d ∈ insert 1 E →
        letI : NeZero (N * scaleValue a) :=
          ⟨Nat.mul_ne_zero hN.ne' (by change CodingTableSpec.scale a ≠ 0; unfold CodingTableSpec.scale; positivity)⟩
        letI : NeZero d := ⟨hd.ne'⟩
        ∀ f : ↥(FamilyAt B a A) → Word a Ω,
          (∀ v, readableWordValue V a hκ (f v)) →
          (∀ v y i, |f v y i| ≤ H * (N : ℝ) ^ (3 / 8 : ℝ)) →
          (∫ y, |discrepancy M.toPrefixData (FamilyAt B a A) (N * scaleValue a) d f y|
            ∂M.M (longCutoffValue a T)) ≤ ε

/-- (ph1), with the absolute value after averaging the row discrepancies. -/
def firstStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : TableValue κ N) (T : Cutoff) (A : TestFamily)
        (d : ℕ) (hd : 0 < d), d ∈ insert 1 E →
        letI : NeZero (N * scaleValue a) :=
          ⟨Nat.mul_ne_zero hN.ne' (by change CodingTableSpec.scale a ≠ 0; unfold CodingTableSpec.scale; positivity)⟩
        letI : NeZero d := ⟨hd.ne'⟩
        ∀ f : ↥(FamilyAt B a A) → Word a Ω,
          (∀ v, readableWordValue V a hκ (f v)) →
          (∀ v y i, |f v y i| ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ)) →
          (∫ y, |discrepancy M.toPrefixData (FamilyAt B a A) (N * scaleValue a) d f y|
            ∂M.M (longCutoffValue a T)) ≤ ε

/-- (ph2), using the full intersection step in each row normalization. -/
def pairStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : TableValue κ N) (T : Cutoff) (A A' : TestFamily), A ≠ A' →
        ∀ (d : ℕ) (hd : 0 < d), d ∈ insert 1 E →
        letI : NeZero (N * scaleValue a) :=
          ⟨Nat.mul_ne_zero hN.ne' (by change CodingTableSpec.scale a ≠ 0; unfold CodingTableSpec.scale; positivity)⟩
        letI : NeZero d := ⟨hd.ne'⟩
        ∀ f : ↥(FamilyAt B a A) → ↥(FamilyAt B a A') → Word a Ω,
          (∀ v t, readableWordValue V a hκ (f v t)) →
          (∀ v t y i, |f v t y i| ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ)) →
          (∫ y, |pairDiscrepancy M.toPrefixData (FamilyAt B a A) (FamilyAt B a A')
            (N * scaleValue a) d f y| ∂M.M (longCutoffValue a T)) ≤ ε

/-- (ph3), with the centered weight from the other test family. -/
def crossStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : TableValue κ N) (T : Cutoff) (A A' : TestFamily), A ≠ A' →
        ∀ (d : ℕ) (hd : 0 < d), d ∈ insert 1 E →
        letI : NeZero (N * scaleValue a) :=
          ⟨Nat.mul_ne_zero hN.ne' (by change CodingTableSpec.scale a ≠ 0; unfold CodingTableSpec.scale; positivity)⟩
        letI : NeZero d := ⟨hd.ne'⟩
        ∃ hA' : (FamilyAt B a A').Nonempty,
          ∀ f : ↥(FamilyAt B a A) → Word a Ω,
            (∀ v, readableWordValue V a hκ (f v)) →
            (∀ v y i, |f v y i| ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ)) →
            (∫ y, |crossAverage M.toPrefixData (FamilyAt B a A) (FamilyAt B a A')
              hA' (N * scaleValue a) d f y| ∂M.M (longCutoffValue a T)) ≤ ε

/-- (ph4) under the pointwise majorant involving the block and last-level weights. -/
def weightedStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : TableValue κ N) (C : BCodingDataSpecs.blockValue M ⟨N, hN⟩)
        (A : TestFamily),
        letI : NeZero (N * scaleValue a) :=
          ⟨Nat.mul_ne_zero hN.ne' (by change CodingTableSpec.scale a ≠ 0; unfold CodingTableSpec.scale; positivity)⟩
        let D := DValue a (lastLevelValue hκ)
        ∃ (hA : (FamilyAt B a A).Nonempty) (hD : D.Nonempty),
          ∀ f : Word a Ω, readableWordValue V a hκ f →
            (∀ y i, |f y i| ≤
              2 * BCodingDataSpecs.blockWeightValue C (M.z y + (i.val : ProfiniteInt)) *
                CRowDataSpecs.primeWeightValue ℝ D hD (M.z y + (i.val : ProfiniteInt))) →
            (∫ y, |CRowDataSpecs.intervalAverageValue ℝ (N * scaleValue a) (fun i =>
              (CRowDataSpecs.primeWeightValue ℝ (FamilyAt B a A) hA
                (M.z y + (i.val : ProfiniteInt)) - 1) * f y i)|
              ∂M.M (longCutoffValue a C.T)) ≤ ε

/-- Deviation estimate for a frozen background phase and a fixed hypothetical array. -/
def frozenTailStatement : Prop :=
  ComplexShiftLimits.Companion.PhaseConcentrationSpec.backgroundTailStatement.{u}

/-- A fixed candidate array can vary with the background. The estimate is
tested on every background event, expressing the conditional probability bound. -/
def backgroundTailStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ H : ℝ, 0 < H →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : TableValue κ N) (A : TestFamily) (d : ℕ) (hd : 0 < d),
      d ∈ insert 1 E →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixData Ω) (T : Cutoff),
        let F := FamilyAt B a A
        let μ := P.M (longCutoffValue a T)
        letI : NeZero (N * scaleValue a) :=
          ⟨Nat.mul_ne_zero hN.ne' (by change CodingTableSpec.scale a ≠ 0; unfold CodingTableSpec.scale; positivity)⟩
        letI : NeZero d := ⟨hd.ne'⟩
        ∀ f : ↥F → Word a Ω,
          (∀ v i, Measurable[CTablesSpecs.initialInformationValue P a] (fun y => f v y i)) →
          (∀ v y i, |f v y i| ≤ H * (N : ℝ) ^ (3 / 8 : ℝ)) →
          ∀ S : Set Ω, MeasurableSet[CTablesSpecs.initialInformationValue P a] S →
            μ (S ∩ {y | (N : ℝ) ^ (-1 / 8 : ℝ) <
              |discrepancy P F (N * scaleValue a) d f y|}) ≤
            μ S * ENNReal.ofReal
              (2 * Real.exp (-c * (scaleValue a : ℝ) /
                ((N : ℝ) * Real.log (scaleValue a : ℝ))))

end

end ArithmeticShiftLaws.C3PhasesSpecs
