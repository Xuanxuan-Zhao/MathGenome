import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBackground
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingFamilies
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingInvariant
import Mathlib.Data.Fintype.BigOperators

namespace OrdinaryV89.CodingMessageSpec

open Filter MeasureTheory ProbabilityTheory CodingBackgroundSpec CodingModelSpec
open CodingObservableSpec CodingTableSpec CodingTestsSpec CodingInvariantSpec

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {κ : ℝ} {N : ℕ}

/-- The three test families at a fixed table. -/
def testPrimesAt (B : ℕ) (a : Table κ N) : Finset Nat.Primes :=
  testPrimes B (scale a) .q ∪ testPrimes B (scale a) .r ∪ testPrimes B (scale a) .tst

/-- The phases at every prime of the three test families, in their canonical representatives. -/
def testPhases (P : PrefixData Ω) (B : ℕ) (a : Table κ N) (y : Ω) :
    (p : ↥(testPrimesAt B a)) → Fin p.val.val :=
  fun p => samplePhase P ⟨p.val.val, p.val.property.pos⟩ y

/-- All padded arrays over the observable's alphabet with zero added. -/
def alphabet {M : PrefixModel Ω} (V : Observable M) (a : Table κ N) (hκ : 0 < κ) :
    Finset (↥(firstSteps a hκ) → Fin N → ℝ) := by
  classical
  exact Fintype.piFinset fun _ => Fintype.piFinset fun _ =>
    (V.finite_range.insert 0).toFinset

def testPrimesAtType := type_of% @testPrimesAt
def testPhasesType := type_of% @testPhases
def alphabetType := type_of% @alphabet

/-- At the long cutoff the test phases have their product uniform law given the background. -/
def conditionalPhasesStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ᶠ N : ℕ in atTop, ∀ (a : Table κ N) {Ω : Type*} [MeasurableSpace Ω]
      (P : PrefixData Ω) (T : Cutoff),
      ConstantConditionalLaw (P.M (longCutoff a T)) (initialInformation P a)
        (testPhases P B a)
        (Measure.pi fun p : ↥(testPrimesAt B a) => uniformOn (Set.univ : Set (Fin p.val.val)))

/-- The addresses, including the padding locations, are measurable before reading the message. -/
def positionsKnownStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ᶠ N : ℕ in atTop, ∀ (a : Table κ N) {Ω : Type*} [MeasurableSpace Ω]
      (P : PrefixData Ω) (s : ↥(firstSteps a hκ)),
      @Measurable Ω (Fin N → Option (Fin (N * scale a))) (initialInformation P a) ⊤
        (fun y (l : Fin N) => slotPosition a (samplePhase P s.val y) l)

/-- The slots report the true row letters, and every first-level row fits in the allotted slots. -/
def rowsReportedStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    {κ : ℝ} {N : ℕ} (a : Table κ N) (hκ : 0 < κ) (y : Ω) (s : ↥(firstSteps a hκ)),
      letI : NeZero s.val.val := ⟨s.val.property.ne'⟩
      let row := CodingRowsSpec.rowIndices (N * scale a) s.val.val (M.z y)
      row.card ≤ N ∧
        (∀ i, i ∈ row ↔ ∃ l : Fin N, slotPosition a (samplePhase M.toPrefixData s.val y) l = some i) ∧
        (∀ l : Fin N, message V a hκ y s l =
          ((slotPosition a (samplePhase M.toPrefixData s.val y) l).map
            (word V (N * scale a) y)).getD 0)

def messageMemAlphabetStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    {κ : ℝ} {N : ℕ} (a : Table κ N) (hκ : 0 < κ) (y : Ω),
      message V a hκ y ∈ alphabet V a hκ

/-- One cardinality bound, uniform over the allowed fixed tables and all sample points. -/
def alphabetLogBoundStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ a : Table κ N,
      Real.log ((alphabet V a hκ).card : ℝ) ≤ C * scale a * (N : ℝ) ^ (-24 : ℝ)

end

end OrdinaryV89.CodingMessageSpec
