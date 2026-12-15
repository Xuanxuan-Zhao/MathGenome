import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingThird
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPhase

open Filter MeasureTheory
open scoped Topology BigOperators

namespace OrdinaryV89.CodingIndividualSpec

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingTableSpec
open CodingTestsSpec CodingBackgroundSpec CodingPropagationSpec CodingRowsSpec
open CodingPhaseSpec (Word ReadableWord)

noncomputable section

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}

/-- The allowed pairs of a test family and a dilate. -/
abbrev TestRow (E : Finset ℕ) :=
  Σ A : TestFamily, ↥(testDilates E A)

/-- For each test row there is one word, used with both other families. -/
abbrev Predictions {κ : ℝ} {N : ℕ} (a : Table κ N) (B : ℕ) (E : Finset ℕ)
    (Ω : Type u) :=
  ∀ r : TestRow E, ↥(testPrimes B (scale a) r.1) → Word a Ω

def Admissible {κ : ℝ} {N B : ℕ} {E : Finset ℕ} {a : Table κ N}
    (O : Observable P) (hκ : 0 < κ) (f : Predictions a B E Ω) : Prop :=
  ∀ r v, ReadableWord O a hκ (f r v) ∧ ∀ y i, |f r v y i| ≤ 1

def predictionError {κ : ℝ} {N : ℕ+} (L : Block P N) (O : Observable P)
    (a : Table κ N.val) (B : ℕ) {E : Finset ℕ} (r : TestRow E)
    (hd : 0 < r.2.val) (A' : TestFamily) (f : Predictions a B E Ω) : ℝ :=
  letI : NeZero (N.val * scale a) :=
    ⟨Nat.mul_ne_zero N.property.ne' (by unfold scale; positivity)⟩
  ∑ v : ↥(testPrimes B (scale a) r.1), ((testPrimes B (scale a) r.1).card : ℝ)⁻¹ *
    (∫ y, (letI : NeZero (r.2.val * v.val.val) :=
      ⟨Nat.mul_ne_zero hd.ne' v.val.property.ne_zero⟩
      rowAverage ℝ (N.val * scale a) (r.2.val * v.val.val) (P.z y) fun i =>
        let z := P.z y + (i.val : ProfiniteInt)
        blockWeight L z * (1 + CodingAveragedWeightsSpec.weight (testPrimes B (scale a) A') z) *
          |word O (N.val * scale a) y i - f r v y i|) ∂longMeasure (P := P) a L.T)

/-- The individual predictions satisfy the weighted estimate averaged over the random table. -/
def individualStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
      {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
      absoluteCode O L κ →
      ∃ f : ∀ n (a : Table κ (length n).val), Predictions a B E Ω,
        (∀ n a, Admissible O hκ (f n a)) ∧
        ∀ (r : TestRow E) (hd : 0 < r.2.val) (A' : TestFamily), r.1 ≠ A' →
          Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
            predictionError (L n) O a B r hd A' (f n a)) atTop (𝓝 0)

/-- A single choice of tables works for all the allowed triples of families and dilates. -/
def selectedStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
      {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
      absoluteCode O L κ →
      ∃ (n₀ : ℕ) (a : ∀ n, n₀ ≤ n → Table κ (length n).val)
        (f : ∀ n (h : n₀ ≤ n), Predictions (a n h) B E Ω),
        (∀ n h, Admissible O hκ (f n h)) ∧
        ∀ (r : TestRow E) (hd : 0 < r.2.val) (A' : TestFamily), r.1 ≠ A' →
          Tendsto (fun n => if h : n₀ ≤ n then
            predictionError (L n) O (a n h) B r hd A' (f n h) else 0) atTop (𝓝 0)

end

end OrdinaryV89.CodingIndividualSpec
