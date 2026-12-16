import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSame

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ShiftLimits.Coding.AveragedWeightsSpec

open OrdinaryV89
open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingTableSpec CodingTestsSpec
open CodingFamiliesSpec CodingAveragedWeightsSpec CodingRowErrorSpec CodingSameSpec

/-- The table law is a probability law for sufficiently large block lengths.
Its slice at each table is its table mass times the prefix law at that scale. -/
def samplingLawStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω) (T : Cutoff),
      longLaw (κ := κ) (n := n) P T Set.univ = 1 ∧
        ∀ (a : Table κ n) (S : Set Ω), MeasurableSet S →
          longLaw P T ({a} ×ˢ S) = ENNReal.ofReal (tableMass a) *
            P.M (scaleCutoff (positiveNat (scale a)) T) S

/-- The conditional mean on each table atom is the midpoint of its prefix. -/
def conditionalMeanStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {κ : ℝ} {n : ℕ}
    (P : PrefixData Ω) (T : Cutoff),
    Integrable (fun x => P.u x.2) (longLaw (κ := κ) (n := n) P T) ∧
      ∀ a : Table κ n,
        (∫ x in {a} ×ˢ (Set.univ : Set Ω), P.u x.2 ∂longLaw P T) =
          tableMass a * ((scale a : ℝ) * T.val / 2)

/-- Distinct scales preclude independence of the table and the long sample. -/
def dependentStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {κ : ℝ} {n : ℕ}
    (P : PrefixData Ω) (T : Cutoff),
    (∃ a b : Table κ n, scale a ≠ scale b) →
      ¬ IndepFun Prod.fst Prod.snd (longLaw (κ := κ) (n := n) P T)

/-- The square is taken after averaging over tables, also for an adjacent product. -/
def secondMomentStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        (∀ f : Family κ,
          let W := fun z => tableAverage (fun a : Table κ n => weight (primes B a f) z)
          Integrable (fun z => W z ^ 2) ProfiniteInt.haar ∧
            (∫ z, W z ^ 2 ∂ProfiniteInt.haar) ≤ C) ∧
        (∀ (i j : Fin (height κ)), i.val + 1 = j.val →
          let W := fun z => tableAverage (fun a : Table κ n => weight (D a i) z * weight (A a j) z)
          Integrable (fun z => W z ^ 2) ProfiniteInt.haar ∧
            (∫ z, W z ^ 2 ∂ProfiniteInt.haar) ≤ C)

/-- The Haar bound persists with the original block weight. -/
def separatedMomentStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
          (N : ℕ+) (_ : N.val = n) (L : Block P N) (w : ExtraWeight κ),
          (∫ z, blockWeight L z * (tableAverage (fun a : Table κ n => w.eval B a z)) ^ 2
            ∂ProfiniteInt.haar) ≤ C

/-- The row error uses the weight and the decoder on one long sample.
The constant and the length threshold are uniform over the block and the row law. -/
def sameSampleStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ C₁ : ℝ, 1 ≤ C₁ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
          (N : ℕ+) (_ : N.val = n) (L : Block P N) (O : Observable P)
          (w : ExtraWeight κ) (ι : Table κ n → Type) [∀ a, Fintype (ι a)]
          (mass : ∀ a, ι a → ℝ) (step : ∀ a, ι a → ℕ+)
          (p : Table κ n → ℕ+),
          (∀ a, (p a).val = scale a) →
          (∀ a x, 0 ≤ mass a x) → (∀ a, ∑ x, mass a x = 1) →
          (∀ a x, scale a ≤ (step a x).val ∧ ((step a x).val : ℝ) ≤ C₁ * scale a) →
          (∀ a x q, q ∈ L.primes → ¬q.val ∣ (step a x).val) →
          (∀ a x q, q ∈ w.support B a → ¬q.val ∣ (step a x).val) →
          tableAverage (fun a => ∑ x, mass a x *
            (∫ y, rowWeightedError L (p a) (step a x) O (w.eval B a) y ∂
              P.M (scaleCutoff (p a) L.T))) ≤ C * Real.sqrt (absoluteError L O)

/-- Specialization to the independent uniform level draws and the uniform
test-family draws, with the allowed dilates for the test family. -/
def allowedRowsStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
          (N : ℕ+) (_ : N.val = n) (L : Block P N) (O : Observable P)
          (w : ExtraWeight κ) (r : RowChoice κ E),
          (∀ (a : Table κ n) (x : r.Draw B a) q, q ∈ L.primes → ¬q.val ∣ r.step B a x) →
          (∀ (a : Table κ n) (x : r.Draw B a) q, q ∈ w.support B a → ¬q.val ∣ r.step B a x) →
          tableAverage (fun a : Table κ n =>
            let p := positiveNat (scale a)
            ∑ x, r.mass B a x *
              (∫ y, rowWeightedError L p (positiveNat (r.step B a x)) O (w.eval B a) y ∂
                P.M (scaleCutoff p L.T))) ≤ C * Real.sqrt (absoluteError L O)

end ShiftLimits.Coding.AveragedWeightsSpec
