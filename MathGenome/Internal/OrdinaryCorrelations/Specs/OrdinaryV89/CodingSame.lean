import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingAveragedWeights
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRowError

open Filter MeasureTheory

namespace OrdinaryV89.CodingSameSpec

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingTableSpec
open CodingTestsSpec CodingFamiliesSpec CodingAveragedWeightsSpec CodingRowErrorSpec

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}

/-- The table is drawn first. Given the table, the prefix has length P(a)T. -/
def longLaw {κ : ℝ} {n : ℕ} (P : PrefixData Ω) (T : Cutoff) : Measure (Table κ n × Ω) :=
  jointLaw (fun t => if h : 0 < t then P.M ⟨t, h⟩ else 0) T.val

def longLawType := type_of% @longLaw

def prefixMeanStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω) (t : Cutoff),
    Integrable P.u (P.M t) ∧ (∫ y, P.u y ∂P.M t) = t.val / 2

/-- The conditional mean, expressed by its integral on each table atom. -/
def conditionalMeanStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {κ : ℝ} {n : ℕ}
    (P : PrefixData Ω) (T : Cutoff),
    Integrable (fun x => P.u x.2) (longLaw (κ := κ) (n := n) P T) ∧
    ∀ a : Table κ n,
      (∫ x in {a} ×ˢ (Set.univ : Set Ω), P.u x.2 ∂longLaw P T) =
        tableMass a * ((scale a : ℝ) * T.val / 2)

def dependentStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {κ : ℝ} {n : ℕ}
    (P : PrefixData Ω) (T : Cutoff),
    (∃ a b : Table κ n, scale a ≠ scale b) →
    ¬ ProbabilityTheory.IndepFun Prod.fst Prod.snd (longLaw (κ := κ) (n := n) P T)

/-- Select a single family or the product of the predecessor's family and the next subset. -/
inductive ExtraWeight (κ : ℝ)
  | single (f : Family κ)
  | adjacent (i j : Fin (height κ)) (h : i.val + 1 = j.val)

def ExtraWeight.support {κ : ℝ} {n : ℕ} (B : ℕ) (a : Table κ n) :
    ExtraWeight κ → Finset Nat.Primes
  | .single f => primes B a f
  | .adjacent i j _ => D a i ∪ A a j

def ExtraWeight.eval {κ : ℝ} {n : ℕ} (B : ℕ) (a : Table κ n) :
    ExtraWeight κ → ProfiniteInt → ℝ
  | .single f => weight (primes B a f)
  | .adjacent i j _ => fun z => weight (D a i) z * weight (A a j) z

/-- The separation estimate for the block weight and the averaged extra weight. -/
def separatedMomentStatement : Prop :=
  ∀ (κ : ℝ), 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
          (N : ℕ+) (_ : N.val = n) (L : Block P N) (w : ExtraWeight κ),
          (∫ z, blockWeight L z *
            (tableAverage (fun a : Table κ n => w.eval B a z)) ^ 2
            ∂ProfiniteInt.haar) ≤ C

/-- A finite step law on each table, supported on rows in the fixed scale band.
For level rows the draws and their weights are LevelDraw and levelMass.
For test rows use uniform draws of v in the test family and the step d*v
for a fixed allowed d. -/
def sameSampleStatement : Prop :=
  ∀ (κ : ℝ), 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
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

/-- A fixed level or a fixed test family and dilate. -/
inductive RowChoice (κ : ℝ) (E : Finset ℕ)
  | level (j : Fin (height κ))
  | test (t : TestFamily) (d : ℕ) (hd : d ∈ testDilates E t)

abbrev RowChoice.Draw {κ : ℝ} {n : ℕ} {E : Finset ℕ} (B : ℕ) (a : Table κ n) :
    RowChoice κ E → Type
  | .level j => LevelDraw a j
  | .test t _ _ => ↥(testPrimes B (scale a) t)

instance {κ : ℝ} {n : ℕ} {E : Finset ℕ} (B : ℕ) (a : Table κ n) (r : RowChoice κ E) :
    Fintype (r.Draw B a) := by
  cases r <;> infer_instance

def RowChoice.mass {κ : ℝ} {n : ℕ} {E : Finset ℕ} (B : ℕ) (a : Table κ n)
    (r : RowChoice κ E) : r.Draw B a → ℝ :=
  match r with
  | .level j => levelMass a j
  | .test t _ _ => fun _ => ((testPrimes B (scale a) t).card : ℝ)⁻¹

def RowChoice.step {κ : ℝ} {n : ℕ} {E : Finset ℕ} (B : ℕ) (a : Table κ n)
    (r : RowChoice κ E) : r.Draw B a → ℕ :=
  match r with
  | .level _ => levelStep
  | .test _ d _ => fun v => d * v.val.val

/-- A positive scale or step, with a total extension at zero. On the allowed
rows the scale and step are both positive. -/
def positiveNat (s : ℕ) : ℕ+ := ⟨max 1 s, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩

def allowedRowsStatement : Prop :=
  ∀ (κ : ℝ), 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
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

end

end OrdinaryV89.CodingSameSpec
