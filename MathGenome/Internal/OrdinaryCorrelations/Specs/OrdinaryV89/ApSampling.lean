import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic

namespace Specs.OrdinaryV89.ApSampling

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def unitLaw : Measure ℝ := volume.restrict (Ico 0 1)

noncomputable def fairBit : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

noncomputable def dyadicIndex (n : ℕ) (x : ℝ) : ℤ := ⌊(2 : ℝ)^n * x⌋

noncomputable def binaryDigit (n : ℕ) (x : ℝ) : Bool :=
  open Classical in
  decide (2 * dyadicIndex n x < dyadicIndex (n + 1) x)

def digitValue (b : Bool) : ℤ := if b then 1 else 0

def wordIndex : (n : ℕ) → (Fin n → Bool) → ℤ
  | 0, _ => 0
  | n + 1, w => 2 * wordIndex n (fun i => w i.castSucc) + digitValue (w (Fin.last n))

def dyadicCells : Prop :=
  ∀ (n : ℕ) (w : Fin n → Bool),
    {x ∈ Ico (0 : ℝ) 1 | ∀ i : Fin n, binaryDigit i x = w i} =
    Ico ((wordIndex n w : ℝ) / 2^n) (((wordIndex n w : ℝ) + 1) / 2^n) ∧
    unitLaw {x | ∀ i : Fin n, binaryDigit i x = w i} = ENNReal.ofReal (1 / (2 : ℝ)^n)

/-- Dyadic rationals form a null set. The floor convention selects the
terminating expansion by setting all digits past the denominator to zero. -/
def dyadicConvention : Prop :=
  unitLaw (range (fun a : ℕ × ℤ => (a.2 : ℝ) / (2 : ℝ)^a.1)) = 0 ∧
    ∀ (m : ℕ) (k : ℤ) (n : ℕ), m ≤ n →
      binaryDigit n ((k : ℝ) / (2 : ℝ)^m) = false

def independentFairDigits : Prop :=
  (∀ n, Measurable (binaryDigit n)) ∧
  iIndepFun binaryDigit unitLaw ∧
  ∀ n, unitLaw.map (binaryDigit n) = fairBit

noncomputable def binaryValue (w : ℕ → Bool) : ℝ :=
  ∑' n, (digitValue (w n) : ℝ) * (1 / 2)^(n + 1)

def binaryReconstruction : Prop :=
  ∀ x ∈ Ico (0 : ℝ) 1, binaryValue (fun n => binaryDigit n x) = x

/-- The exceptional endpoint 1 is sent to 0. -/
noncomputable def uniformStream {ι : Type} (positions : ι × ℕ → ℕ) (i : ι) (x : ℝ) : ℝ :=
  let y := binaryValue (fun n => binaryDigit (positions (i, n)) x)
  if y = 1 then 0 else y

/-- Choose any enumeration of each block of digit positions, with no repetitions
within or across blocks. In particular this includes every partition into
enumerated infinite blocks. -/
def independentUniformStreams : Prop :=
  ∀ {ι : Type} (positions : ι × ℕ → ℕ), Function.Injective positions →
    (∀ i, Measurable (uniformStream positions i)) ∧
    (∀ i x, uniformStream positions i x ∈ Ico 0 1) ∧
    (∀ i, ∀ᵐ x ∂unitLaw,
      uniformStream positions i x = binaryValue (fun n => binaryDigit (positions (i, n)) x)) ∧
    iIndepFun (uniformStream positions) unitLaw ∧
    (∀ i, unitLaw.map (uniformStream positions i) = unitLaw)

noncomputable def cumulative (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, p k

/-- On [0,1), use the first cumulative right endpoint strictly exceeding x. -/
noncomputable def sample (p : ℕ → ℝ) (x : ℝ) : ℕ :=
  open Classical in
  if h : ∃ n, x < cumulative p (n + 1) then Nat.find h else 0

def countableSampling : Prop :=
  ∀ (p : ℕ → ℝ), (∀ n, 0 ≤ p n) → HasSum p 1 →
    Measurable (sample p) ∧ ∀ n,
    {x ∈ Ico (0 : ℝ) 1 | sample p x = n} = Ico (cumulative p n) (cumulative p (n + 1)) ∧
    (unitLaw.map (sample p)) {n} = ENNReal.ofReal (p n)

noncomputable def extendVector {m : ℕ} (p : Fin m → ℝ) (n : ℕ) : ℝ :=
  if h : n < m then p ⟨n, h⟩ else 0

noncomputable def sampleFinite {m : ℕ} (p : Fin (m + 1) → ℝ) (x : ℝ) : Fin (m + 1) :=
  let n := sample (extendVector p) x
  if h : n < m + 1 then ⟨n, h⟩ else 0

def finiteSampling : Prop :=
  ∀ {m : ℕ} (p : Fin (m + 1) → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    Measurable (sampleFinite p) ∧ ∀ i,
    {x ∈ Ico (0 : ℝ) 1 | sampleFinite p x = i} =
      Ico (cumulative (extendVector p) i) (cumulative (extendVector p) (i + 1)) ∧
    (unitLaw.map (sampleFinite p)) {i} = ENNReal.ofReal (p i)

/-- A family of arbitrary countable probability vectors, sampled with one input. -/
def independentSamples : Prop :=
  ∀ (p : ℕ → ℕ → ℝ), (∀ i n, 0 ≤ p i n) → (∀ i, HasSum (p i) 1) →
    let X := fun i x => sample (p i) (uniformStream Nat.pairEquiv i x)
    (∀ i, Measurable (X i)) ∧ iIndepFun X unitLaw ∧
    ∀ i n, (unitLaw.map (X i)) {n} = ENNReal.ofReal (p i n)

abbrev PrimeIndex := {p : ℕ // p.Prime}

/-- The uniform digit laws can all be realized jointly, for every prime and
every position, on the same uniform input. -/
def independentPrimeDigits : Prop :=
  ∃ X : (i : PrimeIndex × ℕ) → ℝ → Fin i.1.val,
    (∀ i, Measurable (X i)) ∧ iIndepFun X unitLaw ∧
    ∀ i (a : Fin i.1.val), (unitLaw.map (X i)) {a} = ENNReal.ofReal (1 / (i.1.val : ℝ))

end Specs.OrdinaryV89.ApSampling
