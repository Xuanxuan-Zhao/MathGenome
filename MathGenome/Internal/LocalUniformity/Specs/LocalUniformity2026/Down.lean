import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Quant
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Fin.Tuple.Finset

open MeasureTheory
open scoped BigOperators

namespace LocalUniformity.DownSpec

noncomputable section

/-- A representative is evaluated only at integer points of its current window.
Extension to other coordinates does not affect the pairing or downward operation on samples. -/
abbrev Representative := ℝ → IntegerSequence

def measurableRepresentative (a : Representative) : Prop :=
  ∀ n, Measurable (fun y => a y n)

def window (θ y : ℝ) : ShortInterval := ⟨y, θ * y⟩

def levelScale (Y P : ℝ) : ℕ → ℝ
  | 0 => Y / P
  | j + 1 => Y * P ^ j

def bandWidth (t : ℝ) : ℝ := Real.exp (-(Real.log t ^ (3 : ℕ)))

def wordBudget (t : ℝ) : ℕ := ⌊t ^ (1 / 8 : ℝ)⌋₊

/-- The extra narrow-band condition on the current prime law from §2. -/
def bandLaw (t P : ℝ) (primes : Finset ℕ) (ν : ℕ → ℝ) : Prop :=
  QuantSpec.PrimeBandLaw P primes ν ∧
    ∀ p ∈ primes, (p : ℝ) ≤ (1 + bandWidth t) * P

def comparisonLength (h P Z : ℝ) (j : ℕ) (y : ℝ) : ℝ := (h * P ^ j / Z) * y

def supportedOn (θ : ℝ) (a : Representative) (S : Set ℝ) : Prop :=
  ∀ y ∉ S, ∀ n ∈ (window θ y).integers, a y n = 0

def pairingIntegrand (θ : ℝ) (W : ℤ → ℝ) (a b : Representative) (y : ℝ) : ℂ :=
  (window θ y).average (fun n => a y n * conjugate (b y n)) W

def pairing (θ : ℝ) (W : ℤ → ℝ) (a b : Representative) : ℂ :=
  ∫ y in Set.Ioi 0, pairingIntegrand θ W a b y ∂QuantSpec.locationMeasure

/-- Multiplication by the square root of the sample weight, and zero extension
off the sampled integer points in positive windows. -/
def weightedSample (θ : ℝ) (W : ℤ → ℝ) (a : Representative) (x : ℝ × ℤ) : ℂ :=
  if 0 < x.1 ∧ x.2 ∈ (window θ x.1).integers then
    (Real.sqrt (W x.2 / (θ * x.1)) : ℂ) * a x.1 x.2
  else 0

def sampleMeasure : Measure (ℝ × ℤ) :=
  QuantSpec.locationMeasure.prod Measure.count

def finiteNorm (θ : ℝ) (W : ℤ → ℝ) (a : Representative) : Prop :=
  measurableRepresentative a ∧ MemLp (weightedSample θ W a) 2 sampleMeasure

def sampleNorm (θ : ℝ) (W : ℤ → ℝ) (a : Representative) : ℝ :=
  Real.sqrt (pairing θ W a a).re

def asL2 (θ : ℝ) (W : ℤ → ℝ) (a : Representative) (ha : finiteNorm θ W a) :
    Lp ℂ 2 sampleMeasure := ha.2.toLp _

universe u v
variable {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k}

def isUnitTest (F : M.Quotient → ℂ) (θ Y P : ℝ) (j : ℕ) (A B : ℝ)
    (a : Representative) : Prop :=
  measurableRepresentative a ∧
    supportedOn θ a (QuantSpec.locationRange (levelScale Y P j) A B) ∧
    ∀ y > 0, sampleOn (window θ y) (a y) ∈ AtomSpec.closedAtomHull F (window θ y)

/-- The formula acts on representatives, with independent draws from the given law. -/
def down (primes : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ) : Representative →ₗ[ℂ] Representative where
  toFun a y n := weightedAverage primes ν
    (fun p => conjugate (α p) * a ((p : ℝ) * y) ((p : ℤ) * n))
  map_add' a b := by
    ext y n
    simp [weightedAverage, mul_add, smul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    ext y n
    simp [weightedAverage, Complex.real_smul, mul_left_comm (conjugate (α _) : ℂ),
      Finset.mul_sum, mul_left_comm]

def independentDown (primes : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ) (m : ℕ)
    (a : Representative) (y : ℝ) (n : ℤ) : ℂ :=
  weightedAverage (Fintype.piFinset fun _ : Fin m => primes)
    (fun ps => ∏ i, ν (ps i))
    (fun ps =>
      (∏ i, conjugate (α (ps i))) *
        a (((∏ i, ps i : ℕ) : ℝ) * y) (((∏ i, ps i : ℕ) : ℤ) * n))

def representativeType := type_of% @Representative
def proportionalWindowType := type_of% @window
def levelScaleType := type_of% @levelScale
def bandWidthType := type_of% @bandWidth
def wordBudgetType := type_of% @wordBudget
def bandLawType := type_of% @bandLaw
def comparisonLengthType := type_of% @comparisonLength
def measurableRepresentativeType := type_of% @measurableRepresentative
def supportedOnType := type_of% @supportedOn
def pairingIntegrandType := type_of% @pairingIntegrand
def pairingType := type_of% @pairing
def finiteNormType := type_of% @finiteNorm
def sampleNormType := type_of% @sampleNorm
def asL2Type := type_of% @asL2
set_option linter.checkUnivs false in
def isUnitTestType.{a,b} := type_of% @isUnitTest.{a,b}
def downType := type_of% @down
def independentDownType := type_of% @independentDown

def windowDivideStatement : Prop :=
  ∀ (θ y d : ℝ), window θ (y / d) = (window θ y).divide d

def scaledMemStatement : Prop :=
  ∀ (θ y : ℝ) (p : ℕ) (n : ℤ), 0 < p →
    (n ∈ (window θ y).integers ↔
      (p : ℤ) * n ∈ (window θ ((p : ℝ) * y)).integers)

def scaleLevelStatement : Prop :=
  ∀ (Y P : ℝ) (j : ℕ), P ≠ 0 → levelScale Y P (j + 1) = P * levelScale Y P j

def lengthBoundsStatement : Prop :=
  ∀ (h Y P A B : ℝ) (j : ℕ), 0 < h → 0 < Y → 0 < P →
    ∀ y ∈ QuantSpec.locationRange (levelScale Y P (j + 1)) A B,
      comparisonLength h P (levelScale Y P (j + 1)) j y = (window (h / Y) y).length ∧
      A * (h * P ^ j) ≤ (window (h / Y) y).length ∧
      (window (h / Y) y).length ≤ B * (h * P ^ j)

def intervalRegimeStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (h Y P X : ι → ℝ) (A B : ℝ) (s j : ℕ),
    0 < A → A ≤ B → 2 ≤ s → 1 ≤ j → j ≤ s + 1 →
    (∀ᶠ i in l, 0 < h i ∧ 0 < Y i ∧ 0 < P i ∧ 1 < X i) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l,
      X i * (Real.log (X i)) ^ (-C) ≤ levelScale (Y i) (P i) (j + 1) ∧
      levelScale (Y i) (P i) (j + 1) ≤ X i * (Real.log (X i)) ^ C) →
    QuantSpec.IntervalRegime l h P X (fun i => levelScale (Y i) (P i) (j + 1))
      A B (s + 1) (fun i => comparisonLength (h i) (P i) (levelScale (Y i) (P i) (j + 1))) ∧
    ∀ᶠ i in l, ∀ y ∈ QuantSpec.locationRange (levelScale (Y i) (P i) (j + 1)) A B,
      comparisonLength (h i) (P i) (levelScale (Y i) (P i) (j + 1)) j y =
        (window (h i / Y i) y).length

/-- The assumptions on Y, P and X imply the actual full-window scale hypotheses. -/
def fullWindowRegimeStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (h Y P X : ι → ℝ) (A B : ℝ) (s j : ℕ),
    0 < A → A ≤ B → 2 ≤ s → 1 ≤ j → j ≤ s + 1 →
    (∀ᶠ i in l, 0 < h i ∧ 0 < Y i ∧ 1 ≤ P i ∧ 1 < X i ∧
      P i ≤ (Real.log (X i)) ^ (1 / 5 : ℝ)) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l,
      X i * (Real.log (X i)) ^ (-C) ≤ Y i ∧ Y i ≤ X i * (Real.log (X i)) ^ C) →
    QuantSpec.IntervalRegime l h P X (fun i => levelScale (Y i) (P i) (j + 1))
      A B (s + 1) (fun i => comparisonLength (h i) (P i) (levelScale (Y i) (P i) (j + 1))) ∧
    ∀ᶠ i in l, ∀ y ∈ QuantSpec.locationRange (levelScale (Y i) (P i) (j + 1)) A B,
      comparisonLength (h i) (P i) (levelScale (Y i) (P i) (j + 1)) j y =
        (window (h i / Y i) y).length

def finiteNormIffStatement : Prop :=
  ∀ (θ : ℝ) (W : ℤ → ℝ) (a : Representative), 0 < θ → (∀ n > 0, 0 ≤ W n) →
    (finiteNorm θ W a ↔ measurableRepresentative a ∧
      IntegrableOn (fun y => (pairingIntegrand θ W a a y).re)
        (Set.Ioi 0) QuantSpec.locationMeasure)

def unitFiniteNormStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) (θ Y P A B : ℝ)
    (j : ℕ) (W : ℤ → ℝ) (a : Representative),
    AtomSpec.IsFixedObservable basis F → 0 < θ → 0 < Y → 0 < P → 0 < A →
    isUnitTest F θ Y P j A B a → finiteNorm θ W a

def locationScaleStatement : Prop :=
  ∀ d : ℝ, 0 < d → Measure.map (fun y : ℝ => d * y) QuantSpec.locationMeasure =
    QuantSpec.locationMeasure

def pairingRestrictStatement : Prop :=
  ∀ (θ : ℝ) (W : ℤ → ℝ) (a b : Representative) (S : Set ℝ),
    MeasurableSet S → S ⊆ Set.Ioi 0 →
    (∀ y > 0, y ∉ S → pairingIntegrand θ W a b y = 0) →
    pairing θ W a b = ∫ y in S, pairingIntegrand θ W a b y ∂QuantSpec.locationMeasure

def pairingL2Statement : Prop :=
  ∀ (θ : ℝ) (W : ℤ → ℝ) (a b : Representative) (ha : finiteNorm θ W a)
    (hb : finiteNorm θ W b), 0 < θ → (∀ n > 0, 0 ≤ W n) →
    pairing θ W a b = inner (𝕜 := ℂ) (asL2 θ W b hb) (asL2 θ W a ha)

def normL2Statement : Prop :=
  ∀ (θ : ℝ) (W : ℤ → ℝ) (a : Representative) (ha : finiteNorm θ W a),
    0 < θ → (∀ n > 0, 0 ≤ W n) → sampleNorm θ W a = ‖asL2 θ W a ha‖

def quotientDistanceStatement : Prop :=
  ∀ (θ : ℝ) (W : ℤ → ℝ) (a b : Representative) (ha : finiteNorm θ W a)
    (hb : finiteNorm θ W b), 0 < θ → (∀ n > 0, 0 ≤ W n) →
    finiteNorm θ W (a - b) ∧
      sampleNorm θ W (a - b) = dist (asL2 θ W a ha) (asL2 θ W b hb)

def measurableDownStatement : Prop :=
  ∀ (primes : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ) (a : Representative),
    measurableRepresentative a → measurableRepresentative (down primes ν α a)

def supportDownStatement : Prop :=
  ∀ (t θ Y P A B : ℝ) (j : ℕ) (primes : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ)
    (a : Representative), 0 < Y → 0 < P → 0 < A → bandLaw t P primes ν →
    supportedOn θ a (QuantSpec.locationRange (levelScale Y P (j + 1)) A B) →
    supportedOn θ (down primes ν α a)
      (QuantSpec.locationRange (levelScale Y P j) (A / (1 + bandWidth t)) B)

def logarithmicSupportStatement : Prop :=
  ∀ (t Y P A B : ℝ) (j : ℕ) (y : ℝ), 0 < Y → 0 < P → 0 < A →
    y ∈ QuantSpec.locationRange (levelScale Y P j) (A / (1 + bandWidth t)) B →
    Real.log A - Real.log (1 + bandWidth t) ≤ Real.log (y / levelScale Y P j) ∧
    Real.log (y / levelScale Y P j) ≤ Real.log B

def unitDownStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (t θ Y P A B : ℝ) (j : ℕ) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (α : ℕ → ℂ) (a : Representative), 0 < Y → 0 < P → 0 < A → 1 ≤ j →
    bandLaw t P primes ν → (∀ p ∈ primes, ‖α p‖ ≤ 1) →
    isUnitTest F θ Y P (j + 1) A B a →
    isUnitTest F θ Y P j (A / (1 + bandWidth t)) B (down primes ν α a)

def iterateDownStatement : Prop :=
  ∀ (primes : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ) (m : ℕ) (a : Representative)
    (y : ℝ) (n : ℤ),
    ((down primes ν α : Representative → Representative)^[m]) a y n =
      independentDown primes ν α m a y n

end
end LocalUniformity.DownSpec
