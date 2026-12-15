import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingFamilies
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSample

open Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.CodingFamilySamplingSpec

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingDescentSpec
open CodingTableSpec CodingTestsSpec CodingFamiliesSpec CodingRowsSpec
open CodingInvariantSpec CodingSampleSpec

noncomputable section

universe u v

/-- A fixed table's level or test step. -/
def RowStep {κ : ℝ} {N : ℕ} (a : Table κ N) (B : ℕ) (E : Finset ℕ) (s : ℕ+) : Prop :=
  (∃ (j : Fin (height κ)) (x : LevelDraw a j), s.val = levelStep x) ∨
    ∃ (t : TestFamily) (d : ℕ) (_ : d ∈ testDilates E t)
      (q : Nat.Primes) (_ : q ∈ testPrimes B (scale a) t), s.val = d * q.val

def rowScale {κ : ℝ} {N : ℕ} (a : Table κ N) : ℕ+ :=
  ⟨scale a, by unfold scale; positivity⟩

/-- One family, or two families when the optional second index is present. -/
def supports {κ : ℝ} {N : ℕ} (B : ℕ) (a : Table κ N) (f : Family κ)
    (g : Option (Family κ)) : Finset Nat.Primes :=
  primes B a f ∪ (g.map (primes B a)).getD ∅

/-- At every table in the eventual range all families are nonempty. -/
def familyWeight (F : Finset Nat.Primes) (z : ProfiniteInt) : ℝ :=
  if h : F.Nonempty then primeWeight ℝ F h z else 0

def samplingWeight {κ : ℝ} {N : ℕ} (B : ℕ) (a : Table κ N) (f : Family κ)
    (g : Option (Family κ)) (z : ProfiniteInt) : ℝ :=
  familyWeight (primes B a f) z *
    (g.map (fun j => familyWeight (primes B a j) z)).getD 1

def rate (κ : ℝ) (N : ℕ) : ℝ :=
  Real.log N ^ 5 * (N : ℝ) ^ (gamma κ - κ / 2)

/-- The integrand before taking the expectation in the sampling estimate. -/
def deviation {Ω X : Type*} [MeasurableSpace Ω]
    {P : PrefixModel Ω} {N : ℕ+} (D : Block P N) (p s : ℕ+)
    (W : ProfiniteInt → ℝ) (y : X → Ω) (f : Fin N.val → X → ℝ) (x : X) : ℝ :=
  |((s.val : ℝ) / (N.val * p.val : ℝ)) *
    ∑ i : Fin N.val, envelope D p s i (y x) *
      (W (P.z (y x) + (offset P s i (y x) : ProfiniteInt)) - 1) * f i x|

/-- The decoded difference uses both row words at the common row positions. -/
def decodedDifference {Ω X : Type*} [MeasurableSpace Ω]
    {P : PrefixModel Ω} {N : ℕ+} (D : Block P N) (O : Observable P)
    (p s : ℕ+) (y₁ y₂ : X → Ω) (i : Fin N.val) (x : X) : ℝ :=
  if hi : offset P s i (y₁ x) < N.val * p.val then
    let j : Fin (N.val * p.val) := ⟨offset P s i (y₁ x), hi⟩
    |rowWord D O p s (y₁ x) j - rowWord D O p s (y₂ x) j|
  else 0

abbrev CorrectMarginal {Ω X : Type*} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X]
    {P : PrefixModel Ω} {N : ℕ+} (D : Block P N) (p : ℕ+)
    (ν : Measure X) (y : X → Ω) : Prop :=
  @MeasurePreserving X Ω mX
    (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω (P.M (scaleCutoff p D.T)))))
    y ν (sampleMeasure D p)

def coprimeStatement : Prop :=
  ∀ (κ : ℝ) (B : ℕ), validBase B → ∀ (E : Finset ℕ), validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
      {length : ℕ → ℕ+} (O : Observable P) (data : ∀ j, Block P (length j)),
      absoluteCode O data κ → ∀ᶠ j : ℕ in atTop,
      ∀ (a : Table κ (length j).val) (s : ℕ+), RowStep a B E s →
        ∀ q ∈ (data j).primes, q.val.Coprime s.val

def samplingStatement : Prop :=
  ∀ (κ : ℝ), 0 < κ → κ < 1 → ∀ (B : ℕ), validBase B → ∀ (E : Finset ℕ),
    validDilates E → ∃ c C : ℝ, 1 ≤ c ∧ 0 < C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
      {length : ℕ → ℕ+} (O : Observable P) (data : ∀ j, Block P (length j)),
      absoluteCode O data κ → ∀ᶠ j : ℕ in atTop,
      ∀ (a : Table κ (length j).val) (s : ℕ+), RowStep a B E s →
      ∀ (f : Family κ) (g : Option (Family κ)), g ≠ some f →
      (∀ q ∈ supports B a f g, q.val.Coprime s.val) →
      ∀ {X : Type v} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (y : X → Ω),
      CorrectMarginal (data j) (rowScale a) ν y →
      ∀ {k : ℕ} (msg : X → Fin k), Measurable msg →
      ∀ (word : Fin (length j).val → Fin k → Ω → ℝ),
      (∀ i v, Measurable[background P (length j) s] (word i v)) →
      (∀ i v x, |word i v x| ≤ 2) →
      ApEntropyDefsSpec.conditionalEntropyReal ν ((background P (length j) s).comap y) msg ≤
        2 * c * messageEntropy (data j) →
      (∫ x, deviation (data j) (rowScale a) s (samplingWeight B a f g) y
          (fun i x => word i (msg x) (y x)) x ∂ν) ≤ C * rate κ (length j).val

def pairStatement : Prop :=
  ∀ (κ : ℝ), 0 < κ → κ < 1 → ∀ (B : ℕ), validBase B → ∀ (E : Finset ℕ),
    validDilates E → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
      {length : ℕ → ℕ+} (O : Observable P) (data : ∀ j, Block P (length j)),
      absoluteCode O data κ → ∀ᶠ j : ℕ in atTop,
      ∀ (a : Table κ (length j).val) (s : ℕ+), RowStep a B E s →
      ∀ (f : Family κ) (g : Option (Family κ)), g ≠ some f →
      (∀ q ∈ supports B a f g, q.val.Coprime s.val) →
      ∀ {X : Type v} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (y₁ y₂ : X → Ω),
      CorrectMarginal (data j) (rowScale a) ν y₁ →
      CorrectMarginal (data j) (rowScale a) ν y₂ →
      (∀ A : Set Ω, MeasurableSet[background P (length j) s] A →
        (y₁ ⁻¹' A) =ᵐ[ν] (y₂ ⁻¹' A)) →
      (∫ x, deviation (data j) (rowScale a) s (samplingWeight B a f g) y₁
          (decodedDifference (data j) O (rowScale a) s y₁ y₂) x ∂ν) ≤ C * rate κ (length j).val

def rateStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → Tendsto (rate κ) atTop (𝓝 0)

end
end OrdinaryV89.CodingFamilySamplingSpec
