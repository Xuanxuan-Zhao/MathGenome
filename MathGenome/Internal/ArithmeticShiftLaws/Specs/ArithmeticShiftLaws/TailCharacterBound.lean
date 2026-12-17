import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeIncrements
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Projections
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.TailCharacterBoundSpec

open OrbitCoordinatesSpec

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

abbrev valuationField (v : Nat.Primes → Ω → ℕ) (S : Set Nat.Primes) : MeasurableSpace Ω :=
  ⨆ p ∈ S, MeasurableSpace.comap (v p) inferInstance

def firstPrimes (y : ℕ) : Finset Nat.Primes :=
  (Finset.range (y + 1)).subtype Nat.Prime

abbrev prefixField (v : Nat.Primes → Ω → ℕ) (y : ℕ) : MeasurableSpace Ω :=
  valuationField v {p | p.val ≤ y}

abbrev tailField (v : Nat.Primes → Ω → ℕ) (y : ℕ) : MeasurableSpace Ω :=
  valuationField v {p | y < p.val}

/-- Independence suffices here. The geometric marginals enter the subsequent
estimate using valuations zero and one. -/
structure ValuationDecomposition (μ : Measure Ω) (v : Nat.Primes → Ω → ℕ)
    {a b : ℕ} (d : Nat.Primes → ℕ → GStar a b) (B : Ω → GStar a b)
    (T : ℕ → Ω → GStar a b) : Prop where
  measurableVal : ∀ p, Measurable (v p)
  independent : iIndepFun v μ
  measurableTotal : Measurable[valuationField v Set.univ, borel (GStar a b)] B
  measurableTail : ∀ y, Measurable[tailField v y, borel (GStar a b)] (T y)
  split : ∀ y, ∀ᵐ ω ∂μ, B ω = (∑ p ∈ firstPrimes y, d p (v p ω)) + T y ω

abbrev Character (a b : ℕ) := Multiplicative (GStar a b) →* Circle

def realCharacter {a b : ℕ} (i : Fin a) (t : ℝ) : Character a b where
  toFun x := Circle.exp (t * x.toAdd.1 i)
  map_one' := by simp
  map_mul' x y := by
    change Circle.exp (t * (x.toAdd.1 i + y.toAdd.1 i)) = _
    rw [mul_add, Circle.exp_add]

def observe {a b : ℕ} (η : Character a b) (x : GStar a b) : ℂ :=
  (η (Multiplicative.ofAdd x) : ℂ)

def tailMean {a b : ℕ} (μ : Measure Ω) (T : ℕ → Ω → GStar a b)
    (η : Character a b) (y : ℕ) : ℂ :=
  ∫ ω, observe η (T y ω) ∂μ

def primeMean {a b : ℕ} (μ : Measure Ω) (v : Nat.Primes → Ω → ℕ)
    (d : Nat.Primes → ℕ → GStar a b) (η : Character a b) (p : Nat.Primes) : ℂ :=
  ∫ ω, observe η (d p (v p ω)) ∂μ

universe u

def conditionalModulusStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : ℕ} {v : Nat.Primes → Ω → ℕ} {d : Nat.Primes → ℕ → GStar a b}
    {B : Ω → GStar a b} {T : ℕ → Ω → GStar a b},
    ValuationDecomposition μ v d B T → ∀ (η : Character a b), Continuous η → ∀ y,
      ∀ᵐ ω ∂μ, ‖(μ[observe η ∘ B | prefixField v y]) ω‖ = ‖tailMean μ T η y‖

def tailMultiplicationStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : ℕ} {v : Nat.Primes → Ω → ℕ} {d : Nat.Primes → ℕ → GStar a b}
    {B : Ω → GStar a b} {T : ℕ → Ω → GStar a b},
    ValuationDecomposition μ v d B T → ∀ (η : Character a b), Continuous η →
      ∀ y z, y ≤ z →
        ‖tailMean μ T η y‖ = ‖tailMean μ T η z‖ *
          ∏ p ∈ firstPrimes z \ firstPrimes y, ‖primeMean μ v d η p‖

/-- This form includes compact real frequency intervals and constant families. -/
def compactCharacterBoundStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : ℕ} {v : Nat.Primes → Ω → ℕ} {d : Nat.Primes → ℕ → GStar a b}
    {B : Ω → GStar a b} {T : ℕ → Ω → GStar a b},
    ValuationDecomposition μ v d B T →
      ∀ (η : ℝ → Character a b), (∀ t, Continuous (η t)) →
        (∀ x, Continuous fun t => observe (η t) x) →
        ∀ K : Set ℝ, IsCompact K →
          (∀ ε : ℝ, 0 < ε → ∀ᶠ y in atTop, ∀ t ∈ K,
            |‖tailMean μ T (η t) y‖ - 1| < ε) ∧
          ∃ C : ℝ, ∀ t ∈ K,
            Summable (fun p => 1 - ‖primeMean μ v d (η t) p‖ ^ 2) ∧
            (∑' p, (1 - ‖primeMean μ v d (η t) p‖ ^ 2)) ≤ C

def realCharacterBoundStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : ℕ} {v : Nat.Primes → Ω → ℕ} {d : Nat.Primes → ℕ → GStar a b}
    {B : Ω → GStar a b} {T : ℕ → Ω → GStar a b},
    ValuationDecomposition μ v d B T → ∀ i : Fin a, ∀ l r : ℝ,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ y in atTop, ∀ t ∈ Set.Icc l r,
        |‖tailMean μ T (realCharacter i t) y‖ - 1| < ε) ∧
      ∃ C : ℝ, ∀ t ∈ Set.Icc l r,
        Summable (fun p => 1 - ‖primeMean μ v d (realCharacter i t) p‖ ^ 2) ∧
        (∑' p, (1 - ‖primeMean μ v d (realCharacter i t) p‖ ^ 2)) ≤ C

def fixedCharacterBoundStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : ℕ} {v : Nat.Primes → Ω → ℕ} {d : Nat.Primes → ℕ → GStar a b}
    {B : Ω → GStar a b} {T : ℕ → Ω → GStar a b},
    ValuationDecomposition μ v d B T → ∀ η : Character a b, Continuous η →
      Tendsto (fun y => ‖tailMean μ T η y‖) atTop (𝓝 1) ∧
      Summable (fun p => 1 - ‖primeMean μ v d η p‖ ^ 2)

end

end ArithmeticShiftLaws.TailCharacterBoundSpec
