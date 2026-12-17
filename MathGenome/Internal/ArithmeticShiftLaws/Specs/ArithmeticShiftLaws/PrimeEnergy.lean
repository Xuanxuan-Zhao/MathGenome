import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailCharacterBound

open MeasureTheory
open scoped ENNReal Topology

namespace ArithmeticShiftLaws.PrimeEnergySpec

open OrbitCoordinatesSpec TailCharacterBoundSpec

universe u

/-- The geometric tails of the finite prime valuations. -/
def HasGeometricValuations {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (v : Nat.Primes → Ω → ℕ) : Prop :=
  ∀ (p : Nat.Primes) (k : ℕ), μ {ω | k ≤ v p ω} = ((p.val : ℝ≥0∞) ^ k)⁻¹

/-- The two-point estimate for a single character and prime. -/
def primeMeanDefectStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : ℕ} {v : Nat.Primes → Ω → ℕ} {d : Nat.Primes → ℕ → GStar a b},
    (∀ p, Measurable (v p)) → HasGeometricValuations μ v →
    (∀ p, d p 0 = 0) → ∀ (η : Character a b) (p : Nat.Primes),
      2 * (1 - 1 / (p.val : ℝ)) ^ 2 / (p.val : ℝ) *
          (1 - (observe η (d p 1)).re) ≤ 1 - ‖primeMean μ v d η p‖ ^ 2

/-- Square summability of the principal increments in a valuation decomposition. -/
def summablePrimeEnergyStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : ℕ} {v : Nat.Primes → Ω → ℕ} {d : Nat.Primes → ℕ → GStar a b}
    {B : Ω → GStar a b} {T : ℕ → Ω → GStar a b},
    ValuationDecomposition μ v d B T → HasGeometricValuations μ v →
    (∀ p, d p 0 = 0) →
    Summable (fun p => min 1 (size (d p 1) ^ 2) / (p.val : ℝ))

/-- The paper's energy condition for the prime-power labels after the real and unit terms
have been removed. -/
def primeEnergyFiniteStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Type*} [CommRing D] [TopologicalSpace D] {K : Subgroup Dˣ} {a b : ℕ}
    (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : UnitCocycleSpec.PrimePowerLabels D)
    (γ : ℝ →+ GStar a b) (ψ : ResidueSpecs.profiniteIntValueˣ →* Multiplicative (GStar a b))
    {v : Nat.Primes → Ω → ℕ} {B : Ω → GStar a b} {T : ℕ → Ω → GStar a b},
    ValuationDecomposition μ v (PrimeIncrementsSpec.primeIncrement e A γ ψ) B T →
    HasGeometricValuations μ v → PrimeIncrementsSpec.energy e A γ ψ < ⊤

end ArithmeticShiftLaws.PrimeEnergySpec
