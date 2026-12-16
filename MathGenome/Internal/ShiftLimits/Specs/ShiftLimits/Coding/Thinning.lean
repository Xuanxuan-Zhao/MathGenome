import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGates
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGroups
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingModel

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.Coding.ThinningSpec

open OrdinaryV89 AffineCentreSpec AffineGatesSpec AffineGroupsSpec CodingModelSpec

/-- The groups cover the window without overlap, with target reciprocal mass
`lambda / (r * h)` for each group. The choice depends on the window only. -/
def balancedPartitionsStatement : Prop :=
  ∀ (lambda : ℝ) (r : ℕ), 10 < lambda → 0 < r →
    ∃ partitions : ∀ Y : ℝ, PrimePartition (primeWindow lambda Y) r (extraCount lambda),
      ∀ i, Tendsto (fun Y => reciprocalSum ((partitions Y).groups i)) atTop
        (𝓝 (beta lambda r))

/-- Equation (addh). Both the original factors of the divisor and the extra
primes in the reading's groups contribute distinct window primes. -/
def extraFactorsStatement : Prop :=
  ∀ {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading) (K : ℕ) (T₀ : ℝ) (e : ℕ+),
    e ∈ divisorSet P K T₀ → ∀ z : ProfiniteInt,
    divisionGate partition readings e z = 1 →
      ∀ l, K + h ≤ divisibilityCount P (affineValue (readings l) e z)

/-- Equation (pullG). The successful hit primes permit cancellation of the divisor. -/
def pullGateStatement : Prop :=
  ∀ {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading) (e : ℕ+) (z : ProfiniteInt),
    divisionGate partition readings e (((e : ℕ) : ProfiniteInt) * z) ≤
      gate partition readings z

/-- The stated convention for the average when there is no eligible divisor. -/
def averageEmptyStatement : Prop :=
  ∀ {P : Finset Nat.Primes} {r h : ℕ} (partition : PrimePartition P r h)
    (readings : Fin r → Reading) (E : Finset ℕ+) (b : ℕ) (z : ProfiniteInt),
    eligibleCount E P b z = 0 → gateAverage partition readings E b z = 0

/-- Equation (badgate) under Haar. With the reciprocal-mass lower bound fixed,
the eventual inequality holds for every admissible interval at once. -/
def badCentresStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 →
    ∃ Λ : ℝ, 10 < Λ ∧
      ∀ lambda : ℝ, Λ ≤ lambda → ∀ massConstant : ℝ, 0 < massConstant →
      ∀ (r : ℕ), 0 < r → ∀ (readings : Fin r → Reading)
        (partitions : ∀ Y : ℝ, PrimePartition (primeWindow lambda Y) r (extraCount lambda)),
      (∀ i, Tendsto (fun Y => reciprocalSum ((partitions Y).groups i)) atTop
        (𝓝 (beta lambda r))) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ Y in atTop, ∀ T₀ : ℝ, intervalMassBound massConstant lambda Y T₀ →
        let P := primeWindow lambda Y
        let E := divisorSet P (productLength Y) T₀
        let b := cutoffCount lambda
        (∫ z in {z | gateAverage (partitions Y) readings E b z < gateConstant lambda r / 2},
          centreWeight E P b z ∂ProfiniteInt.haar) ≤ η / 10 + ε

/-- Equation (mixgate) for a fixed observable on the entire sample space.
The real and complex versions allow completed measurable observables. -/
def fixedObservableStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (model : PrefixModel Ω)
    (lambda : ℝ), 0 < lambda → ∀ (r : ℕ), 0 < r → ∀ (readings : Fin r → Reading)
      (partitions : ∀ Y : ℝ, PrimePartition (primeWindow lambda Y) r (extraCount lambda)),
    (∀ i, Tendsto (fun Y => reciprocalSum ((partitions Y).groups i)) atTop
      (𝓝 (beta lambda r))) →
    let c := gateConstant lambda r
    let μ := model.M ⟨1, by norm_num⟩
    (∀ F : Ω → ℝ, AEMeasurable F μ →
      (∃ C : ℝ, ∀ᵐ x ∂μ, ‖F x‖ ≤ C) →
      Tendsto (fun Y => ∫ x, F x * gate (partitions Y) readings (model.z x) ∂μ)
        atTop (𝓝 (c * ∫ x, F x ∂μ))) ∧
    (∀ F : Ω → ℂ, AEMeasurable F μ →
      (∃ C : ℝ, ∀ᵐ x ∂μ, ‖F x‖ ≤ C) →
      Tendsto (fun Y => ∫ x, F x * (gate (partitions Y) readings (model.z x) : ℂ) ∂μ)
        atTop (𝓝 ((c : ℂ) * ∫ x, F x ∂μ)))

/-- The test that moves with the primes is bounded and measurable at every
window, but its error in (mixgate) has a strictly positive limit. -/
def varyingGateStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (model : PrefixModel Ω)
    (lambda : ℝ), 0 < lambda → ∀ (r : ℕ), 0 < r → ∀ (readings : Fin r → Reading)
      (partitions : ∀ Y : ℝ, PrimePartition (primeWindow lambda Y) r (extraCount lambda)),
    (∀ i, Tendsto (fun Y => reciprocalSum ((partitions Y).groups i)) atTop
      (𝓝 (beta lambda r))) →
    let c := gateConstant lambda r
    let μ := model.M ⟨1, by norm_num⟩
    let G := fun Y x => gate (partitions Y) readings (model.z x)
    let error := fun Y => (∫ x, G Y x * G Y x ∂μ) - c * (∫ x, G Y x ∂μ)
    (0 < c ∧ c < 1) ∧
    (∀ Y, Measurable (G Y) ∧ ∀ x, G Y x ∈ Set.Icc (0 : ℝ) 1 ∧
      G Y x * G Y x = G Y x) ∧
    Tendsto error atTop (𝓝 (c * (1 - c))) ∧ ¬ Tendsto error atTop (𝓝 0)

end ShiftLimits.Coding.ThinningSpec
