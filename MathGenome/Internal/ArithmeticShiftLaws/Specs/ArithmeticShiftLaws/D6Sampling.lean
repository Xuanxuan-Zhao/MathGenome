import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DGateData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingModel

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.D6SamplingSpecs

noncomputable section

universe u

open DGateDataSpecs
open OrdinaryV89.CodingModelSpec (PrefixModel)

/-- The coefficient in both the centre and the fixed-test estimates. -/
def gateConstantFormulaStatement : Prop :=
  ∀ (lambda : ℝ) (r : ℕ),
    let n := r * extraCountValue lambda
    betaValue lambda r = lambda / (n : ℝ) ∧
    gateConstantValue lambda r = (1 - Real.exp (-(lambda / (n : ℝ)))) ^ n

/-- The partition may be chosen before sampling, independently of the readings. -/
def balancedPartitionsStatement : Prop :=
  ∀ (lambda : ℝ) (r : ℕ), 10 < lambda → 0 < r →
    ∃ partitions : ∀ Y : ℝ, primePartitionValue (primeWindowValue lambda Y) r
        (extraCountValue lambda),
      balancedValue lambda r partitions

/-- A successful division supplies the original K factors and h further factors. -/
def extraFactorsStatement : Prop :=
  ∀ {P : Finset Nat.Primes} {r h : ℕ} (partition : primePartitionValue P r h)
    (readings : Fin r → readingValue) (K : ℕ) (T₀ : ℝ) (e : ℕ+),
    e ∈ divisorSetValue P K T₀ → ∀ z : ResidueSpecs.profiniteIntValue,
    divisionGateValue partition readings e z = 1 →
      ∀ l, K + h ≤ divisibilityCountValue P (affineValueValue (readings l) e z)

def pullGateStatement : Prop :=
  ∀ {P : Finset Nat.Primes} {r h : ℕ} (partition : primePartitionValue P r h)
    (readings : Fin r → readingValue) (e : ℕ+) (z : ResidueSpecs.profiniteIntValue),
    divisionGateValue partition readings e (((e : ℕ) : ResidueSpecs.profiniteIntValue) * z) ≤
      gateValue partition readings z

/-- The reciprocal-mass bound on the chosen interval from equation (brmass). -/
def intervalMassCondition (massConstant lambda Y T₀ : ℝ) : Prop :=
  let P := primeWindowValue lambda Y
  let K := productLengthValue Y
  let m := reciprocalMassValue (divisorSetValue P K T₀)
  1 ≤ T₀ ∧ 0 < m ∧
    massConstant * reciprocalSumValue P ^ K / ((K.factorial : ℝ) * K * Real.log Y) ≤ m

/-- The error tends to zero uniformly in intervals satisfying the fixed mass bound. -/
def badCentreBound (η lambda massConstant : ℝ) (r : ℕ) (readings : Fin r → readingValue)
    (partitions : ∀ Y : ℝ, primePartitionValue (primeWindowValue lambda Y) r
      (extraCountValue lambda)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Y in atTop, ∀ T₀ : ℝ, intervalMassCondition massConstant lambda Y T₀ →
    let P := primeWindowValue lambda Y
    let E := divisorSetValue P (productLengthValue Y) T₀
    let b := cutoffCountValue lambda
    (∫ z in {z | gateAverageValue (partitions Y) readings E b z < gateConstantValue lambda r / 2},
      centreWeightValue E P b z ∂ResidueSpecs.haarValue) ≤ η / 10 + ε

def badCentresStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 →
    ∃ Λ : ℝ, 10 < Λ ∧
      ∀ lambda : ℝ, Λ ≤ lambda → ∀ massConstant : ℝ, 0 < massConstant →
      ∀ (r : ℕ), 0 < r → ∀ (readings : Fin r → readingValue)
        (partitions : ∀ Y : ℝ, primePartitionValue (primeWindowValue lambda Y) r
          (extraCountValue lambda)),
      balancedValue lambda r partitions → badCentreBound η lambda massConstant r readings partitions

/-- The test lives on the whole prefix space and is fixed before taking the limit.
Almost-everywhere measurability includes tests measurable for the completion. -/
def fixedTestLimits {Ω : Type u} [MeasurableSpace Ω] (model : PrefixModel Ω)
    (lambda : ℝ) (r : ℕ) (readings : Fin r → readingValue)
    (partitions : ∀ Y : ℝ, primePartitionValue (primeWindowValue lambda Y) r
      (extraCountValue lambda)) : Prop :=
  let c := gateConstantValue lambda r
  let μ := model.M ⟨1, by norm_num⟩
  (∀ F : Ω → ℝ, AEMeasurable F μ →
    (∃ C : ℝ, ∀ᵐ x ∂μ, ‖F x‖ ≤ C) →
    Tendsto (fun Y => ∫ x, F x * gateValue (partitions Y) readings (model.z x) ∂μ)
      atTop (𝓝 (c * ∫ x, F x ∂μ))) ∧
  (∀ F : Ω → ℂ, AEMeasurable F μ →
    (∃ C : ℝ, ∀ᵐ x ∂μ, ‖F x‖ ≤ C) →
    Tendsto (fun Y => ∫ x, F x * (gateValue (partitions Y) readings (model.z x) : ℂ) ∂μ)
      atTop (𝓝 ((c : ℂ) * ∫ x, F x ∂μ)))

def fixedObservableStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (model : PrefixModel Ω)
    (lambda : ℝ), 0 < lambda → ∀ (r : ℕ), 0 < r → ∀ (readings : Fin r → readingValue)
      (partitions : ∀ Y : ℝ, primePartitionValue (primeWindowValue lambda Y) r
        (extraCountValue lambda)),
    balancedValue lambda r partitions → fixedTestLimits model lambda r readings partitions

def samplingLawsStatement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 10 →
    ∃ Λ : ℝ, 10 < Λ ∧
      ∀ lambda : ℝ, Λ ≤ lambda → ∀ massConstant : ℝ, 0 < massConstant →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (model : PrefixModel Ω)
        (r : ℕ), 0 < r → ∀ (readings : Fin r → readingValue)
        (partitions : ∀ Y : ℝ, primePartitionValue (primeWindowValue lambda Y) r
          (extraCountValue lambda)),
      balancedValue lambda r partitions →
      badCentreBound η lambda massConstant r readings partitions ∧
        fixedTestLimits model lambda r readings partitions

/-- Each individual gate is a bounded measurable indicator. As a moving test,
it has an error with strictly positive limit c(1-c). -/
def varyingGateStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (model : PrefixModel Ω)
    (lambda : ℝ), 0 < lambda → ∀ (r : ℕ), 0 < r → ∀ (readings : Fin r → readingValue)
      (partitions : ∀ Y : ℝ, primePartitionValue (primeWindowValue lambda Y) r
        (extraCountValue lambda)),
    balancedValue lambda r partitions →
    let c := gateConstantValue lambda r
    let μ := model.M ⟨1, by norm_num⟩
    let G := fun Y x => gateValue (partitions Y) readings (model.z x)
    let error := fun Y => (∫ x, G Y x * G Y x ∂μ) - c * (∫ x, G Y x ∂μ)
    (0 < c ∧ c < 1) ∧
    (∀ Y, Measurable (G Y) ∧ ∀ x, G Y x ∈ Set.Icc (0 : ℝ) 1 ∧
      G Y x * G Y x = G Y x) ∧
    Tendsto error atTop (𝓝 (c * (1 - c))) ∧ ¬ Tendsto error atTop (𝓝 0)

end

end ArithmeticShiftLaws.D6SamplingSpecs
