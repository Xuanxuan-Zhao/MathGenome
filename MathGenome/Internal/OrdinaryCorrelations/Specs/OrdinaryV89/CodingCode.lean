import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingObservable
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingWeight
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApEntropyDefs

open Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.CodingCodeSpec

noncomputable section

open CodingModelSpec (PrefixModel PrefixData)
open CodingObservableSpec (Observable word)
open CodingWeightSpec (DivisorLaw primesAbove weight)

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}

/-- Data for one block of positive length. The message and word live on the same
sample space, with no divisor argument. A finite alphabet is indexed by `Fin`. -/
structure Block (P : PrefixModel Ω) (N : ℕ+) where
  T : CodingModelSpec.Cutoff
  T_ge_one : 1 ≤ T.val
  law : DivisorLaw
  support_bounds : ∀ a ∈ law.mass.support,
    T.val ≤ ((a : ℕ) : ℝ) ∧ ((a : ℕ) : ℝ) ≤ 2 * T.val ∧
      ((a : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) ^ (1 / 4 : ℝ)
  primes : Finset Nat.Primes
  primes_le : ∀ p ∈ primes, p.val ≤ (N : ℕ)
  uses_primes : law.usesPrimes primes
  w₀ : CodingWeightSpec.Cutoff primes
  M : ℝ
  M_ge_one : 1 ≤ M
  M_le : M ≤ ((N : ℕ) : ℝ) ^ (1 / 8 : ℝ)
  weight_le : ∀ z, weight law w₀ z ≤ M
  alphabetSize : ℕ
  C : Ω → Fin alphabetSize
  measurable_C : NullMeasurable C P.toPrefixData.reference
  B : Ω → Fin (N : ℕ) → ℝ
  bounded_B : ∀ x i, |B x i| ≤ 1
  readable_B : EventuallyMeasurable
    (P.toPrefixData.lowPrimeInformation ((N : ℕ) : ℝ) ⊔
      MeasurableSpace.comap C inferInstance) (ae (P.M T)) B

variable {N : ℕ+}

/-- The weight associated with the block's divisor law and cutoff. -/
def blockWeight (D : Block P N) : ProfiniteInt → ℝ := weight D.law D.w₀

/-- Haar mass of the cutoff, which tends to one along a code sequence. -/
def cutoffMass (D : Block P N) : ℝ :=
  ∫ z, D.w₀.toFun z ∂ProfiniteInt.haar

/-- Conditional entropy in nats. The ambient measure is completed so that
the invariant information in the conditioning field is included. -/
def messageEntropy (D : Block P N) : ℝ :=
  ApEntropyDefsSpec.conditionalEntropyReal (P.M D.T).completion
    (P.toPrefixData.lowPrimeInformation ((N : ℕ) : ℝ)) D.C

/-- Expected weighted reconstruction error on one sample, at power `r`. -/
def error (D : Block P N) (O : Observable P) (r : ℕ) : ℝ :=
  P.toPrefixData.expectation D.T fun x =>
    (∑ i : Fin (N : ℕ),
      blockWeight D (P.z x + (i.val : ProfiniteInt)) *
        |word O (N : ℕ) x i - D.B x i| ^ r) / ((N : ℕ) : ℝ)

/-- The absolute error denoted by ε in the common prediction theorem. -/
def absoluteError (D : Block P N) (O : Observable P) : ℝ := error D O 1

/-- The common entropy requirement in the two code predicates. -/
def entropySaving (D : Block P N) (κ : ℝ) : Prop :=
  D.M * (1 + messageEntropy D) / ((N : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) ^ (-κ)

variable {length : ℕ → ℕ+}

/-- Block lengths diverge and the weights use primes escaping every fixed bound.
The prime condition also allows the empty set. -/
def asymptoticData (D : ∀ j, Block P (length j)) : Prop :=
  Tendsto (fun j => (length j : ℕ)) atTop atTop ∧
    (∀ bound, ∀ᶠ j in atTop, primesAbove (D j).primes bound) ∧
    Tendsto (fun j => cutoffMass (D j)) atTop (𝓝 1)

/-- The squared-error code of the weighted coding theorem, with a fixed positive
saving exponent. -/
def squaredCode (O : Observable P) (D : ∀ j, Block P (length j)) (κ : ℝ) : Prop :=
  0 < κ ∧ asymptoticData D ∧ (∀ j, entropySaving (D j) κ) ∧
    Tendsto (fun j => error (D j) O 2) atTop (𝓝 0)

/-- The absolute-error code assumed by the common prediction theorem. -/
def absoluteCode (O : Observable P) (D : ∀ j, Block P (length j)) (κ : ℝ) : Prop :=
  0 < κ ∧ κ < 1 ∧ asymptoticData D ∧ (∀ j, entropySaving (D j) κ) ∧
    Tendsto (fun j => absoluteError (D j) O) atTop (𝓝 0)

def blockType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixModel Ω → ℕ+ → Type u
def blockValue : blockType := @Block
def blockWeightType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}, Block P N → ProfiniteInt → ℝ
def blockRealType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}, Block P N → ℝ
def errorType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+},
    Block P N → Observable P → ℕ → ℝ
def absoluteErrorType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}, Block P N → Observable P → ℝ
def entropySavingType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}, Block P N → ℝ → Prop
def asymptoticDataType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} {length : ℕ → ℕ+},
    (∀ j, Block P (length j)) → Prop
def codeType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} {length : ℕ → ℕ+},
    Observable P → (∀ j, Block P (length j)) → ℝ → Prop

end
end OrdinaryV89.CodingCodeSpec
