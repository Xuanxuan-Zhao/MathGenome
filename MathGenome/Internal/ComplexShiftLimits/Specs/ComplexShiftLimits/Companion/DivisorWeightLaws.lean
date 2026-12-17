import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorWeights
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrefixModel
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBounds
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDivision
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory ProbabilityTheory OrdinaryV89
open scoped ENNReal

namespace ComplexShiftLimits.Companion.DivisorWeightLawsSpec

open DivisorWeightsSpec (weightValue usesPrimesValue quotientValue)
open CodingWeightSpec (DivisorLaw Cutoff)
noncomputable section

universe u

def weightProperties : Prop :=
  ∀ {P : Finset Nat.Primes} (π : DivisorLaw) (w : Cutoff P),
    (∀ z, 0 ≤ weightValue π w z) ∧ Measurable (weightValue π w) ∧
    (∫ z, weightValue π w z ∂ProfiniteInt.haar) = (∫ z, w.toFun z ∂ProfiniteInt.haar) ∧
    (∫ z, w.toFun z ∂ProfiniteInt.haar) ≤ 1 ∧
    ∀ M : ℝ, (∀ z, weightValue π w z ≤ M) →
      (∫ z, weightValue π w z ^ 2 ∂ProfiniteInt.haar) ≤ M

def dilation : Prop :=
  ∀ {P : Finset Nat.Primes} (π : DivisorLaw) (w : Cutoff P),
    usesPrimesValue π P → ∀ s : ℕ+, (∀ p ∈ P, ¬p.val ∣ (s : ℕ)) →
      (∀ z : ProfiniteInt, weightValue π w (((s : ℕ) : ProfiniteInt) * z) = weightValue π w z) ∧
      (∀ z : ProfiniteInt, ProfiniteInt.Divides (s : ℕ) z →
        weightValue π w (quotientValue s z) = weightValue π w z)

def product : Prop :=
  ∀ {P Q : Finset Nat.Primes} (π₁ π₂ : DivisorLaw) (w₁ : Cutoff P) (w₂ : Cutoff Q),
    usesPrimesValue π₁ P → usesPrimesValue π₂ Q → Disjoint P Q →
    ∃ π : DivisorLaw,
      (∀ c, π.mass c = CodingBoundsSpec.productMass π₁ π₂ c) ∧
      usesPrimesValue π (P ∪ Q) ∧
      (∀ z, weightValue π (CodingBoundsSpec.productCutoff w₁ w₂) z =
        weightValue π₁ w₁ z * weightValue π₂ w₂ z) ∧
      (∫ z, weightValue π (CodingBoundsSpec.productCutoff w₁ w₂) z ∂ProfiniteInt.haar) =
        (∫ z, weightValue π₁ w₁ z ∂ProfiniteInt.haar) *
        (∫ z, weightValue π₂ w₂ z ∂ProfiniteInt.haar)

def singleDivisor : Prop :=
  ∀ e : ℕ+, letI : NeZero (e : ℕ) := ⟨e.ne_zero⟩
    ∃ (P : Finset Nat.Primes) (π : DivisorLaw) (w : Cutoff P),
      π.mass = Finsupp.single e 1 ∧ usesPrimesValue π P ∧
      (∀ z, w.toFun z = 1) ∧
      (∀ z, weightValue π w z = (ApDivisionSpec.zeroClass (e : ℕ)).indicator
        (fun _ => ((e : ℕ) : ℝ)) z) ∧
      ProfiniteInt.haar (ApDivisionSpec.zeroClass (e : ℕ)) = ((e : ℕ) : ℝ≥0∞)⁻¹ ∧
      ProfiniteInt.haar.withDensity (fun z => ENNReal.ofReal (weightValue π w z)) =
        cond ProfiniteInt.haar (ApDivisionSpec.zeroClass (e : ℕ))

open CodingModelSpec (PrefixModel)

/-- Conditioning works for every integrable real test on the prefix, including
bounded tests measurable for the completed prefix law. -/
def prefixConditioning : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (A : PrefixModel Ω) (t : CodingModelSpec.Cutoff)
    {P : Finset Nat.Primes} (π : DivisorLaw) (w : Cutoff P) (i : ℤ)
    (f : Ω → ℝ), Integrable f (A.M t) →
    (∫ x, weightValue π w (A.z x + (i : ProfiniteInt)) * f x ∂A.M t) =
      ∑ a ∈ π.mass.support, π.mass a *
        (∫ x, w.toFun (quotientValue a (A.z x + (i : ProfiniteInt))) * f x
          ∂cond (A.M t) {x | ProfiniteInt.Divides (a : ℕ) (A.z x + (i : ProfiniteInt))})

/-- At the origin the dilation law gives the same average on divided prefixes. -/
def prefixDilation : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (A : PrefixModel Ω) (t : CodingModelSpec.Cutoff)
    {P : Finset Nat.Primes} (π : DivisorLaw) (w : Cutoff P)
    (f : Ω → ℝ), Integrable f (A.M t) →
    (∫ x, weightValue π w (A.z x) * f x ∂A.M t) =
      ∑ a ∈ π.mass.support, π.mass a *
        (∫ x, w.toFun (A.z x) * f (A.D a x)
          ∂A.M ⟨t.val / (a.val : ℝ), div_pos t.property (Nat.cast_pos.mpr a.property)⟩)

end

end ComplexShiftLimits.Companion.DivisorWeightLawsSpec
