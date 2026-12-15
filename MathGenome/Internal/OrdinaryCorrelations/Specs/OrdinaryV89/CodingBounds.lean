import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingWeight
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
open OrdinaryV89.CodingWeightSpec
open scoped BigOperators

namespace OrdinaryV89.CodingBoundsSpec

noncomputable section

/-- The mass at a divisor in the pushforward of the independent pair law. -/
def productMass (π₁ π₂ : DivisorLaw) (c : ℕ+) : ℝ := by
  classical
  exact ∑ ab ∈ π₁.mass.support ×ˢ π₂.mass.support,
    if ab.1 * ab.2 = c then π₁.mass ab.1 * π₂.mass ab.2 else 0

/-- The downstairs cutoff for the product of two weights. -/
def productCutoff {P Q : Finset Nat.Primes} (w₁ : Cutoff P) (w₂ : Cutoff Q) :
    Cutoff (P ∪ Q) := by
  classical
  refine ⟨fun z => w₁.toFun z * w₂.toFun z, w₁.measurable.mul w₂.measurable, ?_, ?_⟩
  · intro z
    exact ⟨mul_nonneg (w₁.bounds z).1 (w₂.bounds z).1,
      (mul_le_mul_of_nonneg_right (w₁.bounds z).2 (w₂.bounds z).1).trans (by simpa using (w₂.bounds z).2)⟩
  · intro z t h
    rw [w₁.dependsOn z t (fun p hp => h p (Finset.mem_union_left Q hp)),
      w₂.dependsOn z t (fun p hp => h p (Finset.mem_union_right P hp))]

def nonnegativeStatement : Prop :=
  ∀ {P : Finset Nat.Primes} (π : DivisorLaw) (w : Cutoff P) (z : ProfiniteInt),
    0 ≤ weight π w z

def integralStatement : Prop :=
  ∀ {P : Finset Nat.Primes} (π : DivisorLaw) (w : Cutoff P),
    (∫ z, weight π w z ∂ProfiniteInt.haar) = (∫ z, w.toFun z ∂ProfiniteInt.haar) ∧
    (∫ z, w.toFun z ∂ProfiniteInt.haar) ≤ 1

def secondMomentStatement : Prop :=
  ∀ {P : Finset Nat.Primes} (π : DivisorLaw) (w : Cutoff P) (M : ℝ),
    (∀ z, weight π w z ≤ M) → (∫ z, weight π w z ^ 2 ∂ProfiniteInt.haar) ≤ M

def dilationStatement : Prop :=
  ∀ {P : Finset Nat.Primes} (π : DivisorLaw) (w : Cutoff P),
    π.usesPrimes P → ∀ s : ℕ+, (∀ p ∈ P, ¬p.val ∣ (s : ℕ)) →
      (∀ z : ProfiniteInt, weight π w (((s : ℕ) : ProfiniteInt) * z) = weight π w z) ∧
      (∀ z : ProfiniteInt, ProfiniteInt.Divides (s : ℕ) z → weight π w (quotient s z) =
        weight π w z)

def productStatement : Prop :=
  ∀ {P Q : Finset Nat.Primes} (π₁ π₂ : DivisorLaw) (w₁ : Cutoff P) (w₂ : Cutoff Q),
    π₁.usesPrimes P → π₂.usesPrimes Q → Disjoint P Q →
    ∃ π : DivisorLaw,
      (∀ c, π.mass c = productMass π₁ π₂ c) ∧ π.usesPrimes (P ∪ Q) ∧
      (∀ z, weight π (productCutoff w₁ w₂) z = weight π₁ w₁ z * weight π₂ w₂ z) ∧
      (∫ z, weight π (productCutoff w₁ w₂) z ∂ProfiniteInt.haar) =
        (∫ z, weight π₁ w₁ z ∂ProfiniteInt.haar) *
        (∫ z, weight π₂ w₂ z ∂ProfiniteInt.haar)

end

end OrdinaryV89.CodingBoundsSpec
