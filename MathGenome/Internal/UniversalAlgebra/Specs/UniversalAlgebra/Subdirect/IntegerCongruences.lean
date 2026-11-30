import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GroupCongruences
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Monolith
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Nat.Prime.Defs

universe s

namespace UniversalAlgebra.IntegerCongruenceSpec

open CongruenceLatticeSpec GroupModuleSignatureSpec SubdirectClassificationSpec

attribute [local instance] latticeValue

private def signature : Signature.{s} := groupSignatureValue.{s}

def IntegerGroupAlgebraType :=
  Algebra signature.{s} (Multiplicative ℤ)

def integerGroupAlgebraValue : Algebra signature.{s} (Multiplicative ℤ) :=
  groupAlgebraValue.{0, s} (Multiplicative ℤ)

/-- The canonical group operations act on the integers as addition, negation, and zero. -/
def IntegerGroupAlgebraOperations : Prop :=
  (∀ a : Fin 2 → ℤ,
    (integerGroupAlgebraValue.{s}.op ⟨.mul⟩ (fun i => Multiplicative.ofAdd (a i))).toAdd =
      a 0 + a 1) ∧
  (∀ a : Fin 1 → ℤ,
    (integerGroupAlgebraValue.{s}.op ⟨.inv⟩ (fun i => Multiplicative.ofAdd (a i))).toAdd =
      -a 0) ∧
  (∀ a : Fin 0 → ℤ,
    (integerGroupAlgebraValue.{s}.op ⟨.one⟩ (fun i => Multiplicative.ofAdd (a i))).toAdd = 0)

def IntegerCongruenceCorrespondence : Prop :=
  ∃ e : Congruence integerGroupAlgebraValue.{s} ≃o AddSubgroup ℤ,
    (∀ θ x, x ∈ e θ ↔ θ (Multiplicative.ofAdd x) (Multiplicative.ofAdd 0)) ∧
    (∀ H x y, e.symm H (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ x - y ∈ H)

/-- The unique nonnegative generator of an additive subgroup, including the zero subgroup. -/
def IntegerSubgroupClassification : Prop :=
  ∀ H : AddSubgroup ℤ, ∃! m : ℕ, H = AddSubgroup.zmultiples (m : ℤ)

def IntegerSubgroupInclusion : Prop :=
  ∀ m k : ℕ, AddSubgroup.zmultiples (m : ℤ) ≤ AddSubgroup.zmultiples (k : ℤ) ↔ k ∣ m

def IntegerSubgroupIntersectionWitness : Prop :=
  ∀ m k : ℕ, 0 < m → 0 < k →
    (m : ℤ) * k ∈ AddSubgroup.zmultiples (m : ℤ) ⊓ AddSubgroup.zmultiples (k : ℤ) ∧
    (m : ℤ) * k ≠ 0

def IntegerPrimePowerIntersection : Prop :=
  ∀ p : ℕ, p.Prime →
    (⨅ n : {n : ℕ // 1 ≤ n}, AddSubgroup.zmultiples (↑(p ^ n.val) : ℤ)) = ⊥

def IntegerBottomInfIrred : Prop :=
  InfIrred (⊥ : Congruence integerGroupAlgebraValue.{s})

def IntegerBottomNotCompletelyMeetIrreducible : Prop :=
  ¬completelyMeetIrreducibleValue (⊥ : Congruence integerGroupAlgebraValue.{s})

def IntegerNotSubdirectlyIrreducible : Prop :=
  ¬subdirectlyIrreducibleValue integerGroupAlgebraValue.{s}

end UniversalAlgebra.IntegerCongruenceSpec
