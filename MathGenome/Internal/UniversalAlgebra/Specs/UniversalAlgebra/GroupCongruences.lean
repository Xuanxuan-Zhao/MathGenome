import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruence
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GroupModuleSignatures
import Mathlib.Algebra.Group.Subgroup.Defs

universe s u

namespace UniversalAlgebra.GroupCongruenceSpec

open GroupModuleSignatureSpec
-- Explicit result types let instance synthesis see the signature and carrier.
private def signature : Signature.{s} := groupSignatureValue.{s}

private def interpretation (G : Type u) [Group G] : Algebra signature.{s} G :=
  groupAlgebraValue.{u, s} G

/-- The A12 correspondence, with the identity class as forward map and the
right difference as the inverse relation. -/
def GroupCorrespondence : Prop :=
  ∀ (G : Type u) [Group G],
    ∃ e : Congruence (interpretation.{s, u} G) ≃o {N : Subgroup G // N.Normal},
      (∀ θ x, x ∈ (e θ).1 ↔ θ x 1) ∧
      (∀ N x y, e.symm N x y ↔ x * y⁻¹ ∈ N.1)

/-- The pointwise criterion used to turn equation pairs into relators in B08. -/
def GroupRelation : Prop :=
  ∀ {G : Type u} [Group G] (θ : Congruence (interpretation.{s, u} G)) (x y : G),
    θ x y ↔ θ (x * y⁻¹) 1

/-- The same correspondence under additive notation, including nonabelian groups. -/
def AdditiveGroupCorrespondence : Prop :=
  ∀ (A : Type u) [AddGroup A],
    ∃ e : Congruence (interpretation.{s, u} (Multiplicative A)) ≃o
        {N : AddSubgroup A // N.Normal},
      (∀ θ x, x ∈ (e θ).1 ↔ θ (Multiplicative.ofAdd x) (Multiplicative.ofAdd 0)) ∧
      (∀ N x y, e.symm N (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ x - y ∈ N.1)

/-- For abelian groups, the correspondence ranges over all additive subgroups. -/
def AbelianGroupCorrespondence : Prop :=
  ∀ (A : Type u) [AddCommGroup A],
    ∃ e : Congruence (interpretation.{s, u} (Multiplicative A)) ≃o AddSubgroup A,
      (∀ θ x, x ∈ e θ ↔ θ (Multiplicative.ofAdd x) (Multiplicative.ofAdd 0)) ∧
      (∀ N x y, e.symm N (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔ x - y ∈ N)

end UniversalAlgebra.GroupCongruenceSpec
