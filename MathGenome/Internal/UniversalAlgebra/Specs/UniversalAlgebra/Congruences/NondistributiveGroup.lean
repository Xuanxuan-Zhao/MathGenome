import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.CompleteLattice
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GroupModuleSignatures
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.ZMod.Defs
import Mathlib.SetTheory.Cardinal.Finite

universe s

namespace UniversalAlgebra.NondistributiveGroupSpec

/-- D12's group counterexample, with the three order-two subgroups and their
images under the inverse of the unit-class correspondence. -/
def GroupCounterexample : Prop :=
  let A := ZMod 2 × ZMod 2
  let M : Algebra GroupModuleSignatureSpec.groupSignatureValue.{s} (Multiplicative A) :=
    GroupModuleSignatureSpec.groupAlgebraValue.{0, s} (Multiplicative A)
  letI : CompleteLattice (Congruence M) := CongruenceLatticeSpec.latticeValue
  ∃ U V W : AddSubgroup A,
    U.Normal ∧ V.Normal ∧ W.Normal ∧
    Nat.card U = 2 ∧ Nat.card V = 2 ∧ Nat.card W = 2 ∧
    U ≠ V ∧ U ≠ W ∧ V ≠ W ∧
    U ⊓ V = ⊥ ∧ U ⊓ W = ⊥ ∧ V ⊓ W = ⊥ ∧
    U ⊔ V = ⊤ ∧ U ⊔ W = ⊤ ∧ V ⊔ W = ⊤ ∧
    ∃ e : Congruence M ≃o AddSubgroup A,
      (∀ θ x, x ∈ e θ ↔ θ.r (Multiplicative.ofAdd x) (Multiplicative.ofAdd 0)) ∧
      let α := e.symm U
      let β := e.symm V
      let γ := e.symm W
      α ⊓ β = ⊥ ∧ α ⊓ γ = ⊥ ∧ β ⊓ γ = ⊥ ∧
      α ⊔ β = ⊤ ∧ α ⊔ γ = ⊤ ∧ β ⊔ γ = ⊤ ∧
      α ⊓ (β ⊔ γ) ≠ (α ⊓ β) ⊔ (α ⊓ γ)

end UniversalAlgebra.NondistributiveGroupSpec
