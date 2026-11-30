import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruence
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GroupModuleSignatures
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Order.Hom.Basic

namespace UniversalAlgebra.ModuleCongruenceSpec

universe r u

open GroupModuleSignatureSpec

/-- Congruences and submodules correspond by the zero-class and difference formulas. -/
def Correspondence : Prop :=
  ∀ (R : Type r) [Ring R] (M : Type u) [AddCommGroup M] [Module R M],
    ∃ e : Congruence (moduleAlgebraValue R M) ≃o Submodule R M,
      (∀ (θ : Congruence (moduleAlgebraValue R M)) (x : M), x ∈ e θ ↔ θ x 0) ∧
      (∀ (N : Submodule R M) (x y : M), e.symm N x y ↔ x - y ∈ N)

/-- The difference of related elements belongs to the zero class, and conversely. -/
def RelIff : Prop :=
  ∀ {R : Type r} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
    (θ : Congruence (moduleAlgebraValue R M)) (x y : M),
    θ x y ↔ θ (x - y) 0

end UniversalAlgebra.ModuleCongruenceSpec
