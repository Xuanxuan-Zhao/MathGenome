import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs

/-! The free left module in Auxiliary Result S01. -/

namespace Specs.UniversalAlgebra.FreeModules

universe u v w

/-- The left module operations on the finitely supported coefficient functions
are coordinatewise. -/
def coordinatewiseOperations : Prop :=
  ∀ (R : Type u) (X : Type v) [Ring R] (a b : X →₀ R) (r : R) (x : X),
    (0 : X →₀ R) x = 0 ∧
    (a + b) x = a x + b x ∧
    (-a) x = -(a x) ∧
    (r • a) x = r * a x

/-- The canonical basis vectors have coefficient one at the indicated index. -/
def standardBasis : Prop :=
  ∀ (R : Type u) (X : Type v) [Ring R],
    ∃ basis : Module.Basis X R (X →₀ R), ∀ x, basis x = Finsupp.single x 1

/-- Every assignment of generators into a left module extends uniquely. -/
def uniqueExtension : Prop :=
  ∀ (R : Type u) (X : Type v) (M : Type w) [Ring R] [AddCommGroup M] [Module R M]
    (assignment : X → M),
    ∃! f : (X →₀ R) →ₗ[R] M, ∀ x, f (Finsupp.single x 1) = assignment x

/-- A linear extension evaluates by summing over the support of the coefficient function. -/
def extensionFormula : Prop :=
  ∀ (R : Type u) (X : Type v) (M : Type w) [Ring R] [AddCommGroup M] [Module R M]
    (assignment : X → M) (f : (X →₀ R) →ₗ[R] M),
    (∀ x, f (Finsupp.single x 1) = assignment x) →
    ∀ c : X →₀ R, f c = ∑ x ∈ c.support, c x • assignment x

/-- The free module on the empty set is the zero module. -/
def emptyGenerators : Prop :=
  ∀ (R : Type u) (X : Type v) [Ring R] [IsEmpty X] (c : X →₀ R), c = 0

end Specs.UniversalAlgebra.FreeModules
