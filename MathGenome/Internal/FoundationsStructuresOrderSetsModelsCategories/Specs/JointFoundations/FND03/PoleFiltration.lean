import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SumFormula
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section
namespace JointFoundations.FND03.Valued
universe u
variable (k R : Type u) [Field k] [Field R] [Algebra k R]

/-- All nontrivial places trivial on the constants, up to equivalence. -/
abbrev FunctionPlace :=
  {A : ValuationSubring R // (∀ c : k, algebraMap k R c ∈ A) ∧ ∃ x : R, x ∉ A}

def rationalCenter (A : ValuationSubring (RatFunc k)) : Option k → Prop
  | none => 1 < A.valuation RatFunc.X
  | some c => A.valuation (RatFunc.X - RatFunc.C c) < 1

variable [Algebra (RatFunc k) R]

def placeBelow (A : FunctionPlace k R) :=
  A.val.comap (algebraMap (RatFunc k) R)

def poleBound (e : ∀ A : FunctionPlace k R, Gamma A.val ≃+o ℤ)
    (n : ℕ) (x : R) : Prop :=
  ∀ A : FunctionPlace k R, (↑((e A).symm (-(n : ℤ))) : WithTop (Gamma A.val)) ≤ value A.val x

namespace Laws

def pole_filtration : Prop :=
  ∀ (k R : Type u) [Field k] [Field R] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra k R] [Algebra (RatFunc k) R] [IsScalarTower k (RatFunc k) R]
    [FiniteDimensional (RatFunc k) R] [Algebra.IsSeparable (RatFunc k) R],
    (∀ A : FunctionPlace k R, ∃! c, rationalCenter k (placeBelow k R A) c) ∧
    (∀ c, ∀ A B : FunctionPlace k R, rationalCenter k (placeBelow k R A) c →
      rationalCenter k (placeBelow k R B) c → placeBelow k R A = placeBelow k R B) ∧
    (∀ c, {A : FunctionPlace k R | rationalCenter k (placeBelow k R A) c}.Finite) ∧
    (∀ x : R, {A : FunctionPlace k R | x ∉ A.val}.Finite) ∧
    (∀ x : R, x ∉ Set.range (algebraMap k R) → ∃ A : FunctionPlace k R, x ∉ A.val) ∧
    ∃ (e : ∀ A : FunctionPlace k R, Gamma A.val ≃+o ℤ)
      (V : ℕ → Submodule k R) (height : R → ℕ),
      (∀ n x, x ∈ V n ↔ poleBound k R e n x) ∧ Monotone V ∧
      (∀ x, ∃ n, x ∈ V n) ∧ (∀ x, x ∈ V 0 ↔ x ∈ Set.range (algebraMap k R)) ∧
      (∀ n x, x ∈ V n ↔ height x ≤ n) ∧ (∀ x, height (x ^ p) = p * height x)
end Laws
end JointFoundations.FND03.Valued
