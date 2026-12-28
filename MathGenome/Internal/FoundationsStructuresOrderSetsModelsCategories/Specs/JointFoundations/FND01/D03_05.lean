import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field

namespace Specs.JointFoundations.FND01

def extendClosureEquiv : Prop :=
  ∀ {F F' : Type*} [Field F] [Field F'] (σ : F ≃+* F')
    (K K' : Type*) [Field K] [Field K'] [Algebra F K] [Algebra F' K']
    [IsAlgClosure F K] [IsAlgClosure F' K'],
    ∃ e : K ≃+* K', ∀ a : F, e (algebraMap F K a) = algebraMap F' K' (σ a)

def transportAlgebraicElements : Prop :=
  ∀ {F F' E E' : Type*} [Field F] [Field F'] [Field E] [Field E']
    [Algebra F E] [Algebra F' E'] (σ : F ≃+* F') (h : E ≃+* E')
    (_compat : ∀ a : F, h (algebraMap F E a) = algebraMap F' E' (σ a)) (x : E),
    (IsAlgebraic F x ↔ IsAlgebraic F' (h x)) ∧
    (IsAlgebraic F x → minpoly F' (h x) = (minpoly F x).map σ.toRingHom)

def closureExtensionNonunique : Prop :=
  ∃ e₁ e₂ : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ,
    e₁ ≠ e₂ ∧
    (∀ q : ℚ, e₁ (algebraMap ℚ (AlgebraicClosure ℚ) q) = algebraMap ℚ (AlgebraicClosure ℚ) q) ∧
    (∀ q : ℚ, e₂ (algebraMap ℚ (AlgebraicClosure ℚ) q) = algebraMap ℚ (AlgebraicClosure ℚ) q)

end Specs.JointFoundations.FND01
