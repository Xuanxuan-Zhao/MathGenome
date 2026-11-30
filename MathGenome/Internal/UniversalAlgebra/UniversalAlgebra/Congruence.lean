import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruence

universe s u

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

theorem compatible_iff (M : Algebra S A) (R : A → A → Prop) :
    Compatible M R ↔
      ∀ (σ : S.Symbol) (a b : Fin (S.arity σ) → A),
        (∀ i, R (a i) (b i)) → R (M.op σ a) (M.op σ b) :=
  Iff.rfl

namespace Congruence

/-- Bundle a setoid with its operation compatibility. -/
def ofSetoid (t : Setoid A) (h : Compatible M t.r) : Congruence M where
  toSetoid := t
  compatible := h

@[ext]
theorem ext {θ φ : Congruence M} (h : ∀ x y, θ x y ↔ φ x y) : θ = φ :=
  toSetoid_injective (Setoid.ext h)

theorem le_iff {θ φ : Congruence M} : θ ≤ φ ↔ ∀ ⦃x y⦄, θ x y → φ x y :=
  Iff.rfl

end Congruence
end UniversalAlgebra
