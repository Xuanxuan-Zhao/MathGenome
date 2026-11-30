import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions

universe s u

namespace UniversalAlgebra.DayShiftingSpec

/-- With the middle entries related by a congruence, the Day evaluations
detect whether the outer entries are related by that congruence. -/
def RelIffEvalType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    {n : ℕ} {m : Fin (n + 1) → Term S (Fin 4)},
    TermConditionsSpec.dayValue M m →
    ∀ (δ : Congruence M) {a b c d : A}, δ.r b d →
      (δ.r a c ↔ ∀ i : Fin (n + 1),
        δ.r (TermSyntaxSpec.evalValue M ![a, a, c, c] (m i))
          (TermSyntaxSpec.evalValue M ![a, b, d, c] (m i)))

/-- The shift holds for every reflexive compatible relation whose intersection
with the first congruence is contained in the second congruence. -/
def ShiftType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    {n : ℕ} {m : Fin (n + 1) → Term S (Fin 4)},
    TermConditionsSpec.dayValue M m →
    ∀ {R : A → A → Prop}, (∀ x, R x x) → Compatible M R →
      ∀ (θ δ : Congruence M) {a b c d : A}, R a b → R c d →
        θ.r a c → θ.r b d →
        (∀ ⦃x y : A⦄, R x y ∧ θ.r x y → δ.r x y) →
        δ.r b d → δ.r a c

end UniversalAlgebra.DayShiftingSpec
