import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.TraceTransport
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.TraceQuotient

/-! Polynomial transport and simplicity of trace quotients. -/

universe s u

namespace TopicsUA.Tame

open UniversalAlgebra

/-- For a prime congruence interval, ambient unary polynomials identify the
induced algebras of its traces up to polynomial equivalence. Each trace
quotient is simple and its nonconstant unary polynomials are permutations. -/
theorem trace_theorem
    {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} (h : IsPrimeInterval α β) :
    (∀ {U V N P : Set A}, IsMinimalSet α β U → IsMinimalSet α β V →
      IsTrace α β U N → IsTrace α β V P →
      ∃ (e : N ≃ P) (f r : A → A),
        AreInversePolynomialRestrictions M e f r ∧
        PolynomiallyEquivalent (inducedAlgebra M N) (inducedAlgebra M P) e ∧
        ∀ (θ : Congruence M) (x y : N), θ (e x : A) (e y : A) ↔ θ (x : A) (y : A)) ∧
    (∀ {U N : Set A}, IsMinimalSet α β U → IsTrace α β U N →
      Nontrivial (TraceQuotient α N) ∧
      (∀ θ : Congruence (traceQuotientAlgebra α N), θ = ⊥ ∨ θ = ⊤) ∧
      ∀ g : TraceQuotient α N → TraceQuotient α N,
        IsUnaryPolynomial (traceQuotientAlgebra α N) g →
        (∃ x y, g x ≠ g y) → Function.Bijective g) := by
  constructor
  · intro U V N P hU hV hN hP
    exact hN.exists_polynomial_transport h hU hV hP
  · intro U N hU hN
    obtain ⟨hNontrivial, hCongruences⟩ := hN.trace_quotient_simple h hU
    exact ⟨hNontrivial, hCongruences, hN.trace_quotient_unary_polynomial_bijective h hU⟩

end TopicsUA.Tame
