import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.EquationalCompleteness
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Derivations
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.QuotientModel
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.SemanticConsequence
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Substitution

universe s x u

namespace UniversalAlgebra

variable {S : Signature.{s}} {X : Type x} {E : Set (Term S X × Term S X)} {p q : Term S X}

/-- Each rule preserves validity in any algebra satisfying the premises. -/
theorem EquationalDerivation.sound (h : EquationalDerivation E p q) {A : Type u}
    (M : Algebra S A)
    (hE : ∀ ⦃a b : Term S X⦄, (a, b) ∈ E → M.SatisfiesIdentity a b) :
    M.SatisfiesIdentity p q := by
  induction h with
  | premise h => exact hE h
  | refl p => exact fun _ => rfl
  | symm _ ih => exact fun v => (ih v).symm
  | trans _ _ ih₁ ih₂ => exact fun v => (ih₁ v).trans (ih₂ v)
  | app σ _ ih => exact fun v => congrArg (M.op σ) (funext fun i => ih i v)
  | subst f _ ih =>
    intro v
    change Term.eval M v (Term.subst f _) = Term.eval M v (Term.subst f _)
    simpa only [Term.eval_subst] using ih (Term.eval M v ∘ f)

namespace SemanticConsequence

/-- Soundness and completeness for finite equational derivations. -/
theorem iff_derivable [Infinite X] (E : Set (Term S X × Term S X)) (p q : Term S X) :
    SemanticConsequence E p q ↔ EquationalDerivation E p q := by
  constructor
  · intro h
    let θ := Congruence.fullyInvariantGenerated E
    let Q : NonemptyAlg.{s, max s x} S :=
      ⟨⟨Quotient θ.toSetoid, θ.quotientAlgebra⟩, Congruence.fullyInvariantQuotient_nonempty E⟩
    have hQ := h Q (Congruence.fullyInvariantQuotient_satisfies E)
    have hrelated : θ p q := (Congruence.fullyInvariantQuotient_eval_eq_iff E p q).1
      (hQ (θ.quotientMap ∘ Term.variable))
    exact (EquationalDerivation.iff_fullyInvariantGenerated E p q).2 hrelated
  · intro h A hA
    exact h.sound A.val.algebra hA

/-- Testing consequence in the term quotient's universe suffices for every carrier universe. -/
theorem satisfies [Infinite X] (h : SemanticConsequence E p q) {A : Type u} (M : Algebra S A)
    (hE : ∀ ⦃a b : Term S X⦄, (a, b) ∈ E → M.SatisfiesIdentity a b) :
    M.SatisfiesIdentity p q :=
  ((iff_derivable E p q).1 h).sound M hE

/-- An equational consequence already follows from finitely many premises. -/
theorem finite_subset [Infinite X] (h : SemanticConsequence E p q) :
    ∃ F : Set (Term S X × Term S X), F.Finite ∧ F ⊆ E ∧ SemanticConsequence F p q := by
  obtain ⟨F, hfinite, hsubset, hderiv⟩ := ((iff_derivable E p q).1 h).finite_subset
  exact ⟨F, hfinite, hsubset, (iff_derivable F p q).2 hderiv⟩

end SemanticConsequence
end UniversalAlgebra
