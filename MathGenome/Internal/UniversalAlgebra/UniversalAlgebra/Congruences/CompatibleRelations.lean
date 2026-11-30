import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.CompatibleRelations
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.TermSyntax

universe s x u

namespace UniversalAlgebra.Compatible

variable {S : Signature.{s}} {X : Type x} {A : Type u}
  {M : Algebra S A} {R Q : A → A → Prop}

/-- A term sends coordinatewise related assignments to related values. -/
theorem eval (h : Compatible M R) (t : Term S X) {v w : X → A}
    (hvw : ∀ i, R (v i) (w i)) : R (Term.eval M v t) (Term.eval M w t) := by
  induction t with
  | var i =>
      simpa only [Term.eval_var] using hvw i
  | app σ children ih =>
      simp only [Term.eval_app]
      exact h σ _ _ ih

/-- The composite of two compatible relations is compatible. -/
theorem comp (hR : Compatible M R) (hQ : Compatible M Q) :
    Compatible M (Relation.Comp R Q) := by
  intro σ a c hac
  change ∀ i, ∃ b, R (a i) b ∧ Q b (c i) at hac
  let b : Fin (S.arity σ) → A := fun i => Classical.choose (hac i)
  have hab : ∀ i, R (a i) (b i) := fun i => (Classical.choose_spec (hac i)).1
  have hbc : ∀ i, Q (b i) (c i) := fun i => (Classical.choose_spec (hac i)).2
  -- At arity zero, the middle tuple is empty and its value is the constant.
  exact ⟨M.op σ b, hR σ a b hab, hQ σ b c hbc⟩

end UniversalAlgebra.Compatible
