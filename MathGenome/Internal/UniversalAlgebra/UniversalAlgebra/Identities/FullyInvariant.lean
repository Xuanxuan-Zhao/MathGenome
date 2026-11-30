import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RelativeFreeKernel
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Substitution

universe s x u w

namespace UniversalAlgebra

variable {S : Signature.{s}} {X : Type x}

/-- An endomorphism acts by simultaneous substitution of its variable images. -/
theorem Term.endomorphism_eq_substHom (f : Hom (Term.algebra S X) (Term.algebra S X)) :
    f = Term.substHom (fun a => f (Term.var a)) :=
  Term.substHom_unique _ f (fun _ => rfl)

namespace Congruence

/-- Full invariance means preservation by every endomorphism of the term algebra. -/
def FullyInvariant (θ : Congruence (Term.algebra S X)) : Prop :=
  ∀ (f : Hom (Term.algebra S X) (Term.algebra S X)) ⦃p q⦄,
    θ p q → θ (f p) (f q)

/-- The intersection of all fully invariant congruences containing the given pairs. -/
def fullyInvariantGenerated (E : Set (Term S X × Term S X)) :
    Congruence (Term.algebra S X) :=
  intersection {θ | θ.FullyInvariant ∧ ∀ ⦃p q⦄, (p, q) ∈ E → θ p q}

theorem fullyInvariantGenerated_fullyInvariant (E : Set (Term S X × Term S X)) :
    (fullyInvariantGenerated E).FullyInvariant := by
  intro f p q hpq θ hθ
  exact hθ.1 f (hpq θ hθ)

theorem fullyInvariantGenerated_of_mem (E : Set (Term S X × Term S X))
    ⦃p q : Term S X⦄ (hpq : (p, q) ∈ E) : fullyInvariantGenerated E p q := by
  intro θ hθ
  exact hθ.2 hpq

theorem fullyInvariantGenerated_le (E : Set (Term S X × Term S X))
    (θ : Congruence (Term.algebra S X)) (hθ : θ.FullyInvariant)
    (hE : ∀ ⦃p q⦄, (p, q) ∈ E → θ p q) : fullyInvariantGenerated E ≤ θ := by
  intro p q hpq
  exact hpq θ ⟨hθ, hE⟩

end Congruence

/-- Precomposing an evaluation with an endomorphism gives evaluation at the
images of the variables, so validity in the class is preserved. -/
theorem relativeIdentityCongruence_fullyInvariant {S : Signature.{u}}
    (K : NonemptyAlg.{u, u} S → Prop) (X : Type u) :
    (relativeIdentityCongruence K X).FullyInvariant := by
  intro f p q hpq
  have hagree := (relativeIdentityCongruence_rel K p q).1 hpq
  apply (relativeIdentityCongruence_rel K (f p) (f q)).2
  intro A hA v
  rw [Term.endomorphism_eq_substHom f]
  simpa only [Term.substHom_apply, Term.eval_subst] using
    hagree A hA (Term.eval A.val.algebra v ∘ fun a => f (Term.var a))

/-- The identity congruence of a class of set algebras is preserved by every
endomorphism of the original term algebra. -/
theorem setRelativeIdentityCongruence_fullyInvariant (K : SetAlgClass.{s, w} S)
    (X : Type x) : (setRelativeIdentityCongruence K X).FullyInvariant := by
  intro f p q hpq
  have hagree := (setRelativeIdentityCongruence_rel K p q).1 hpq
  apply (setRelativeIdentityCongruence_rel K (f p) (f q)).2
  intro A hA v
  rw [Term.endomorphism_eq_substHom f]
  simpa only [Term.substHom_apply, Term.eval_subst] using
    hagree A hA (Term.eval A.algebra v ∘ fun a => f (Term.var a))

end UniversalAlgebra
