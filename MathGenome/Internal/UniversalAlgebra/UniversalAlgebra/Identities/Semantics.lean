import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.Semantics
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.TermSyntax

universe s x u

namespace UniversalAlgebra

/-- Two terms together with their declared finite context. -/
abbrev ContextualIdentity (S : Signature.{s}) := IdentitySemanticsSpec.contextualIdentityValue S

namespace Algebra

variable {S : Signature.{s}} {A : Type u} {X : Type x}

/-- An identity holds if its two terms agree under every assignment. -/
def SatisfiesIdentity (M : Algebra S A) (p q : Term S X) : Prop :=
  ∀ v : X → A, p.eval M v = q.eval M v

/-- Evaluate an equation under every assignment of its declared context. -/
def SatisfiesContextualIdentity (M : Algebra S A) (e : ContextualIdentity S) : Prop :=
  M.SatisfiesIdentity e.2.1 e.2.2

/-- A model of a set of equations satisfies every member of the set. -/
def SatisfiesIdentities (M : Algebra S A) (E : Set (ContextualIdentity S)) : Prop :=
  ∀ e ∈ E, M.SatisfiesContextualIdentity e

/-- In the zero context the only assignment is the empty tuple. -/
theorem satisfiesContextualIdentity_zero_iff (M : Algebra S A) (p q : Term S (Fin 0)) :
    M.SatisfiesContextualIdentity ⟨0, (p, q)⟩ ↔ p.eval M Fin.elim0 = q.eval M Fin.elim0 := by
  constructor
  · intro h
    exact h Fin.elim0
  · intro h v
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    change p.eval M v = q.eval M v
    simpa only [hv] using h

/-- A positive context admits no assignments into an empty carrier. -/
theorem satisfiesContextualIdentity_of_isEmpty [IsEmpty A] (M : Algebra S A)
    (e : ContextualIdentity S) (h : 0 < e.1) : M.SatisfiesContextualIdentity e := by
  intro v
  exact isEmptyElim (v ⟨0, h⟩)

end Algebra
end UniversalAlgebra
