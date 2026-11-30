import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Semantics
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products

universe s x u v w

namespace UniversalAlgebra.Algebra

variable {S : Signature.{s}} {X : Type x} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B} {p q : Term S X}

/-- A surjective homomorphism preserves identities by lifting each assignment. -/
theorem satisfiesIdentity_of_surjective (h : Hom M N) (hh : Function.Surjective h)
    (hM : M.SatisfiesIdentity p q) : N.SatisfiesIdentity p q := by
  intro v
  obtain ⟨lift, hlift⟩ := hh.hasRightInverse
  have hv : (h : A → B) ∘ (lift ∘ v) = v := funext fun x => hlift (v x)
  simpa only [h.map_eval, hv] using congrArg (fun a => h a) (hM (lift ∘ v))

/-- Identities restrict along an embedding, including the inclusion of a subalgebra. -/
theorem satisfiesIdentity_of_embedding (e : Embedding M N) (hN : N.SatisfiesIdentity p q) :
    M.SatisfiesIdentity p q := by
  intro v
  apply e.property
  rw [e.val.map_eval, e.val.map_eval]
  exact hN (e.val ∘ v)

/-- Isomorphic interpretations satisfy the same identities. -/
theorem satisfiesIdentity_iff_of_iso (e : AlgIso M N) :
    M.SatisfiesIdentity p q ↔ N.SatisfiesIdentity p q :=
  ⟨satisfiesIdentity_of_surjective e.toHom e.toEquiv.surjective,
    satisfiesIdentity_of_surjective e.symm.toHom e.symm.toEquiv.surjective⟩

/-- The product satisfies an identity if every factor satisfies it. -/
theorem satisfiesIdentity_pi {I : Type w} {C : I → Type u} (K : ∀ i, Algebra S (C i))
    {p q : Term S X} (hK : ∀ i, (K i).SatisfiesIdentity p q) :
    (Algebra.pi K).SatisfiesIdentity p q := by
  intro v
  funext i
  change Hom.piProj K i (p.eval (Algebra.pi K) v) = Hom.piProj K i (q.eval (Algebra.pi K) v)
  rw [(Hom.piProj K i).map_eval, (Hom.piProj K i).map_eval]
  exact hK i (Hom.piProj K i ∘ v)

/-- The empty product has a singleton carrier and satisfies every identity. -/
theorem pi_of_isEmpty {I : Type w} [IsEmpty I] {C : I → Type u}
    (K : ∀ i, Algebra S (C i)) :
    Nonempty (∀ i, C i) ∧ Subsingleton (∀ i, C i) ∧
      ∀ {X : Type x} (p q : Term S X), (Algebra.pi K).SatisfiesIdentity p q := by
  obtain ⟨hne, hsub⟩ := Algebra.pi_empty_carrier C
  exact ⟨hne, hsub, fun _ _ _ => hsub.elim _ _⟩

end UniversalAlgebra.Algebra
