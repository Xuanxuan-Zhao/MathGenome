import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.QuasiIdentitySemantics
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Semantics

universe s u w

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u}

/-- Construct a quasi-identity from its equations in the context `Fin n`. -/
def QuasiIdentity.ofEquations (n m : Nat)
    (premises : Fin m → Term S (Fin n) × Term S (Fin n))
    (conclusion : Term S (Fin n) × Term S (Fin n)) : QuasiIdentity S :=
  ⟨n, m, premises, conclusion⟩

namespace Algebra

/-- At every valuation satisfying all premises, the conclusion must hold. -/
def SatisfiesQuasiIdentity (M : Algebra S A) (q : QuasiIdentity S) : Prop :=
  ∀ v : Fin q.contextSize → A,
    (∀ i : Fin q.premiseCount, (q.premises i).1.eval M v = (q.premises i).2.eval M v) →
      q.conclusion.1.eval M v = q.conclusion.2.eval M v

/-- An algebra satisfies a set of quasi-identities when it satisfies each member. -/
def SatisfiesQuasiIdentities (M : Algebra S A) (E : Set (QuasiIdentity S)) : Prop :=
  ∀ q ∈ E, M.SatisfiesQuasiIdentity q

/-- With no premises, the quasi-identity is the corresponding contextual identity. -/
theorem satisfiesQuasiIdentity_noPremises_iff (M : Algebra S A) {n : Nat}
    (p q : Term S (Fin n)) :
    M.SatisfiesQuasiIdentity ⟨n, 0, Fin.elim0, (p, q)⟩ ↔
      M.SatisfiesContextualIdentity ⟨n, (p, q)⟩ := by
  constructor
  · intro h v
    exact h v (fun i => Fin.elim0 i)
  · intro h v _
    exact h v

/-- In the empty context the only valuation is the empty tuple. -/
theorem satisfiesQuasiIdentity_zeroContext_iff (M : Algebra S A) {m : Nat}
    (premises : Fin m → Term S (Fin 0) × Term S (Fin 0)) (p q : Term S (Fin 0)) :
    M.SatisfiesQuasiIdentity ⟨0, m, premises, (p, q)⟩ ↔
      ((∀ i : Fin m, (premises i).1.eval M Fin.elim0 = (premises i).2.eval M Fin.elim0) →
        p.eval M Fin.elim0 = q.eval M Fin.elim0) := by
  constructor
  · exact fun h => h Fin.elim0
  · intro h v
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    subst v
    exact h

/-- There are no valuations of a positive context in an empty carrier. -/
theorem satisfiesQuasiIdentity_of_isEmpty [IsEmpty A] (M : Algebra S A)
    (q : QuasiIdentity S) (h : 0 < q.contextSize) : M.SatisfiesQuasiIdentity q := by
  intro v
  exact isEmptyElim (v ⟨0, h⟩)

end Algebra

/-- The class of all nonempty algebras satisfying the given quasi-identities. -/
def quasiIdentityModels (E : Set (QuasiIdentity S)) : Set (NonemptyAlg.{s, u} S) :=
  {M | M.val.algebra.SatisfiesQuasiIdentities E}

/-- A class of nonempty algebras is a quasivariety if some set of quasi-identities axiomatizes it. -/
def IsQuasivariety (K : Set (NonemptyAlg.{s, u} S)) : Prop :=
  ∃ E, K = quasiIdentityModels E

namespace SetAlgClass

/-- All nonempty set-algebras satisfying the given quasi-identities. -/
def quasiIdentityModels (E : Set (QuasiIdentity S)) : SetAlgClass.{s, w} S :=
  fun M => M.algebra.SatisfiesQuasiIdentities E

/-- A class of set-algebras is a quasivariety if some set of quasi-identities axiomatizes it. -/
def IsQuasivariety (K : SetAlgClass.{s, w} S) : Prop :=
  ∃ E, K = SetAlgClass.quasiIdentityModels E

end SetAlgClass

end UniversalAlgebra
