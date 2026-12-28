import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C06_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.Transport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.TreeEvaluation

open UniversalAlgebra
universe s r x u v

namespace JointFoundations.FND01.Transport

theorem evalTransport {S : Signature.{s}} {V : Type x} {X : Type u} {Y : Type v}
    (e : X ≃ Y) (A : UniversalAlgebra.Algebra S X) (a : V → X) (t : Term S V) :
    e (Term.eval A a t) = Term.eval (operations e A) (e ∘ a) t := by
  induction t with
  | var => rfl
  | app f c ih =>
    rw [Term.eval_app, Term.eval_app, (operationsIff e A _).mp rfl]
    exact congrArg _ (funext ih)

private theorem allAssignments {V : Type x} {X : Type u} {Y : Type v}
    (e : X ≃ Y) {P : (V → X) → Prop} {Q : (V → Y) → Prop}
    (h : ∀ a, P a ↔ Q (e ∘ a)) : (∀ a, P a) ↔ ∀ b, Q b := by
  constructor
  · intro hp b
    have hb : e ∘ (e.symm ∘ b) = b := funext fun i => e.apply_symm_apply (b i)
    exact hb ▸ (h _).mp (hp (e.symm ∘ b))
  · exact fun hq a => (h a).mpr (hq _)

theorem equationTerms {S : Signature.{s}} {V : Type x} {X : Type u} {Y : Type v}
    (e : X ≃ Y) (A : UniversalAlgebra.Algebra S X) (t z : Term S V) (a : V → X) :
    Term.eval A a t = Term.eval A a z ↔
      Term.eval (operations e A) (e ∘ a) t = Term.eval (operations e A) (e ∘ a) z := by
  rw [← evalTransport, ← evalTransport, e.injective.eq_iff]

theorem equationTermsAll {S : Signature.{s}} {V : Type x} {X : Type u} {Y : Type v}
    (e : X ≃ Y) (A : UniversalAlgebra.Algebra S X) (t z : Term S V) :
    (∀ a : V → X, Term.eval A a t = Term.eval A a z) ↔
      ∀ b : V → Y, Term.eval (operations e A) b t = Term.eval (operations e A) b z := by
  exact allAssignments e (equationTerms e A t z)

theorem relationTerms {S : Signature.{s}} {V : Type x} {X : Type u} {Y : Type v}
    (e : X ≃ Y) (A : UniversalAlgebra.Algebra S X) {R : Signature.{r}}
    (P : Relations R X) (f : R.Symbol) (t : Fin (R.arity f) → Term S V) (a : V → X) :
    P f (fun i => Term.eval A a (t i)) ↔
      relations (R := R) e P f (fun i => Term.eval (operations e A) (e ∘ a) (t i)) := by
  simp only [← evalTransport]
  exact (relationsIff (R := R) e P _).mp rfl f (fun i => Term.eval A a (t i))

theorem relationTermsAll {S : Signature.{s}} {V : Type x} {X : Type u} {Y : Type v}
    (e : X ≃ Y) (A : UniversalAlgebra.Algebra S X) {R : Signature.{r}}
    (P : Relations R X) (f : R.Symbol) (t : Fin (R.arity f) → Term S V) :
    (∀ a : V → X, P f (fun i => Term.eval A a (t i))) ↔
      ∀ b : V → Y, relations (R := R) e P f (fun i => Term.eval (operations e A) b (t i)) := by
  exact allAssignments e (relationTerms e A (R := R) P f t)

theorem groupTransport {X : Type u} {Y : Type v} [Group X] (e : X ≃ Y) :
    letI : Group Y := e.symm.group
    groupOps Y = operations e (groupOps X) ∧
      ∃ i : X ≃* Y, ∀ a, i a = e a := by
  let : Group Y := e.symm.group
  refine ⟨?_, (e.symm.mulEquiv).symm, fun _ => rfl⟩
  apply congrArg (UniversalAlgebra.Algebra.mk (S := groupSig) (A := Y))
  funext f a
  cases f <;> rfl

theorem ringTransport {X : Type u} {Y : Type v} [Ring X] (e : X ≃ Y) :
    letI : Ring Y := e.symm.ring
    ringOps Y = operations e (ringOps X) ∧
      ∃ i : X ≃+* Y, ∀ a, i a = e a := by
  let : Ring Y := e.symm.ring
  refine ⟨?_, (e.symm.ringEquiv).symm, fun _ => rfl⟩
  apply congrArg (UniversalAlgebra.Algebra.mk (S := ringSig) (A := Y))
  funext f a
  cases f <;> rfl

theorem moduleTransport {X : Type u} {Y : Type v} (K : Type r) [Ring K] [AddCommGroup X] [Module K X] (e : X ≃ Y) :
    letI : AddCommGroup Y := e.symm.addCommGroup
    letI : Module K Y := (e.symm.addEquiv).module K
    moduleOps K Y = operations e (moduleOps K X) ∧
      ∃ i : X ≃ₗ[K] Y, ∀ a, i a = e a := by
  let : AddCommGroup Y := e.symm.addCommGroup
  let : Module K Y := (e.symm.addEquiv).module K
  refine ⟨?_, ((e.symm.addEquiv).linearEquiv K).symm, fun _ => rfl⟩
  apply congrArg (UniversalAlgebra.Algebra.mk (S := moduleSig K) (A := Y))
  funext f a
  cases f <;> rfl

end JointFoundations.FND01.Transport
