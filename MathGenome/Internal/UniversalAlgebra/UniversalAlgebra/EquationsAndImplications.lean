import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.EquationsAndImplications
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Preservation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.PresentedTheoryModels
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.QuasiIdentityCounterexample
import Mathlib.Algebra.Group.ULift

universe s u

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u}

namespace Algebra

/-- A contextual equation holds exactly when its two evaluation functions agree. -/
theorem satisfiesContextualIdentity_iff_eval_eq (M : Algebra S A) (e : ContextualIdentity S) :
    M.SatisfiesContextualIdentity e ↔
      (fun a : Fin e.1 → A => e.2.1.eval M a) = fun a => e.2.2.eval M a :=
  ⟨funext, fun h a => congrFun h a⟩

/-- Equality of evaluation functions in context zero is tested on the empty tuple. -/
theorem contextualIdentity_eval_eq_zero_iff (M : Algebra S A) (p q : Term S (Fin 0)) :
    ((fun a : Fin 0 → A => p.eval M a) = fun a => q.eval M a) ↔
      p.eval M Fin.elim0 = q.eval M Fin.elim0 :=
  (M.satisfiesContextualIdentity_iff_eval_eq ⟨0, (p, q)⟩).symm.trans
    (M.satisfiesContextualIdentity_zero_iff p q)

end Algebra

namespace PresentedTheoryModels

/-- Use the evaluation model of the background presentation to test a contextual equation. -/
theorem satisfiesContextualIdentity_iff_interpret_eq {E : Set (ContextualIdentity S)}
    (B : EquationalSetAlgebra.{s, u} S E) (e : ContextualIdentity S) :
    B.algebra.SatisfiesContextualIdentity e ↔
      (evalModel B).interpret (PresentedLawvereTheory.ofTerms (fun _ => e.2.1)) =
        (evalModel B).interpret (PresentedLawvereTheory.ofTerms (fun _ => e.2.2)) := by
  have termMap (t : Term S (Fin e.1)) :
      (evalModel B).interpret (PresentedLawvereTheory.ofTerms (fun _ => t)) =
        fun a => t.eval B.algebra a :=
    funext fun a => interpret_evalModel B (PresentedLawvereTheory.ofTerms (fun _ => t)) a
  rw [termMap, termMap]
  exact B.algebra.satisfiesContextualIdentity_iff_eval_eq e

/-- The term maps in finite-power coordinates come from the product-preserving evaluation model.
Every algebra admits this interpretation by taking the background equations to be empty. -/
theorem contextualIdentity_powerSemantics (M : Algebra S A) (E : Set (ContextualIdentity S))
    (hM : M.SatisfiesIdentities E) :
    ∃ interpret : ∀ n, PresentedLawvereTheory.Hom S E n 1 → (Fin n → A) → A,
      (∀ n (t : Term S (Fin n)) (a : Fin n → A),
        interpret n (PresentedLawvereTheory.ofTerms (fun _ => t)) a = t.eval M a) ∧
      ∀ e : ContextualIdentity S, M.SatisfiesContextualIdentity e ↔
        interpret e.1 (PresentedLawvereTheory.ofTerms (fun _ => e.2.1)) =
          interpret e.1 (PresentedLawvereTheory.ofTerms (fun _ => e.2.2)) := by
  let B := EquationalSetAlgebra.ofAlgebra M hM
  exact ⟨fun _ => (evalModel B).interpret,
    fun _ t a => interpret_evalModel B (PresentedLawvereTheory.ofTerms (fun _ => t)) a,
    satisfiesContextualIdentity_iff_interpret_eq B⟩

end PresentedTheoryModels

namespace PresentedLawvereTheory

/-- Adding an equation identifies its two term arrows and every simultaneous substitution. -/
theorem addingEquation_identifies (E : Set (ContextualIdentity S)) (e : ContextualIdentity S) :
    ofTerms (E := insert e E) (fun _ : Fin 1 => e.2.1) = ofTerms (fun _ => e.2.2) ∧
    ∀ n (v : Fin e.1 → Term S (Fin n)),
      ofTerms (E := insert e E) (fun _ : Fin 1 => e.2.1.subst v) =
        ofTerms (fun _ => e.2.2.subst v) := by
  have he : e ∈ insert e E := Set.mem_insert e E
  exact ⟨funext fun _ => Quotient.sound (contextualCongruence_of_mem S _ e he),
    fun n v => funext fun _ => Quotient.sound (contextualCongruence_of_instance S _ (Fin n) e he v)⟩

end PresentedLawvereTheory

/-- The common equalizer of all the premise maps on the declared finite power. -/
def QuasiIdentity.premiseEqualizer (q : QuasiIdentity S) (M : Algebra S A) :
    Set (Fin q.contextSize → A) :=
  {a | ∀ i : Fin q.premiseCount, (q.premises i).1.eval M a = (q.premises i).2.eval M a}

/-- A quasi-identity holds exactly when the conclusion maps agree on the common equalizer. -/
theorem Algebra.satisfiesQuasiIdentity_iff_eqOn (M : Algebra S A) (q : QuasiIdentity S) :
    M.SatisfiesQuasiIdentity q ↔
      Set.EqOn (fun a => q.conclusion.1.eval M a) (fun a => q.conclusion.2.eval M a)
        (q.premiseEqualizer M) :=
  Iff.rfl

/-- With no premise maps the common equalizer is the whole power. -/
theorem QuasiIdentity.premiseEqualizer_noPremises (q : QuasiIdentity S) (M : Algebra S A)
    (h : q.premiseCount = 0) : q.premiseEqualizer M = Set.univ := by
  apply Set.eq_univ_of_forall
  intro a i
  exact Fin.elim0 (Fin.cast h i)

private def groupAlgebraULiftIso (G : Type) [Group G] :
    AlgIso (groupAlgebra.{s, u} (ULift.{u} G)) (groupAlgebra.{s, 0} G) where
  toEquiv := Equiv.ulift
  map_op' := by
    rintro ⟨op⟩ a
    cases op <;> rfl

/-- Reduction modulo two separates the group quasi-identity from any set of group equations. -/
theorem groupSquareQuasiIdentity_not_equational :
    ¬ ∃ E : Set (ContextualIdentity groupSignature.{s}),
      ∀ (G : Type u) [Group G],
        (groupAlgebra G).SatisfiesIdentities E ↔
          (groupAlgebra G).SatisfiesQuasiIdentity groupSquareQuasiIdentity := by
  rintro ⟨E, hE⟩
  let intIso := groupAlgebraULiftIso.{s, u} (Multiplicative ℤ)
  let modIso := groupAlgebraULiftIso.{s, u} (Multiplicative (ZMod 2))
  have hInt : (groupAlgebra.{s, u} (ULift.{u} (Multiplicative ℤ))).SatisfiesQuasiIdentity
      groupSquareQuasiIdentity := by
    intro a ha
    apply ULift.down_injective
    exact int_satisfies_groupSquareQuasiIdentity (fun i => (a i).down)
      (fun i => congrArg ULift.down (ha i))
  have hMod : ¬ (groupAlgebra.{s, u} (ULift.{u} (Multiplicative (ZMod 2)))).SatisfiesQuasiIdentity
      groupSquareQuasiIdentity := by
    intro h
    apply zmodTwo_not_satisfies_groupSquareQuasiIdentity.{s}
    intro a ha
    exact congrArg ULift.down (h (fun i => ULift.up (a i)) (fun i => congrArg ULift.up (ha i)))
  obtain ⟨q, hq, _⟩ := int_to_zmodTwo_surjective_hom.{s}
  let liftedQuotient := modIso.symm.toHom.comp (q.comp intIso.toHom)
  have hsurj : Function.Surjective liftedQuotient :=
    modIso.toEquiv.symm.surjective.comp (hq.comp intIso.toEquiv.surjective)
  have hIntE := (hE (ULift.{u} (Multiplicative ℤ))).mpr hInt
  apply hMod ((hE (ULift.{u} (Multiplicative (ZMod 2)))).mp ?_)
  intro e he
  exact Algebra.satisfiesIdentity_of_surjective liftedQuotient hsurj (hIntE e he)

end UniversalAlgebra
