import Mathlib.Data.Fintype.EquivFin
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.Renaming
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Semantics
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Substitution
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.TermEvaluation

universe s x y u

namespace UniversalAlgebra

variable {S : Signature.{s}} {X : Type x} {Y : Type y} {A : Type u}

/-- Extend a valuation along an injection using a default value outside its image. -/
theorem exists_assignment_extension [Nonempty A] (f : X → Y) (hf : Function.Injective f)
    (v : X → A) : ∃ w : Y → A, w ∘ f = v := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨Function.extend f v (fun _ => a), funext (hf.extend_apply v (fun _ => a))⟩

namespace Term

/-- The variable context of an equation, consisting of the supports of both terms. -/
def identitySupport (p q : Term S X) : Set X :=
  p.support ∪ q.support

theorem identitySupport_finite (p q : Term S X) : (p.identitySupport q).Finite :=
  p.support_finite.union q.support_finite

/-- Rename a term using a map defined on a context containing its support. -/
def renameOn (t : Term S X) (C : Set X) (h : t.support ⊆ C) (f : C → Y) : Term S Y :=
  (t.restrictVariables C h).rename f

/-- Evaluating a renamed term pulls the assignment back along the renaming map. -/
theorem eval_rename (M : Algebra S A) (f : X → Y) (w : Y → A) (t : Term S X) :
    (t.rename f).eval M w = t.eval M (w ∘ f) :=
  eval_subst M w (Term.variable ∘ f) t

/-- Agreement on the renamed occurrences suffices to recover the original value. -/
theorem eval_renameOn_of_agree (M : Algebra S A) (t : Term S X) (C : Set X)
    (h : t.support ⊆ C) (f : C → Y) (v : X → A) (w : Y → A)
    (hagree : ∀ a (ha : a ∈ t.support), w (f ⟨a, h ha⟩) = v a) :
    (t.renameOn C h f).eval M w = t.eval M v := by
  rw [renameOn, eval_rename]
  exact t.eval_restrictVariables_of_agree M C h v (w ∘ f) hagree

end Term

namespace Algebra

/-- Restricting the two terms to a context containing their variables preserves satisfaction. -/
theorem satisfiesIdentity_restrictVariables_iff [Nonempty A] (M : Algebra S A)
    (p q : Term S X) (C : Set X) (hp : p.support ⊆ C) (hq : q.support ⊆ C) :
    M.SatisfiesIdentity (p.restrictVariables C hp) (q.restrictVariables C hq) ↔
      M.SatisfiesIdentity p q := by
  constructor
  · intro h v
    simpa only [Term.eval_restrictVariables] using h (fun a : C => v a)
  · intro h w
    obtain ⟨v, hv⟩ := exists_assignment_extension (fun a : C => a.val) Subtype.val_injective w
    have hpEval := p.eval_restrictVariables_of_agree M C hp v w
      (fun a ha => (congrFun hv ⟨a, hp ha⟩).symm)
    have hqEval := q.eval_restrictVariables_of_agree M C hq v w
      (fun a ha => (congrFun hv ⟨a, hq ha⟩).symm)
    exact hpEval.trans ((h v).trans hqEval.symm)

/-- An injective variable map preserves and reflects satisfaction, even with unused variables. -/
theorem satisfiesIdentity_rename_iff [Nonempty A] (M : Algebra S A) (p q : Term S X)
    (f : X → Y) (hf : Function.Injective f) :
    M.SatisfiesIdentity (p.rename f) (q.rename f) ↔ M.SatisfiesIdentity p q := by
  constructor
  · intro h v
    obtain ⟨w, hw⟩ := exists_assignment_extension f hf v
    simpa only [Term.eval_rename, hw] using h w
  · intro h w
    simpa only [Term.eval_rename] using h (w ∘ f)

/-- An injection defined just on a common context of the terms also preserves satisfaction. -/
theorem satisfiesIdentity_renameOn_iff [Nonempty A] (M : Algebra S A) (p q : Term S X)
    (C : Set X) (hp : p.support ⊆ C) (hq : q.support ⊆ C)
    (f : C → Y) (hf : Function.Injective f) :
    M.SatisfiesIdentity (p.renameOn C hp f) (q.renameOn C hq f) ↔
      M.SatisfiesIdentity p q :=
  (M.satisfiesIdentity_rename_iff (p.restrictVariables C hp) (q.restrictVariables C hq) f hf).trans
    (M.satisfiesIdentity_restrictVariables_iff p q C hp hq)

/-- A model of an identity also models each simultaneous substitution instance. -/
theorem satisfiesIdentity_subst (M : Algebra S A) (p q : Term S X) (f : X → Term S Y)
    (h : M.SatisfiesIdentity p q) : M.SatisfiesIdentity (p.subst f) (q.subst f) := by
  intro w
  simpa only [Term.eval_subst] using h (Term.eval M w ∘ f)

end Algebra

/-- The actual support can be enumerated as a finite context, with the same models. -/
theorem exists_contextualIdentity_iff (p q : Term S X) :
    ∃ (n : Nat) (e : p.identitySupport q ≃ Fin n),
      ∀ {A : Type u} [Nonempty A] (M : Algebra S A),
        M.SatisfiesContextualIdentity
          ⟨n, (p.renameOn (p.identitySupport q) Set.subset_union_left e,
               q.renameOn (p.identitySupport q) Set.subset_union_right e)⟩ ↔
          M.SatisfiesIdentity p q := by
  let _ : Finite (p.identitySupport q) := p.identitySupport_finite q
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (p.identitySupport q)
  refine ⟨n, e, ?_⟩
  intro A _ M
  exact M.satisfiesIdentity_renameOn_iff p q (p.identitySupport q)
    Set.subset_union_left Set.subset_union_right e e.injective

/-- All actual variables of an identity can be registered in any infinite variable type. -/
theorem exists_infinite_renaming_iff [Infinite Y] (p q : Term S X) :
    ∃ (f : p.identitySupport q → Y), Function.Injective f ∧
      ∀ {A : Type u} [Nonempty A] (M : Algebra S A),
        M.SatisfiesIdentity
          (p.renameOn (p.identitySupport q) Set.subset_union_left f)
          (q.renameOn (p.identitySupport q) Set.subset_union_right f) ↔
            M.SatisfiesIdentity p q := by
  let _ : Finite (p.identitySupport q) := p.identitySupport_finite q
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (p.identitySupport q)
  let j := Infinite.natEmbedding Y
  let f : p.identitySupport q → Y := j ∘ Fin.val ∘ e
  have hf : Function.Injective f := j.injective.comp (Fin.val_injective.comp e.injective)
  refine ⟨f, hf, ?_⟩
  intro A _ M
  exact M.satisfiesIdentity_renameOn_iff p q (p.identitySupport q)
    Set.subset_union_left Set.subset_union_right f hf

/-- In particular, natural numbers form a fixed variable set for all identities. -/
theorem exists_nat_renaming_iff (p q : Term S X) :
    ∃ (f : p.identitySupport q → Nat), Function.Injective f ∧
      ∀ {A : Type u} [Nonempty A] (M : Algebra S A),
        M.SatisfiesIdentity
          (p.renameOn (p.identitySupport q) Set.subset_union_left f)
          (q.renameOn (p.identitySupport q) Set.subset_union_right f) ↔
            M.SatisfiesIdentity p q :=
  exists_infinite_renaming_iff p q

end UniversalAlgebra
