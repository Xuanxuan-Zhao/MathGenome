import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.ContextualTermQuotient
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.LawvereTheory
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.PresentedLawvereTheory
import Mathlib.Data.Quot

universe s

namespace UniversalAlgebra

namespace PresentedLawvereTheory

/-- An arrow is a tuple of term classes in the source context. -/
abbrev Hom (S : Signature.{s}) (E : Set (ContextualIdentity S)) (n m : Nat) : Type s :=
  Fin m → ContextualTerms S E (Fin n)

variable {S : Signature.{s}} {E : Set (ContextualIdentity S)} {n m k l : Nat}

/-- Take the class of each entry in a tuple of terms. -/
def ofTerms (p : Fin m → Term S (Fin n)) : Hom S E n m :=
  fun i => Quotient.mk (contextualCongruence S E (Fin n)).toSetoid (p i)

private theorem ofTerms_surjective :
    Function.Surjective (ofTerms : (Fin m → Term S (Fin n)) → Hom S E n m) :=
  fun p => ⟨fun i => Quotient.out (p i), funext fun i => Quotient.out_eq (p i)⟩

/-- The arrow induced by a map of variable sets in the reverse direction. -/
def pure (f : Fin m → Fin n) : Hom S E n m :=
  ofTerms (Term.var ∘ f)

/-- Substitute the input tuple into each term of the output tuple. -/
noncomputable def comp (p : Hom S E n m) (q : Hom S E m k) : Hom S E n k :=
  ofTerms (fun j => Term.subst (fun i => Quotient.out (p i)) (Quotient.out (q j)))

/-- Substitution in the quotient can be computed with any representatives. -/
@[simp] theorem comp_ofTerms (p : Fin m → Term S (Fin n)) (q : Fin k → Term S (Fin m)) :
    comp (ofTerms (E := E) p) (ofTerms q) = ofTerms (fun j => Term.subst p (q j)) := by
  funext j
  have hp : ∀ i, contextualCongruence S E (Fin n) (Quotient.out (ofTerms p i)) (p i) :=
    fun i => Quotient.exact (Quotient.out_eq (ofTerms p i : ContextualTerms S E (Fin n)))
  have hq : contextualCongruence S E (Fin m) (Quotient.out (ofTerms q j)) (q j) :=
    Quotient.exact (Quotient.out_eq (ofTerms q j : ContextualTerms S E (Fin m)))
  apply Quotient.sound
  exact (contextualCongruence S E (Fin n)).toSetoid.iseqv.trans
    (contextualCongruence_subst _ hq) (contextualCongruence_subst_pointwise (q j) hp)

@[simp] theorem comp_pure (p : Hom S E n m) (f : Fin k → Fin m) :
    comp p (pure f) = p ∘ f := by
  obtain ⟨p, rfl⟩ := ofTerms_surjective p
  rw [pure, comp_ofTerms]
  rfl

@[simp] theorem comp_projection (p : Hom S E n m) (i : Fin m) :
    comp p (pure (fun _ : Fin 1 => i)) = fun _ => p i :=
  comp_pure p _

private theorem pure_id_comp (q : Hom S E n m) : comp (pure id) q = q := by
  obtain ⟨q, rfl⟩ := ofTerms_surjective q
  change comp (ofTerms Term.variable) (ofTerms q) = ofTerms q
  simp only [comp_ofTerms, Term.subst_variable]

private theorem comp_assoc (p : Hom S E n m) (q : Hom S E m k)
    (r : Hom S E k l) : comp (comp p q) r = comp p (comp q r) := by
  obtain ⟨p, rfl⟩ := ofTerms_surjective p
  obtain ⟨q, rfl⟩ := ofTerms_surjective q
  obtain ⟨r, rfl⟩ := ofTerms_surjective r
  simp only [comp_ofTerms, Term.subst_subst]
  rfl

/-- The arrow representing a basic symbol on its own variables. -/
def basicOperation (S : Signature.{s}) (E : Set (ContextualIdentity S)) (σ : S.Symbol) :
    Hom S E (S.arity σ) 1 :=
  ofTerms (fun _ => Term.app σ Term.var)

theorem zeroToOne_nonempty_iff (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    Nonempty (Hom S E 0 1) ↔ ∃ σ : S.Symbol, S.arity σ = 0 := by
  constructor
  · rintro ⟨p⟩
    rcases (contextualTerms_nonempty_iff S E (Fin 0)).mp ⟨p 0⟩ with ⟨⟨i⟩⟩ | h
    · exact i.elim0
    · exact h
  · intro h
    obtain ⟨q⟩ := (contextualTerms_nonempty_iff S E (Fin 0)).mpr (Or.inr h)
    exact ⟨fun _ => q⟩

theorem zeroToOne_isEmpty (S : Signature.{s}) (E : Set (ContextualIdentity S))
    (h : ∀ σ : S.Symbol, S.arity σ ≠ 0) : IsEmpty (Hom S E 0 1) :=
  ⟨fun p => let ⟨σ, hσ⟩ := (zeroToOne_nonempty_iff S E).mp ⟨p⟩; h σ hσ⟩

theorem toZero_unique (S : Signature.{s}) (E : Set (ContextualIdentity S)) (n : Nat) :
    ∃! _ : Hom S E n 0, True :=
  ⟨Fin.elim0, trivial, fun _ _ => funext fun i => i.elim0⟩

end PresentedLawvereTheory

/-- The Lawvere theory presented by a finitary signature and a set of contextual equations. -/
noncomputable def presentedTheory (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    LawvereTheory.{s} where
  Hom := PresentedLawvereTheory.Hom S E
  id _ := PresentedLawvereTheory.pure id
  comp := PresentedLawvereTheory.comp
  id_comp := PresentedLawvereTheory.pure_id_comp
  comp_id p := PresentedLawvereTheory.comp_pure p id
  assoc := PresentedLawvereTheory.comp_assoc
  pure := PresentedLawvereTheory.pure
  pure_id _ := rfl
  pure_comp f g := (PresentedLawvereTheory.comp_pure (PresentedLawvereTheory.pure f) g).symm
  power_bijective n m := by
    change Function.Bijective
      (fun (p : PresentedLawvereTheory.Hom S E n m) (i : Fin m) =>
        PresentedLawvereTheory.comp p (PresentedLawvereTheory.pure (fun _ : Fin 1 => i)))
    simp only [PresentedLawvereTheory.comp_projection]
    constructor
    · intro p q h
      exact funext fun i => congrFun (congrFun h i) 0
    · intro q
      refine ⟨fun i => q i 0, ?_⟩
      exact funext fun i => funext fun j => congrArg (q i) (Subsingleton.elim 0 j)

theorem presentedTheory_exists (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    ∃ L : LawvereTheory.{s}, PresentedLawvereTheorySpec.IsPresentation S E L :=
  ⟨presentedTheory S E, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end UniversalAlgebra
