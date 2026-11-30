import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.PresentedLawvereTheory
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.PresentationOfLawvereTheory
import Batteries.Tactic.OpenPrivate

universe u

namespace UniversalAlgebra.PresentationOfLawvereTheory

open CategoryTheory
open PresentedLawvereTheory (ofTerms comp_ofTerms)

variable (L : LawvereTheory.{u})

/-- Name each arrow into arity one as a basic operation of its domain arity. -/
abbrev signature : Signature.{u} where
  Symbol := Σ n : Nat, L.Operation n
  arity := Sigma.fst

/-- Apply the symbol for an operation to the variables of its own context. -/
def namedTerm {n : Nat} (s : L.Operation n) : Term (signature L) (Fin n) :=
  Term.app ⟨n, s⟩ Term.var

def projectionEquation {n : Nat} (i : Fin n) : ContextualIdentity (signature L) :=
  ⟨n, namedTerm L (L.π i), Term.var i⟩

noncomputable def compositionEquation {n m : Nat}
    (s : L.Operation m) (r : Fin m → L.Operation n) : ContextualIdentity (signature L) :=
  ⟨n, Term.app ⟨m, s⟩ (fun i => namedTerm L (r i)), namedTerm L (L.comp (L.tuple r) s)⟩

noncomputable def equations : Set (ContextualIdentity (signature L)) :=
  {e | (∃ (n : Nat) (i : Fin n), e = projectionEquation L i) ∨
    (∃ (n m : Nat) (s : L.Operation m) (r : Fin m → L.Operation n),
      e = compositionEquation L s r)}

/-- Evaluate in the theory, interpreting variables as projections and applications as composition. -/
noncomputable def eval {n : Nat} (t : Term (signature L) (Fin n)) : L.Operation n :=
  let M : Algebra (signature L) (L.Operation n) :=
    ⟨fun ⟨_, s⟩ r => L.comp (L.tuple r) s⟩
  Term.eval M L.π t

@[simp] theorem eval_var {n : Nat} (i : Fin n) :
    eval L (.var i) = L.π i := rfl

@[simp] theorem eval_app {n m : Nat} (s : L.Operation m)
    (t : Fin m → Term (signature L) (Fin n)) :
    eval L (.app ⟨m, s⟩ t) = L.comp (L.tuple (fun i => eval L (t i))) s := rfl

private theorem comp_tuple {n m k : Nat} (f : L.Hom n m) (r : Fin k → L.Operation m) :
    L.comp f (L.tuple r) = L.tuple (fun i => L.comp f (r i)) := by
  apply L.hom_ext
  intro i
  rw [L.assoc, L.tuple_π, L.tuple_π]

@[simp] theorem eval_namedTerm {n : Nat} (s : L.Operation n) :
    eval L (namedTerm L s) = s := by
  have hid : L.tuple (fun i : Fin n => L.π i) = L.id n := by
    apply L.hom_ext
    intro i
    rw [L.tuple_π, L.id_comp]
  rw [namedTerm, eval_app]
  simp only [eval_var, hid, L.id_comp]

theorem eval_subst {n m : Nat} (v : Fin m → Term (signature L) (Fin n))
    (t : Term (signature L) (Fin m)) :
    eval L (t.subst v) = L.comp (L.tuple (fun i => eval L (v i))) (eval L t) := by
  induction t with
  | var i => simp
  | app σ children ih =>
    rcases σ with ⟨k, s⟩
    simp only [Term.subst_app, eval_app, ih]
    rw [← L.assoc, comp_tuple]

private noncomputable def evaluationKernel (n : Nat) :
    Congruence (Term.algebra (signature L) (Fin n)) :=
  Congruence.ofSetoid (Setoid.ker (eval L)) (by
    rintro ⟨m, s⟩ a b hab
    change eval L (.app ⟨m, s⟩ a) = eval L (.app ⟨m, s⟩ b)
    simp only [eval_app]
    exact congrArg (fun r => L.comp (L.tuple r) s) (funext hab))

private theorem eval_congr (n : Nat) {p q : Term (signature L) (Fin n)}
    (h : contextualCongruence (signature L) (equations L) (Fin n) p q) :
    eval L p = eval L q := by
  apply contextualCongruence_fin_least (signature L) (equations L) (evaluationKernel L) _ _ n h
  · rintro e (⟨n, i, rfl⟩ | ⟨n, m, s, r, rfl⟩)
    · change eval L (namedTerm L (L.π i)) = eval L (.var i)
      simp
    · change eval L (.app ⟨m, s⟩ (fun i => namedTerm L (r i))) =
        eval L (namedTerm L (L.comp (L.tuple r) s))
      simp
  · intro k n v p q h
    change eval L p = eval L q at h
    change eval L (p.subst v) = eval L (q.subst v)
    rw [eval_subst, eval_subst, h]

/-- Each term is equivalent to the named symbol for its value, on its context variables. -/
theorem normalForm (n : Nat) (t : Term (signature L) (Fin n)) :
    contextualCongruence (signature L) (equations L) (Fin n)
      t (namedTerm L (eval L t)) := by
  let θ := contextualCongruence (signature L) (equations L) (Fin n)
  induction t with
  | var i =>
    exact θ.toSetoid.symm
      (contextualCongruence_of_mem _ _ (projectionEquation L i) (Or.inl ⟨n, i, rfl⟩))
  | app σ children ih =>
    rcases σ with ⟨m, s⟩
    let r : Fin m → L.Operation n := fun i => eval L (children i)
    exact θ.toSetoid.trans (θ.compatible ⟨m, s⟩ children (fun i => namedTerm L (r i)) ih)
      (contextualCongruence_of_mem _ _ (compositionEquation L s r)
        (Or.inr ⟨n, m, s, r, rfl⟩))

/-- The contextual congruence identifies exactly the terms with equal evaluations. -/
theorem eval_eq_iff (n : Nat) (p q : Term (signature L) (Fin n)) :
    eval L p = eval L q ↔ contextualCongruence (signature L) (equations L) (Fin n) p q := by
  refine ⟨fun h => ?_, eval_congr L n⟩
  let θ := contextualCongruence (signature L) (equations L) (Fin n)
  have hp := normalForm L n p
  rw [h] at hp
  exact θ.toSetoid.trans hp (θ.toSetoid.symm (normalForm L n q))

/-- Evaluation on term classes has inverse given by naming an operation. -/
noncomputable def operationEquiv (n : Nat) :
    ContextualTerms (signature L) (equations L) (Fin n) ≃ L.Operation n where
  toFun := Quotient.lift (eval L) (fun _ _ => eval_congr L n)
  invFun s := Quotient.mk _ (namedTerm L s)
  left_inv q := Quotient.inductionOn q fun t => (Quotient.sound (normalForm L n t)).symm
  right_inv := eval_namedTerm L

/-- The presentation of this theory by its operations, projection equations and composition equations. -/
noncomputable def presentation : LawvereTheory.{u} :=
  presentedTheory (signature L) (equations L)

/-- Evaluate each component and assemble the resulting tuple in the original theory. -/
noncomputable def arrowEquiv (n m : Nat) : (presentation L).Hom n m ≃ L.Hom n m :=
  (Equiv.piCongrRight fun _ : Fin m => operationEquiv L n).trans (L.tupleEquiv n m).symm

@[simp] theorem arrowEquiv_ofTerms {n m : Nat} (p : Fin m → Term (signature L) (Fin n)) :
    arrowEquiv L n m (ofTerms p) = L.tuple (fun i => eval L (p i)) := rfl

private theorem arrowEquiv_pure {n m : Nat} (f : Fin m → Fin n) :
    arrowEquiv L n m ((presentation L).pure f) = L.pure f := by
  change arrowEquiv L n m (ofTerms (Term.var ∘ f)) = L.pure f
  rw [arrowEquiv_ofTerms]
  apply L.hom_ext
  intro i
  rw [L.tuple_π]
  exact L.pure_comp f (fun _ : Fin 1 => i)

open private PresentedLawvereTheory.ofTerms_surjective from MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.PresentedLawvereTheory in
private theorem arrowEquiv_comp {n m k : Nat}
    (f : (presentation L).Hom n m) (g : (presentation L).Hom m k) :
    arrowEquiv L n k ((presentation L).comp f g) =
      L.comp (arrowEquiv L n m f) (arrowEquiv L m k g) := by
  obtain ⟨p, rfl⟩ := PresentedLawvereTheory.ofTerms_surjective f
  obtain ⟨q, rfl⟩ := PresentedLawvereTheory.ofTerms_surjective g
  change arrowEquiv L n k (PresentedLawvereTheory.comp (ofTerms p) (ofTerms q)) = _
  rw [comp_ofTerms, arrowEquiv_ofTerms, arrowEquiv_ofTerms, arrowEquiv_ofTerms]
  simp only [eval_subst, comp_tuple]

/-- The evaluation morphism is a functor fixing arities and preserving pure arrows. -/
noncomputable def evaluationMorphism : (presentation L).Morphism L where
  map {n m} := arrowEquiv L n m
  map_id n := by
    rw [← (presentation L).pure_id, arrowEquiv_pure, L.pure_id]
  map_comp := arrowEquiv_comp L
  map_pure := arrowEquiv_pure L

/-- The presentation is isomorphic to the original theory over the finite arities. -/
noncomputable def presentationIso : presentation L ≅ L where
  hom := evaluationMorphism L
  inv :=
    { map := fun {n m} => (arrowEquiv L n m).symm
      map_id := fun n => (arrowEquiv L n n).symm_apply_eq.mpr
        ((evaluationMorphism L).map_id n).symm
      map_comp := fun {n m k} f g => by
        apply (arrowEquiv L n k).injective
        rw [Equiv.apply_symm_apply, arrowEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      map_pure := fun {n m} f => (arrowEquiv L n m).symm_apply_eq.mpr (arrowEquiv_pure L f).symm }
  hom_inv_id := by
    apply LawvereTheory.Morphism.ext
    funext n m f
    exact (arrowEquiv L n m).symm_apply_apply f
  inv_hom_id := by
    apply LawvereTheory.Morphism.ext
    funext n m f
    exact (arrowEquiv L n m).apply_symm_apply f

theorem exists_presentation : PresentationOfLawvereTheorySpec.Presents := by
  intro L
  have h : PresentedLawvereTheorySpec.IsPresentation (signature L) (equations L) (presentation L) :=
    ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  refine ⟨presentation L, h, presentationIso L, ?_⟩
  intro n m p
  exact arrowEquiv_ofTerms L p

end UniversalAlgebra.PresentationOfLawvereTheory
