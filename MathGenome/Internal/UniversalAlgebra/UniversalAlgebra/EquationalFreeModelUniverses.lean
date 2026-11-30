import Mathlib.Logic.Small.Basic
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.ContextualTermQuotient
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GeneratedSubuniverseValues
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Preservation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.QuotientFactorization

universe s x f t y k

namespace UniversalAlgebra

variable {S : Signature.{s}} {E : Set (ContextualIdentity S)} {X : Type x}

/-- The quotient interpretation on the contextual term classes over the original variables. -/
def contextualFreeAlgebra (S : Signature.{s}) (E : Set (ContextualIdentity S)) (X : Type x) :
    Algebra S (ContextualTerms S E X) :=
  (contextualCongruence S E X).quotientAlgebra

/-- The class map from the term algebra to the contextual quotient. -/
def contextualFreeMk (S : Signature.{s}) (E : Set (ContextualIdentity S)) (X : Type x) :
    Hom (Term.algebra S X) (contextualFreeAlgebra S E X) :=
  (contextualCongruence S E X).quotientMap

/-- The free marking sends each name to the class of its variable term. -/
def contextualFreeGenerator (S : Signature.{s}) (E : Set (ContextualIdentity S)) (X : Type x)
    (i : X) : ContextualTerms S E X :=
  contextualFreeMk S E X (.var i)

theorem contextualFree_nonempty_iff
    (S : Signature.{s}) (E : Set (ContextualIdentity S)) (X : Type x) :
    Nonempty (ContextualTerms S E X) ↔ Nonempty (Term S X) :=
  (contextualTerms_nonempty_iff S E X).trans Term.nonempty_iff.symm

theorem contextualFree_satisfies (S : Signature.{s}) (E : Set (ContextualIdentity S))
    (X : Type x) : (contextualFreeAlgebra S E X).SatisfiesIdentities E := by
  intro e he v
  let q := contextualFreeMk S E X
  obtain ⟨pick, hpick⟩ := (contextualCongruence S E X).quotientMap_surjective.hasRightInverse
  let w : Fin e.1 → Term S X := pick ∘ v
  have hw : q ∘ w = v := funext fun i => hpick (v i)
  have h₁ := q.map_eval w e.2.1
  have h₂ := q.map_eval w e.2.2
  rw [hw] at h₁ h₂
  have heq : q (e.2.1.subst w) = q (e.2.2.subst w) :=
    ((contextualCongruence S E X).quotientMap_eq_iff _ _).2
      (contextualCongruence_of_instance S E X e he w)
  exact h₁.symm.trans (heq.trans h₂)

section Extension

variable {B : Type t} {N : Algebra S B}

theorem contextualCongruence_sound (N : Algebra S B) (hN : N.SatisfiesIdentities E)
    (v : X → B) {p q : Term S X} (hpq : contextualCongruence S E X p q) :
    p.eval N v = q.eval N v := by
  let θ : Congruence (Term.algebra S X) :=
    Congruence.ofSetoid (Setoid.ker (Term.eval N v)) (by
      intro σ a b hab
      change Term.eval N v (.app σ a) = Term.eval N v (.app σ b)
      rw [Term.eval_app, Term.eval_app]
      exact congrArg (N.op σ) (funext hab))
  have hle : contextualCongruence S E X ≤ θ :=
    (contextualCongruence_le_iff S E X θ).2 (by
      intro e he w
      change (e.2.1.subst w).eval N v = (e.2.2.subst w).eval N v
      rw [Term.eval_subst, Term.eval_subst]
      exact hN e he (Term.eval N v ∘ w))
  exact hle hpq

/-- Every map extending the marking acts by evaluation on each term class. -/
theorem contextualFreeHom_mk (v : X → B)
    (h : Hom (contextualFreeAlgebra S E X) N)
    (hh : ∀ i, h (contextualFreeGenerator S E X i) = v i) (p : Term S X) :
    h (contextualFreeMk S E X p) = p.eval N v := by
  let g := h.comp (contextualFreeMk S E X)
  have hg : g ∘ (Term.variable : X → Term S X) = v := funext hh
  have heval := g.map_eval Term.variable p
  rw [hg] at heval
  exact (congrArg g (Term.subst_variable p).symm).trans heval

/-- Evaluation is the unique homomorphism extending the marking, at any target universe. -/
theorem existsUnique_contextualFreeHom (N : Algebra S B) (hN : N.SatisfiesIdentities E)
    (v : X → B) :
    ∃! h : Hom (contextualFreeAlgebra S E X) N, ∀ i, h (contextualFreeGenerator S E X i) = v i := by
  let θ := contextualCongruence S E X
  let g : Hom (Term.algebra S X) N := ⟨Term.eval N v, fun _ _ => rfl⟩
  let h : Hom (contextualFreeAlgebra S E X) N :=
    θ.quotientLift g (fun _ _ => contextualCongruence_sound N hN v)
  have hh : ∀ i, h (contextualFreeGenerator S E X i) = v i := fun _ => rfl
  refine ⟨h, hh, fun h' hh' => Hom.ext fun a => ?_⟩
  obtain ⟨p, rfl⟩ := θ.quotientMap_surjective a
  exact (contextualFreeHom_mk v h' hh' p).trans (contextualFreeHom_mk v h hh p).symm

end Extension

private def transportAlgebra {A : Type f} {B : Type t} (M : Algebra S A) (e : A ≃ B) :
    Algebra S B :=
  ⟨fun σ b => e (M.op σ (e.symm ∘ b))⟩

private def transportIso {A : Type f} {B : Type t} (M : Algebra S A) (e : A ≃ B) :
    AlgIso M (transportAlgebra M e) where
  toEquiv := e
  map_op' σ a := by simp [transportAlgebra, Function.comp_def]

/-- The contextual congruence is exactly agreement in the nonempty equational models.
The quotient itself tests the converse, with a lift if the test universe is larger. -/
theorem contextualCongruence_iff_modelEvaluations (hne : Nonempty (Term S X)) (p q : Term S X) :
    contextualCongruence S E X p q ↔
      ∀ (B : Type (max s x t)) [Nonempty B] (N : Algebra S B), N.SatisfiesIdentities E →
        ∀ v : X → B, p.eval N v = q.eval N v := by
  constructor
  · intro hpq B _ N hN v
    obtain ⟨h, hh, _⟩ := existsUnique_contextualFreeHom N hN v
    rw [← contextualFreeHom_mk v h hh p, ← contextualFreeHom_mk v h hh q]
    exact congrArg h (((contextualCongruence S E X).quotientMap_eq_iff p q).2 hpq)
  · intro h
    let A := ContextualTerms S E X
    let M := contextualFreeAlgebra S E X
    let e : A ≃ ULift.{t} A := Equiv.ulift.symm
    let _ : Nonempty (ULift.{t} A) := ((contextualFree_nonempty_iff S E X).2 hne).map e
    let j := (transportIso M e).toHom
    have hM : (transportAlgebra M e).SatisfiesIdentities E :=
      fun eq he => Algebra.satisfiesIdentity_of_surjective j e.surjective
        (contextualFree_satisfies S E X eq he)
    let i := contextualFreeGenerator S E X
    have hij : ∀ z, j (i z) = (j ∘ i) z := fun _ => rfl
    have hext := h (ULift.{t} A) (transportAlgebra M e) hM (j ∘ i)
    rw [← contextualFreeHom_mk (j ∘ i) j hij p, ← contextualFreeHom_mk (j ∘ i) j hij q] at hext
    exact ((contextualCongruence S E X).quotientMap_eq_iff p q).1 (e.injective hext)

/-- The unique extension property tested on nonempty models at a specified target universe. -/
def IsFreeAt {S : Signature.{s}} {X : Type x} {F : Type f}
    (E : Set (ContextualIdentity S)) (M : Algebra S F) (ι : X → F) : Prop :=
  ∀ (B : Type t) [Nonempty B] (N : Algebra S B), N.SatisfiesIdentities E →
    ∀ v : X → B, ∃! h : Hom M N, ∀ i, h (ι i) = v i

/-- Freeness of a marked nonempty model, tested at the level of the signature,
the original names and the marked carrier. -/
def IsNonemptyFree {F : Type f} (E : Set (ContextualIdentity S))
    (M : Algebra S F) (ι : X → F) : Prop :=
  Nonempty F ∧ M.SatisfiesIdentities E ∧ IsFreeAt.{s, x, f, max s x f} E M ι

private theorem small_generatedRange {Y : Type y} {B : Type t} (N : Algebra S B)
    (v : Y → B) [Small.{k} (Term S Y)] :
    Small.{k} (generatedSubuniverse N (Set.range v)) := by
  let G := generatedSubuniverse N (Set.range v)
  have hG := generatedSubuniverse_isSubuniverse N (Set.range v)
  let w : Y → G := fun i => ⟨v i, subset_generatedSubuniverse N _ ⟨i, rfl⟩⟩
  apply small_of_surjective (f := Term.eval hG.algebra w)
  intro a
  obtain ⟨n, p, u, hu, hp⟩ := mem_generatedSubuniverse_iff_finite_term.mp a.property
  choose z hz using hu
  have huv : v ∘ z = u := funext hz
  refine ⟨p.rename z, Subtype.ext ?_⟩
  change hG.inclusion (Term.eval hG.algebra w (p.rename z)) = a.val
  rw [hG.inclusion.map_eval]
  change (p.subst (Term.variable ∘ z)).eval N v = a.val
  rw [Term.eval_subst]
  exact huv ▸ hp

/-- A nonempty generated subalgebra can be presented at any level where its term type is small. -/
private theorem exists_small_generatedModel {Y : Type y} {B : Type t} (N : Algebra S B)
    (hN : N.SatisfiesIdentities E) (v : Y → B) (hne : Nonempty Y) [Small.{k} (Term S Y)] :
    ∃ (C : Type k) (_ : Nonempty C) (P : Algebra S C), P.SatisfiesIdentities E ∧
      ∃ e : Embedding P N, Set.range e.val = generatedSubuniverse N (Set.range v) := by
  let G := generatedSubuniverse N (Set.range v)
  have hG := generatedSubuniverse_isSubuniverse N (Set.range v)
  let _ : Small.{k} G := small_generatedRange N v
  let e := equivShrink G
  let P := transportAlgebra hG.algebra e
  let i := hG.inclusion.comp (transportIso hG.algebra e).symm.toHom
  have hi : Function.Injective i := Subtype.val_injective.comp e.symm.injective
  let j : Embedding P N := ⟨i, hi⟩
  refine ⟨Shrink G, hne.map (fun y => e ⟨v y, subset_generatedSubuniverse N _ ⟨y, rfl⟩⟩),
    P, (fun eq he => Algebra.satisfiesIdentity_of_embedding j (hN eq he)), j, ?_⟩
  ext b
  constructor
  · rintro ⟨c, rfl⟩
    exact (e.symm c).property
  · intro hb
    exact ⟨e ⟨b, hb⟩, congrArg Subtype.val (e.symm_apply_apply ⟨b, hb⟩)⟩

private theorem exists_homOfRange {F : Type f} {B : Type t} {C : Type k}
    {M : Algebra S F} {N : Algebra S B} {P : Algebra S C}
    (h : Hom M N) (e : Embedding P N) (hh : Set.range h ⊆ Set.range e.val) :
    ∃ g : Hom M P, ∀ a, e.val (g a) = h a := by
  have hx (a : F) : ∃ c, e.val c = h a := hh ⟨a, rfl⟩
  choose g hg using hx
  refine ⟨⟨g, fun σ a => e.property ?_⟩, hg⟩
  change e.val (g (M.op σ a)) = e.val (P.op σ (g ∘ a))
  rw [hg, e.val.map_op, h.map_op]
  exact congrArg (N.op σ) (funext fun i => (hg (a i)).symm)

/-- Testing at the size of the signature, names and marked carrier suffices for all targets. -/
theorem IsNonemptyFree.isFreeAt {F : Type f} {M : Algebra S F} {ι : X → F}
    (h : IsNonemptyFree E M ι) : IsFreeAt.{s, x, f, t} E M ι := by
  obtain ⟨hne, _, htest⟩ := h
  intro B hB N hN v
  have hex : ∃ g : Hom M N, ∀ i, g (ι i) = v i := by
    let b := hB.some
    let w : X ⊕ Unit → B := Sum.elim v (fun _ => b)
    let _ : Small.{max s x f} (Term S (X ⊕ Unit)) := small_lift.{max s x, f} _
    obtain ⟨C, hC, P, hP, e, he⟩ :=
      exists_small_generatedModel N hN w ⟨Sum.inr ()⟩
    have hv (i : X) : ∃ c, e.val c = v i := by
      change v i ∈ Set.range e.val
      rw [he]
      exact subset_generatedSubuniverse N _ ⟨Sum.inl i, rfl⟩
    choose u hu using hv
    obtain ⟨g, hg, _⟩ := @htest C hC P hP u
    exact ⟨e.val.comp g, fun i => (congrArg e.val (hg i)).trans (hu i)⟩
  obtain ⟨g, hg⟩ := hex
  refine ⟨g, hg, fun h' hh' => ?_⟩
  let w : F ⊕ F → B := Sum.elim h' g
  let _ : Small.{max s x f} (Term S (F ⊕ F)) := small_lift.{max s f, x} _
  obtain ⟨C, hC, P, hP, e, he⟩ :=
    exists_small_generatedModel N hN w (hne.map Sum.inl)
  obtain ⟨l, hl⟩ := exists_homOfRange h' e (by
    rw [he]
    rintro _ ⟨a, rfl⟩
    exact subset_generatedSubuniverse N _ ⟨Sum.inl a, rfl⟩)
  obtain ⟨r, hr⟩ := exists_homOfRange g e (by
    rw [he]
    rintro _ ⟨a, rfl⟩
    exact subset_generatedSubuniverse N _ ⟨Sum.inr a, rfl⟩)
  obtain ⟨m, _, hm⟩ := @htest C hC P hP (l ∘ ι)
  have hrl (i : X) : r (ι i) = (l ∘ ι) i := e.property <| calc
    e.val (r (ι i)) = g (ι i) := hr (ι i)
    _ = v i := hg i
    _ = h' (ι i) := (hh' i).symm
    _ = e.val (l (ι i)) := (hl (ι i)).symm
  have hEq : l = r := (hm l (fun _ => rfl)).trans (hm r hrl).symm
  exact Hom.ext fun a => (hl a).symm.trans
    ((congrArg (fun z : Hom M P => e.val (z a)) hEq).trans (hr a))

theorem isNonemptyFree_iff_isFreeAt_larger {F : Type f} (M : Algebra S F) (ι : X → F)
    (hne : Nonempty F) (hM : M.SatisfiesIdentities E) :
    IsNonemptyFree E M ι ↔ IsFreeAt.{s, x, f, max s x f t} E M ι := by
  refine ⟨fun h => h.isFreeAt, fun h => ⟨hne, hM, ?_⟩⟩
  intro B hB N hN v
  let e : B ≃ ULift.{t} B := Equiv.ulift.symm
  let iso := transportIso N e
  let N' := transportAlgebra N e
  have hN' : N'.SatisfiesIdentities E :=
    fun eq he => Algebra.satisfiesIdentity_of_surjective iso.toHom e.surjective (hN eq he)
  obtain ⟨g, hg, huniq⟩ := @h (ULift.{t} B) (hB.map e) N' hN' (iso.toHom ∘ v)
  refine ⟨iso.symm.toHom.comp g, fun i => ?_, fun g' hg' => Hom.ext fun a => ?_⟩
  · change e.symm (g (ι i)) = v i
    exact (congrArg e.symm (hg i)).trans (e.symm_apply_apply (v i))
  · have heq := huniq (iso.toHom.comp g') (fun i => congrArg e (hg' i))
    change g' a = e.symm (g a)
    calc
      g' a = e.symm (e (g' a)) := (e.symm_apply_apply _).symm
      _ = e.symm (g a) := congrArg (fun z : Hom M N' => e.symm (z a)) heq

end UniversalAlgebra
