import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitePresentationsApproximateModels
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.NonemptyEquationalModels
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Presentations
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.TermEvaluation

universe s a t b

namespace UniversalAlgebra.FinitePresentationApproximation

open CategoryTheory CategoryTheory.Limits
open NonemptyEquationalModelSpec (liftValue)

variable {S : Signature.{s}} {E : Set (ContextualIdentity S)}
  (A : NonemptyEquationalModel.{s, a} S E)

private def free (i : Index A.algebra) :
    NonemptyEquationalModel.Free.{s, a, max s a} S E i.names :=
  letI : Nonempty i.names := i.names_nonempty.to_subtype
  NonemptyEquationalModel.relativeFreeOn E i.names

private abbrev freeModel (i : Index A.algebra) : NonemptyEquationalModel.{s, max s a} S E :=
  (free A i).model

private theorem stageMembership : StageMembership E A.algebra :=
  fun i => NonemptyEquationalModel.quotient_satisfies (freeModel A i) (stageCongruence E i)

private abbrev stageModel (i : Index A.algebra) : NonemptyEquationalModel.{s, max s a} S E :=
  stage (stageMembership A) i

private abbrev termClass (i : Index A.algebra) (t : Term S i.names) : (stageModel A i).Carrier :=
  (stageCongruence E i).quotientMap (contextualFreeMk S E i.names t)

private theorem stage_finite_presentation (i : Index A.algebra) :
    (stageModel A i).HasFinitePresentation := by
  let : Finite i.relations := i.relations_finite
  refine NonemptyEquationalModel.hasFinitePresentation_of_source
    (free A i) (relationImage E i) (stageModel A i) (generator E i)
    i.names_finite (Set.finite_range _) ?_
  exact ⟨⟨Equiv.refl _, fun σ _ => rfl⟩, fun _ => rfl⟩

private theorem map_termClass (i : Index A.algebra) {C : NonemptyEquationalModel.{s, t} S E}
    (f : Hom (stageModel A i).algebra C.algebra) (t : Term S i.names) :
    f (termClass A i t) = t.eval C.algebra (fun a => f (generator E i a)) := by
  let q := (stageCongruence E i).quotientMap.comp
    (contextualFreeMk S E i.names)
  have hv : t.eval (Term.algebra S i.names) Term.var = t := Term.subst_variable t
  have he := (f.comp q).map_eval Term.var t
  rw [hv] at he
  exact he

private theorem hom_ext_on_generators (i : Index A.algebra)
    {C : NonemptyEquationalModel.{s, t} S E}
    {f g : Hom (stageModel A i).algebra C.algebra}
    (h : ∀ a : i.names, f (generator E i a) = g (generator E i a)) : f = g := by
  apply Hom.ext
  intro x
  obtain ⟨q, rfl⟩ := (stageCongruence E i).quotientMap_surjective x
  obtain ⟨t, rfl⟩ := (contextualCongruence S E i.names).quotientMap_surjective q
  change f (termClass A i t) = g (termClass A i t)
  rw [map_termClass, map_termClass, funext h]

private theorem relation_eq (i : Index A.algebra) (p : Term S A.Carrier × Term S A.Carrier)
    (hp : p ∈ i.relations) :
    termClass A i (p.1.restrictVariables i.names (i.supported p hp).1) =
      termClass A i (p.2.restrictVariables i.names (i.supported p hp).2) :=
  ((stageCongruence E i).quotientMap_eq_iff _ _).mpr
    (Congruence.rel_le_generated _ _ ⟨⟨p, hp⟩, rfl⟩)

private theorem freeExtension_exists (i : Index A.algebra)
    (C : NonemptyEquationalModel.{s, t} S E) (v : i.names → C.Carrier) :
    ∃! h : Hom (freeModel A i).algebra C.algebra,
      ∀ j, h (contextualFreeGenerator S E i.names j) = v j :=
  existsUnique_contextualFreeHom C.algebra C.satisfies v

private noncomputable def freeExtension (i : Index A.algebra)
    (C : NonemptyEquationalModel.{s, t} S E) (v : i.names → C.Carrier) :
    Hom (freeModel A i).algebra C.algebra :=
  Classical.choose (freeExtension_exists A i C v).exists

private theorem freeExtension_generator (i : Index A.algebra)
    (C : NonemptyEquationalModel.{s, t} S E) (v : i.names → C.Carrier) (j : i.names) :
    freeExtension A i C v (contextualFreeGenerator S E i.names j) = v j :=
  Classical.choose_spec (freeExtension_exists A i C v).exists j

private theorem freeExtension_on_terms (i : Index A.algebra)
    (C : NonemptyEquationalModel.{s, t} S E) (v : i.names → C.Carrier) (t : Term S i.names) :
    freeExtension A i C v (contextualFreeMk S E i.names t) = t.eval C.algebra v :=
  contextualFreeHom_mk v (freeExtension A i C v) (freeExtension_generator A i C v) t

/-- An assignment respecting the recorded equations extends to the presentation. -/
private noncomputable def extend (i : Index A.algebra) (C : NonemptyEquationalModel.{s, t} S E)
    (v : i.names → C.Carrier)
    (h : ∀ p (hp : p ∈ i.relations),
      (p.1.restrictVariables i.names (i.supported p hp).1).eval C.algebra v =
        (p.2.restrictVariables i.names (i.supported p hp).2).eval C.algebra v) :
    Hom (stageModel A i).algebra C.algebra :=
  Presentation.factorTo (F := (freeModel A i).toNonemptyAlg) (A := C.toNonemptyAlg)
    (fun a b => (a, b) ∈ relationImage E i) (freeExtension A i C v) (by
      rintro a b ⟨⟨p, hp⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      change
        freeExtension A i C v (contextualFreeMk S E i.names
          (p.1.restrictVariables i.names (i.supported p hp).1)) =
        freeExtension A i C v (contextualFreeMk S E i.names
          (p.2.restrictVariables i.names (i.supported p hp).2))
      rw [freeExtension_on_terms, freeExtension_on_terms]
      exact h p hp)

private theorem extend_generator (i : Index A.algebra)
    (C : NonemptyEquationalModel.{s, t} S E) (v : i.names → C.Carrier) (h)
    (a : i.names) : extend A i C v h (generator E i a) = v a :=
  freeExtension_generator A i C v a

private theorem termClass_eq_eval (i : Index A.algebra) (t : Term S i.names) :
    termClass A i t = t.eval (stageModel A i).algebra (generator E i) :=
  map_termClass A i (C := stageModel A i) (Hom.id _) t

private def includeNames {i j : Index A.algebra} (h : i ≤ j) : i.names → j.names :=
  fun a => ⟨a.val, (Index.le_iff.mp h).1 a.property⟩

/-- Restricting a term to either context gives the same value under compatible assignments. -/
private theorem eval_includeNames {i j : Index A.algebra} (h : i ≤ j)
    (t : Term S A.Carrier) (hi : t.support ⊆ i.names) (hj : t.support ⊆ j.names) :
    (t.restrictVariables i.names hi).eval (stageModel A j).algebra
        (generator E j ∘ includeNames A h) =
      (t.restrictVariables j.names hj).eval (stageModel A j).algebra (generator E j) := by
  let default : A.Carrier → (stageModel A j).Carrier :=
    fun _ => Classical.choice (stageModel A j).property
  let v := Function.extend (Subtype.val : j.names → A.Carrier) (generator E j) default
  apply Eq.trans (Term.eval_restrictVariables_of_agree _ t i.names hi v _ ?_)
    (Term.eval_restrictVariables_of_agree _ t j.names hj v _ ?_).symm
  · intro a ha
    exact (Subtype.val_injective.extend_apply _ _ (includeNames A h ⟨a, hi ha⟩)).symm
  · intro a ha
    exact (Subtype.val_injective.extend_apply _ _ (⟨a, hj ha⟩ : j.names)).symm

private noncomputable def transition {i j : Index A.algebra} (h : i ≤ j) :
    Hom (stageModel A i).algebra (stageModel A j).algebra :=
  extend A i (stageModel A j) (generator E j ∘ includeNames A h) (by
    intro p hp
    have hq := (Index.le_iff.mp h).2 hp
    rw [eval_includeNames A h p.1 (i.supported p hp).1 (j.supported p hq).1,
      eval_includeNames A h p.2 (i.supported p hp).2 (j.supported p hq).2,
      ← termClass_eq_eval, ← termClass_eq_eval]
    exact relation_eq A j p hq)

@[simp]
private theorem transition_generator {i j : Index A.algebra} (h : i ≤ j) (a : i.names) :
    transition A h (generator E i a) = generator E j (includeNames A h a) :=
  extend_generator A i (stageModel A j) _ _ a

/-- The inclusion maps on names induce the directed diagram of presentations. -/
noncomputable def transitions : Transitions (stageMembership A) where
  map := transition A
  map_id i := by
    change transition A (le_refl i) = Hom.id _
    apply hom_ext_on_generators A i (C := stageModel A i)
    intro a
    rw [transition_generator]
    rfl
  map_comp {i j k} hij hjk := by
    change transition A (hij.trans hjk) = (transition A hjk).comp (transition A hij)
    apply hom_ext_on_generators A i (C := stageModel A k)
    intro a
    change transition A (hij.trans hjk) (generator E i a) =
      transition A hjk (transition A hij (generator E i a))
    rw [transition_generator, transition_generator, transition_generator]
    rfl
  map_generator := transition_generator A

private noncomputable def toOriginal (i : Index A.algebra) : Hom (stageModel A i).algebra A.algebra :=
  extend A i A Subtype.val (by
    intro p hp
    exact (Term.eval_restrictVariables A.algebra p.1 i.names (i.supported p hp).1 id).trans
      ((i.sound p hp).trans
        (Term.eval_restrictVariables A.algebra p.2 i.names (i.supported p hp).2 id).symm))

@[simp]
private theorem toOriginal_generator (i : Index A.algebra) (a : i.names) :
    toOriginal A i (generator E i a) = a.val :=
  extend_generator A i A _ _ a

/-- The canonical legs send each marked name to the element it denotes. -/
private noncomputable def originalLegs : CompatibleFamily (transitions A) A.algebra where
  app := toOriginal A
  naturality {i j} hij := by
    change (toOriginal A j).comp (transition A hij) = toOriginal A i
    apply hom_ext_on_generators A i (C := A)
    intro a
    calc
      _ = toOriginal A j (transition A hij (generator E i a)) := rfl
      _ = toOriginal A j (generator E j (includeNames A hij a)) :=
        congrArg (toOriginal A j) (transition_generator A hij a)
      _ = a.val := toOriginal_generator A j _
      _ = _ := (toOriginal_generator A i a).symm

private def operationPair (σ : S.Symbol) (a : Fin (S.arity σ) → A.Carrier) :
    Term S A.Carrier × Term S A.Carrier :=
  (Term.app σ (fun j => Term.var (a j)), Term.var (A.algebra.op σ a))

/-- Include the input names, the result name, and the equation relating them.
The result name ensures this stage is nonempty even for a nullary operation. -/
private def operationIndex (σ : S.Symbol) (a : Fin (S.arity σ) → A.Carrier) :
    Index A.algebra where
  names := insert (A.algebra.op σ a) (Set.range a)
  names_finite := (Set.finite_range a).insert _
  names_nonempty := ⟨_, Set.mem_insert _ _⟩
  relations := {operationPair A σ a}
  relations_finite := Set.finite_singleton _
  supported p hp := by
    have he : p = operationPair A σ a := Set.mem_singleton_iff.mp hp
    subst p
    constructor
    · intro x hx
      have hx' : x ∈ ⋃ j, ({a j} : Set A.Carrier) := hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
      exact Set.mem_insert_of_mem _ ⟨j, (Set.mem_singleton_iff.mp hj).symm⟩
    · exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  sound p hp := by
    have he : p = operationPair A σ a := Set.mem_singleton_iff.mp hp
    subst p
    rfl

private def inputName (σ : S.Symbol) (a : Fin (S.arity σ) → A.Carrier)
    (j : Fin (S.arity σ)) : (operationIndex A σ a).names :=
  ⟨a j, Set.mem_insert_of_mem _ (Set.mem_range_self j)⟩

private def resultName (σ : S.Symbol) (a : Fin (S.arity σ) → A.Carrier) :
    (operationIndex A σ a).names :=
  ⟨A.algebra.op σ a, Set.mem_insert _ _⟩

private theorem operation_eq (σ : S.Symbol) (a : Fin (S.arity σ) → A.Carrier) :
    (stageModel A (operationIndex A σ a)).algebra.op σ
        (fun j => generator E _ (inputName A σ a j)) =
      generator E _ (resultName A σ a) := by
  have h := relation_eq A (operationIndex A σ a) (operationPair A σ a) (Set.mem_singleton _)
  rw [termClass_eq_eval, termClass_eq_eval] at h
  exact h

variable {C : NonemptyEquationalModel.{s, t} S E}

private def singletonName (a : A.Carrier) :
    (Index.singleton (M := A.algebra) a).names :=
  ⟨a, rfl⟩

private def descFun (c : CompatibleFamily (transitions A) C.algebra) (a : A.Carrier) : C.Carrier :=
  c.app (Index.singleton a) (generator E _ (singletonName A a))

private theorem descFun_on_name (c : CompatibleFamily (transitions A) C.algebra)
    (i : Index A.algebra) (a : i.names) :
    descFun A c a.val = c.app i (generator E i a) := by
  let j := Index.singleton (M := A.algebra) a.val
  have hji : j ≤ i := Index.le_iff.mpr
    ⟨Set.singleton_subset_iff.mpr a.property, Set.empty_subset _⟩
  have hc : (c.app i).comp (transition A hji) = c.app j :=
    c.naturality hji
  have he := DFunLike.congr_fun hc (generator E j (singletonName A a.val))
  exact he.symm.trans
    (congrArg (c.app i) (transition_generator A hji (singletonName A a.val)))

private def desc (c : CompatibleFamily (transitions A) C.algebra) : Hom A.algebra C.algebra where
  toFun := descFun A c
  map_op' σ a := by
    let i := operationIndex A σ a
    calc
      descFun A c (A.algebra.op σ a) =
          c.app i (generator E i (resultName A σ a)) :=
        descFun_on_name A c i (resultName A σ a)
      _ = c.app i ((stageModel A i).algebra.op σ
            (fun j => generator E i (inputName A σ a j))) :=
        congrArg (c.app i) (operation_eq A σ a).symm
      _ = C.algebra.op σ
            (fun j => c.app i (generator E i (inputName A σ a j))) :=
        (c.app i).map_op σ _
      _ = C.algebra.op σ (fun j => descFun A c (a j)) :=
        congrArg (C.algebra.op σ)
          (funext fun j => (descFun_on_name A c i (inputName A σ a j)).symm)

/-- The diagram, its finite-presentation certificates, and its mixed-carrier legs. -/
noncomputable def approximation : Data A where
  membership := stageMembership A
  transitions := transitions A
  legs := originalLegs A
  on_generator := toOriginal_generator A
  finite_presentation := stage_finite_presentation A

/-- A compatible cocone factors uniquely through the original model, at every
carrier level of the point. -/
theorem isMixedColimit : Data.IsMixedColimit.{s, a, t} A (approximation A) := by
  intro C c
  refine ⟨desc A c, ?_, ?_⟩
  · intro i
    change (desc A c).comp (toOriginal A i) = c.app i
    apply hom_ext_on_generators A i (C := C)
    intro a
    exact (congrArg (desc A c) (toOriginal_generator A i a)).trans (descFun_on_name A c i a)
  · intro m hm
    apply Hom.ext
    intro a
    let i := Index.singleton (M := A.algebra) a
    have h : m.comp (toOriginal A i) = c.app i := hm i
    have he := DFunLike.congr_fun h (generator E i (singletonName A a))
    exact (congrArg m (toOriginal_generator A i (singletonName A a))).symm.trans he

local instance (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    Category.{t} (NonemptyEquationalModelSpec.objectValue.{s, t} S E) :=
  NonemptyEquationalModelSpec.categoryValue S E

/-- Regard an ambient cocone as a compatible family on the original stages. -/
private def Data.unliftFamily (d : Data A) (c : Cocone (d.liftedDiagram.{s, a, b})) :
    CompatibleFamily d.transitions c.pt.val.val.algebra where
  app i := (show Hom _ c.pt.val.val.algebra from c.ι.app i).comp (liftUp (stage d.membership i))
  naturality {i j} hij := by
    have hw : (show Hom _ c.pt.val.val.algebra from c.ι.app j).comp
        (d.liftedDiagram.map (homOfLE hij)) = c.ι.app i := c.w (homOfLE hij)
    exact Hom.ext fun x => DFunLike.congr_fun hw (ULift.up x)

/-- Transporting the stages and the original point by their carrier isomorphisms
gives an ordinary colimit in the common ambient model category. -/
noncomputable def Data.isColimitOfMixed (d : Data A)
    (h : Data.IsMixedColimit.{s, a, max s a b} A d) :
    IsColimit (d.cocone.{s, a, b}) := by
  have hex (c : Cocone (d.liftedDiagram.{s, a, b})) :=
    (h c.pt (d.unliftFamily A c)).exists
  let f (c : Cocone (d.liftedDiagram.{s, a, b})) := Classical.choose (hex c)
  have hf (c : Cocone (d.liftedDiagram.{s, a, b})) :=
    Classical.choose_spec (hex c)
  refine
    { desc := fun c => (f c).comp (liftDown A)
      fac := ?_
      uniq := ?_ }
  · intro c i
    change ((f c).comp (liftDown A)).comp (d.liftedLeg i) = c.ι.app i
    exact Hom.ext fun x => DFunLike.congr_fun (hf c i) x.down
  · intro c m hm
    let g : Hom (liftValue.{s, a, max s b} A).val.val.algebra c.pt.val.val.algebra := m
    have hg : ∀ i, (g.comp (liftUp A)).comp (d.legs.app i) = (d.unliftFamily A c).app i := by
      intro i
      have hi : g.comp (d.liftedLeg i) = c.ι.app i := hm i
      exact Hom.ext fun x => DFunLike.congr_fun hi (ULift.up x)
    have he : g.comp (liftUp A) = f c := (h c.pt (d.unliftFamily A c)).unique hg (hf c)
    change g = (f c).comp (liftDown A)
    exact Hom.ext fun x => DFunLike.congr_fun he x.down

/-- The lifted stages are still finitely presented in the same equational class. -/
theorem Data.lifted_finite_presentation (d : Data A) (i : Index A.algebra) :
    NonemptyEquationalModel.HasFinitePresentation (d.liftedDiagram.{s, a, b}.obj i) :=
  (NonemptyEquationalModel.lift_hasFinitePresentation_iff (stage d.membership i)).mpr
    (d.finite_presentation i)

/-- The finite presentation diagram in the common ambient model category. -/
noncomputable def diagram :
    Index A.algebra ⥤ NonemptyEquationalModel.{s, max s a b} S E :=
  (approximation A).liftedDiagram.{s, a, b}

/-- The canonical ambient cocone, with point isomorphic to the original model. -/
noncomputable def cocone : Cocone (diagram.{s, a, b} A) :=
  (approximation A).cocone.{s, a, b}

theorem diagram_finite_presentation (i : Index A.algebra) :
    ((diagram.{s, a, b} A).obj i).HasFinitePresentation :=
  (approximation A).lifted_finite_presentation A i

/-- The ordinary colimit after transport to an arbitrary common ambient level. -/
noncomputable def isColimit : IsColimit (cocone.{s, a, b} A) :=
  (approximation A).isColimitOfMixed A (isMixedColimit A)

theorem exists_approximation : ExistsApproximation.{s, a, t, b} := by
  intro S E A
  let : Nonempty A.val.val.Carrier := A.property
  exact ⟨inferInstance, approximation A, isMixedColimit A, ⟨isColimit A⟩⟩

end UniversalAlgebra.FinitePresentationApproximation
