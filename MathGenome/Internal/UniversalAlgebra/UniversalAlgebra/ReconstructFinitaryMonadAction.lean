import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.ReconstructFinitaryMonadAction
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FiniteKleisliLawvereTheory
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FinitaryFunctorSupports
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.LawvereModelCoordinates

/-! Reconstruction of a finitary monad algebra from the model of its finite operations. -/

universe u

open CategoryTheory CategoryTheory.Limits

namespace UniversalAlgebra.ReconstructFinitaryMonadAction

open FiniteKleisliLawvereTheory
open LawvereTheory (Model ofMonad)
open Specs.UniversalAlgebra.FinitaryFunctorSupports
  (inclusion subsetInclusion enumeratedInclusion)
open Specs.UniversalAlgebra.ReconstructFinitaryMonadAction
  (Evaluates ActionExistsUnique ActionLaws MorphismCompatibility)

variable {T : Monad (Type u)}

/-- Interpret an element of `T n` on a map from the chosen finite set to the carrier. -/
noncomputable def evaluate (M : Model.{u, u} (ofMonad T)) {n : Nat} (s : T.obj (Arity n))
    (j : Arity n ⟶ M.Carrier) : M.Carrier :=
  M.interpret ((operationEquiv T n).symm s) (componentsEquiv.symm j)

/-- The projection-coordinate specification is equivalent to evaluation on all tuples. -/
theorem evaluates_iff (M : Model.{u, u} (ofMonad T)) (a : T.obj M.Carrier ⟶ M.Carrier) :
    Evaluates M a ↔
      ∀ n (s : T.obj (Arity n)) (j : Arity n ⟶ M.Carrier),
        a (T.map j s) = evaluate M s j := by
  constructor
  · intro h n s j
    obtain ⟨x, hx⟩ := (M.coordinates_bijective n).surjective (componentsEquiv.symm j)
    have hj : componentsEquiv (M.coordinates n x) = j :=
      (congrArg componentsEquiv hx).trans (Equiv.apply_symm_apply _ _)
    rw [← hj, evaluate, Equiv.symm_apply_apply, M.interpret_coordinates]
    exact h n s x
  · intro h n s x
    have he := h n s (componentsEquiv (M.coordinates n x))
    rw [evaluate, Equiv.symm_apply_apply, M.interpret_coordinates] at he
    exact he

private theorem evaluate_projection (M : Model.{u, u} (ofMonad T)) {n : Nat}
    (i : Fin n) (j : Arity n ⟶ M.Carrier) :
    evaluate M (T.η.app (Arity n) (ULift.up i)) j = j (ULift.up i) :=
  M.interpret_projection i (componentsEquiv.symm j)

private theorem evaluate_reindex (M : Model.{u, u} (ofMonad T)) {n m : Nat}
    (s : T.obj (Arity n)) (f : Arity n ⟶ Arity m) (j : Arity m ⟶ M.Carrier) :
    evaluate M (T.map f s) j = evaluate M s (f ≫ j) := by
  let g : Fin n → Fin m := fun i => (f (ULift.up i)).down
  have hf : liftMap g = f := by
    apply ConcreteCategory.hom_ext
    intro i
    cases i
    rfl
  have hcomp : (ofMonad T).comp ((ofMonad T).pure g)
      ((operationEquiv T n).symm s) = (operationEquiv T m).symm (T.map f s) := by
    funext i
    rw [FiniteKleisliLawvereTheory.comp_apply]
    change T.μ.app (Arity m) (T.map (liftMap g ≫ T.η.app (Arity m)) s) = T.map f s
    rw [Functor.map_comp, types_comp_apply, hf]
    exact types_congr_hom (T.right_unit (Arity m)) (T.map f s)
  rw [evaluate, ← hcomp, M.interpret_comp_pure, evaluate]
  rfl

private theorem evaluate_substitution (M : Model.{u, u} (ofMonad T)) {n m : Nat}
    (t : Arity m ⟶ T.obj (Arity n)) (s : T.obj (Arity m)) (j : Arity n ⟶ M.Carrier) :
    evaluate M (T.μ.app (Arity n) (T.map t s)) j =
      evaluate M s (componentsEquiv (fun i => evaluate M (t (ULift.up i)) j)) := by
  let f : (ofMonad T).Hom n m := componentsEquiv.symm t
  have h : (ofMonad T).comp f ((operationEquiv T m).symm s) =
      (operationEquiv T n).symm (T.μ.app (Arity n) (T.map t s)) := by
    funext i
    rw [FiniteKleisliLawvereTheory.comp_apply]
    change T.μ.app (Arity n) (T.map (componentsEquiv (componentsEquiv.symm t)) s) = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [evaluate, ← h, M.interpret_comp, evaluate, Equiv.symm_apply_apply]
  simp only [LawvereTheoryData.π, comp_pure]
  rfl

private noncomputable def enumerate {X : Type u} (S : Finset X) : Arity S.card ⟶ (↥S : Type u) :=
  ↾fun i => S.equivFin.symm i.down

private noncomputable def indexOf {X : Type u} (S : Finset X) : (↥S : Type u) ⟶ Arity S.card :=
  ↾fun x => ULift.up (S.equivFin x)

private theorem indexOf_enumerate {X : Type u} (S : Finset X) :
    indexOf S ≫ enumerate S = 𝟙 (↥S : Type u) := by
  apply ConcreteCategory.hom_ext
  intro x
  exact S.equivFin.symm_apply_apply x

private theorem indexOf_enumeratedInclusion {X : Type u} (S : Finset X) :
    indexOf S ≫ enumeratedInclusion S = inclusion S := by
  change (indexOf S ≫ enumerate S) ≫ inclusion S = _
  rw [indexOf_enumerate, Category.id_comp]

private noncomputable def evaluateSupport (M : Model.{u, u} (ofMonad T)) (S : Finset M.Carrier)
    (s : T.obj (↥S : Type u)) : M.Carrier :=
  evaluate M (T.map (indexOf S) s) (enumeratedInclusion S)

private theorem evaluateSupport_map (M : Model.{u, u} (ofMonad T)) {n : Nat} (S : Finset M.Carrier)
    (f : Arity n ⟶ (↥S : Type u)) (s : T.obj (Arity n)) :
    evaluateSupport M S (T.map f s) = evaluate M s (f ≫ inclusion S) := by
  rw [evaluateSupport, ← types_comp_apply, ← Functor.map_comp, evaluate_reindex,
    Category.assoc, indexOf_enumeratedInclusion]

private theorem evaluateSupport_inclusion (M : Model.{u, u} (ofMonad T))
    {S R : Finset M.Carrier} (h : S ⊆ R) (s : T.obj (↥S : Type u)) :
    evaluateSupport M R (T.map (subsetInclusion h) s) = evaluateSupport M S s := by
  have hs : T.map (enumerate S) (T.map (indexOf S) s) = s := by
    rw [← types_comp_apply, ← Functor.map_comp, indexOf_enumerate, T.toFunctor.map_id]
    rfl
  calc
    evaluateSupport M R (T.map (subsetInclusion h) s) =
        evaluateSupport M R (T.map (enumerate S ≫ subsetInclusion h) (T.map (indexOf S) s)) := by
      rw [Functor.map_comp, types_comp_apply, hs]
    _ = evaluateSupport M S s := by
      rw [evaluateSupport_map]
      rfl

private theorem evaluateSupport_eq [PreservesFilteredColimits T.toFunctor]
    (M : Model.{u, u} (ofMonad T)) {S R : Finset M.Carrier}
    (s : T.obj (↥S : Type u)) (r : T.obj (↥R : Type u))
    (h : T.map (inclusion S) s = T.map (inclusion R) r) :
    evaluateSupport M S s = evaluateSupport M R r := by
  obtain ⟨Q, hS, hR, heq⟩ :=
    (FinitaryFunctorSupports.representative_eq_iff T.toFunctor s r).mp h
  rw [← evaluateSupport_inclusion M hS s, ← evaluateSupport_inclusion M hR r, heq]

private theorem exists_representation [PreservesFilteredColimits T.toFunctor]
    {X : Type u} (w : T.obj X) :
    ∃ (n : Nat) (s : T.obj (Arity n)) (j : Arity n ⟶ X), T.map j s = w := by
  obtain ⟨S, s, hs⟩ := FinitaryFunctorSupports.representative_exists T.toFunctor X w
  obtain ⟨t, ht⟩ := FinitaryFunctorSupports.enumerated_representative T.toFunctor S s
  exact ⟨S.card, t, enumeratedInclusion S, ht.trans hs⟩

private theorem unit_of_evaluates (M : Model.{u, u} (ofMonad T))
    (a : T.obj M.Carrier ⟶ M.Carrier) (ha : Evaluates M a) :
    T.η.app M.Carrier ≫ a = 𝟙 M.Carrier := by
  apply ConcreteCategory.hom_ext
  intro x
  let j : Arity 1 ⟶ M.Carrier := ↾fun _ => x
  have hη : T.map j (T.η.app (Arity 1) (ULift.up (0 : Fin 1))) =
      T.η.app M.Carrier x :=
    (types_congr_hom (T.η.naturality j) (ULift.up (0 : Fin 1))).symm
  change a (T.η.app M.Carrier x) = x
  rw [← hη, (evaluates_iff M a).mp ha, evaluate_projection]
  rfl

variable [PreservesFilteredColimits T.toFunctor]

/-- The action on the model carrier, evaluated using a finite support. -/
noncomputable def action (M : Model.{u, u} (ofMonad T)) : T.obj M.Carrier ⟶ M.Carrier :=
  ↾fun w =>
    let h := FinitaryFunctorSupports.representative_exists T.toFunctor M.Carrier w
    evaluateSupport M h.choose h.choose_spec.choose

private theorem action_apply_inclusion (M : Model.{u, u} (ofMonad T)) (S : Finset M.Carrier)
    (s : T.obj (↥S : Type u)) :
    action M (T.map (inclusion S) s) = evaluateSupport M S s := by
  let h := FinitaryFunctorSupports.representative_exists T.toFunctor M.Carrier
    (T.map (inclusion S) s)
  exact evaluateSupport_eq M h.choose_spec.choose s h.choose_spec.choose_spec

/-- The action formula for every tuple, including tuples with repeated entries. -/
theorem action_apply (M : Model.{u, u} (ofMonad T)) {n : Nat} (s : T.obj (Arity n))
    (j : Arity n ⟶ M.Carrier) : action M (T.map j s) = evaluate M s j := by
  classical
  let S : Finset M.Carrier := Finset.univ.image (fun i : Arity n => j i)
  let f : Arity n ⟶ (↥S : Type u) :=
    ↾fun i => ⟨j i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hj : f ≫ inclusion S = j := rfl
  rw [← hj, Functor.map_comp, types_comp_apply, action_apply_inclusion,
    evaluateSupport_map]

theorem action_evaluates (M : Model.{u, u} (ofMonad T)) : Evaluates M (action M) :=
  (evaluates_iff M _).mpr (fun _ => action_apply M)

theorem action_unique (M : Model.{u, u} (ofMonad T))
    (a : T.obj M.Carrier ⟶ M.Carrier) (ha : Evaluates M a) : a = action M := by
  apply ConcreteCategory.hom_ext
  intro w
  obtain ⟨n, s, j, rfl⟩ := exists_representation w
  exact ((evaluates_iff M a).mp ha n s j).trans (action_apply M s j).symm

theorem existsUnique_action : ActionExistsUnique.{u} :=
  fun _ _ M => ⟨action M, action_evaluates M, action_unique M⟩

private theorem lift_tuple {X : Type u} {m : Nat} (b : Arity m ⟶ T.obj X) :
    ∃ (n : Nat) (j : Arity n ⟶ X) (t : Arity m ⟶ T.obj (Arity n)), t ≫ T.map j = b := by
  obtain ⟨S, r, hr⟩ := FinitaryFunctorSupports.tuple_lift T.toFunctor
    (fun i : Arity m => b i)
  refine ⟨S.card, enumeratedInclusion S, ↾fun i => T.map (indexOf S) (r i), ?_⟩
  apply ConcreteCategory.hom_ext
  intro i
  change T.map (enumeratedInclusion S) (T.map (indexOf S) (r i)) = b i
  rw [← types_comp_apply, ← Functor.map_comp, indexOf_enumeratedInclusion]
  exact hr i

private theorem assoc_of_evaluates (M : Model.{u, u} (ofMonad T))
    (a : T.obj M.Carrier ⟶ M.Carrier) (ha : Evaluates M a) :
    T.μ.app M.Carrier ≫ a = T.map a ≫ a := by
  have hap := (evaluates_iff M a).mp ha
  apply ConcreteCategory.hom_ext
  intro w
  obtain ⟨m, s, b, rfl⟩ := exists_representation w
  obtain ⟨n, j, t, hb⟩ := lift_tuple b
  have hμ : T.μ.app M.Carrier (T.map b s) =
      T.map j (T.μ.app (Arity n) (T.map t s)) := by
    rw [← hb, Functor.map_comp, types_comp_apply]
    exact types_congr_hom (T.μ.naturality j) (T.map t s)
  have ht :
      componentsEquiv (fun i => evaluate M (t (ULift.up i)) j) = b ≫ a := by
    apply ConcreteCategory.hom_ext
    intro i
    change evaluate M (t i) j = a (b i)
    rw [← hb, types_comp_apply, hap]
  change a (T.μ.app M.Carrier (T.map b s)) = a (T.map a (T.map b s))
  rw [hμ, hap, evaluate_substitution, ht, ← hap m, Functor.map_comp, types_comp_apply]

theorem action_laws : ActionLaws.{u} := by
  intro T _ M a ha
  exact ⟨unit_of_evaluates M a ha, assoc_of_evaluates M a ha⟩

/-- The reconstructed Eilenberg–Moore algebra on the unchanged model carrier. -/
noncomputable def reconstruct (M : Model.{u, u} (ofMonad T)) :
    T.Algebra where
  A := M.Carrier
  a := action M
  unit := unit_of_evaluates M _ (action_evaluates M)
  assoc := assoc_of_evaluates M _ (action_evaluates M)

private theorem commutes_of_evaluates
    {M N : Model.{u, u} (ofMonad T)} (f : M ⟶ N)
    (a : T.obj M.Carrier ⟶ M.Carrier) (b : T.obj N.Carrier ⟶ N.Carrier)
    (ha : Evaluates M a) (hb : Evaluates N b) :
    T.map (f.hom.app ((ofMonad T).obj 1)) ≫ b =
      a ≫ f.hom.app ((ofMonad T).obj 1) := by
  let h : M.Carrier ⟶ N.Carrier := f.hom.app ((ofMonad T).obj 1)
  apply ConcreteCategory.hom_ext
  intro w
  obtain ⟨n, s, j, rfl⟩ := exists_representation w
  change b (T.map h (T.map j s)) = h (a (T.map j s))
  rw [← types_comp_apply (T.map j) (T.map h), ← Functor.map_comp, (evaluates_iff N b).mp hb,
    (evaluates_iff M a).mp ha]
  exact (LawvereTheory.Model.preservesOperations_of_hom f n
    ((operationEquiv T n).symm s) (componentsEquiv.symm j)).symm

theorem morphism_compatibility : MorphismCompatibility.{u} := by
  intro T _ M N f a b ha hb
  exact commutes_of_evaluates f a b ha hb

/-- A model morphism induces an algebra morphism with the same carrier map. -/
noncomputable def reconstructMap
    {M N : Model.{u, u} (ofMonad T)} (f : M ⟶ N) :
    reconstruct M ⟶ reconstruct N where
  f := f.hom.app ((ofMonad T).obj 1)
  h := commutes_of_evaluates f (action M) (action N) (action_evaluates M) (action_evaluates N)

end UniversalAlgebra.ReconstructFinitaryMonadAction
