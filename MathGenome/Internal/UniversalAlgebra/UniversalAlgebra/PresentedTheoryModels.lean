import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EquationalSetAlgebra
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.LawvereModelCoordinates
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.PresentedLawvereTheory
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.PresentedTheoryModels
import Batteries.Tactic.OpenPrivate

universe s v

open CategoryTheory CategoryTheory.Limits

namespace UniversalAlgebra.PresentedTheoryModels

open LawvereTheory.Model (ChosenPower chosenPowerEquiv)

open private isLimitMapFanEquiv from MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.LawvereTheory
open private PresentedLawvereTheory.ofTerms_surjective from MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.PresentedLawvereTheory

variable {S : Signature.{s}} {E : Set (ContextualIdentity S)} {n m k : Nat}

local notation "ℒ" => presentedTheory S E

/-- Contextual equivalence implies equal values under every assignment in a model of the equations. -/
theorem eval_eq_of_contextualCongruence (A : EquationalSetAlgebra.{s, v} S E)
    (a : Fin n → A.Carrier) {p q : Term S (Fin n)}
    (h : contextualCongruence S E (Fin n) p q) :
    p.eval A.algebra a = q.eval A.algebra a := by
  let θ : Congruence (Term.algebra S (Fin n)) :=
    Congruence.ofSetoid (Setoid.comap (Term.eval A.algebra a) ⊥) (by
      intro σ t u htu
      change (Term.app σ t).eval A.algebra a = (Term.app σ u).eval A.algebra a
      rw [Term.eval_app, Term.eval_app]
      exact congrArg (A.algebra.op σ) (funext htu))
  have hθ : contextualCongruence S E (Fin n) ≤ θ :=
    (contextualCongruence_le_iff S E (Fin n) θ).2 (by
      intro e he w
      change (e.2.1.subst w).eval A.algebra a = (e.2.2.subst w).eval A.algebra a
      rw [Term.eval_subst, Term.eval_subst]
      exact A.satisfies e he _)
  exact hθ h

/-- Evaluate a class of terms in an equational algebra. -/
def evalClass (A : EquationalSetAlgebra.{s, v} S E) (a : Fin n → A.Carrier) :
    ContextualTerms S E (Fin n) → A.Carrier :=
  Quotient.lift (Term.eval A.algebra a)
    (fun _ _ h => eval_eq_of_contextualCongruence A a h)

/-- Evaluate each component of an arrow. -/
def evalTuple (A : EquationalSetAlgebra.{s, v} S E)
    (p : (ℒ).Hom n m) (a : Fin n → A.Carrier) : Fin m → A.Carrier :=
  fun i => evalClass A a (p i)

@[simp] theorem evalTuple_ofTerms (A : EquationalSetAlgebra.{s, v} S E)
    (p : Fin m → Term S (Fin n)) (a : Fin n → A.Carrier) :
    evalTuple A (PresentedLawvereTheory.ofTerms p) a =
      fun i => (p i).eval A.algebra a := rfl

@[simp] theorem evalTuple_pure (A : EquationalSetAlgebra.{s, v} S E)
    (p : Fin m → Fin n) (a : Fin n → A.Carrier) :
    evalTuple A ((ℒ).pure p) a = a ∘ p := rfl

theorem evalTuple_comp (A : EquationalSetAlgebra.{s, v} S E)
    (p : (ℒ).Hom n m) (q : (ℒ).Hom m k) (a : Fin n → A.Carrier) :
    evalTuple A ((ℒ).comp p q) a = evalTuple A q (evalTuple A p a) := by
  obtain ⟨p, rfl⟩ := PresentedLawvereTheory.ofTerms_surjective p
  obtain ⟨q, rfl⟩ := PresentedLawvereTheory.ofTerms_surjective q
  change evalTuple A (PresentedLawvereTheory.comp
    (PresentedLawvereTheory.ofTerms p) (PresentedLawvereTheory.ofTerms q)) a = _
  rw [PresentedLawvereTheory.comp_ofTerms]
  exact funext fun i => Term.eval_subst A.algebra a p (q i)

/-- The functor of term evaluation on the chosen finite powers of the carrier. -/
noncomputable def evalFunctor (A : EquationalSetAlgebra.{s, v} S E) : (ℒ).Obj ⥤ Type v where
  obj X := ChosenPower A.Carrier X.arity
  map {X Y} p := ↾fun a => chosenPowerEquiv A.Carrier Y.arity
    (evalTuple A p ((chosenPowerEquiv A.Carrier X.arity).symm a))
  map_id X := by
    ext a
    change chosenPowerEquiv A.Carrier X.arity
      (evalTuple A ((ℒ).pure id) ((chosenPowerEquiv A.Carrier X.arity).symm a)) = a
    rw [evalTuple_pure]
    exact (chosenPowerEquiv A.Carrier X.arity).apply_symm_apply a
  map_comp {X Y Z} p q := by
    ext a
    change chosenPowerEquiv A.Carrier Z.arity
      (evalTuple A ((ℒ).comp p q) ((chosenPowerEquiv A.Carrier X.arity).symm a)) =
      chosenPowerEquiv A.Carrier Z.arity (evalTuple A q
        ((chosenPowerEquiv A.Carrier Y.arity).symm (chosenPowerEquiv A.Carrier Y.arity
          (evalTuple A p ((chosenPowerEquiv A.Carrier X.arity).symm a)))))
    rw [Equiv.symm_apply_apply, evalTuple_comp]

theorem evalFunctor_map (A : EquationalSetAlgebra.{s, v} S E) (p : (ℒ).Hom n m)
    (a : Fin n → A.Carrier) :
    (evalFunctor A).map (show (ℒ).obj n ⟶ (ℒ).obj m from p) (chosenPowerEquiv A.Carrier n a) =
      chosenPowerEquiv A.Carrier m (evalTuple A p a) := by
  change chosenPowerEquiv A.Carrier m
    (evalTuple A p ((chosenPowerEquiv A.Carrier n).symm (chosenPowerEquiv A.Carrier n a))) = _
  rw [Equiv.symm_apply_apply]

private theorem evalFunctor_pure (A : EquationalSetAlgebra.{s, v} S E)
    (f : Fin m → Fin n) (b : ChosenPower A.Carrier n) :
    (chosenPowerEquiv A.Carrier m).symm
      ((evalFunctor A).map (show (ℒ).obj n ⟶ (ℒ).obj m from (ℒ).pure f) b) =
      (chosenPowerEquiv A.Carrier n).symm b ∘ f :=
  (chosenPowerEquiv A.Carrier m).symm_apply_apply _

set_option backward.isDefEq.respectTransparency false in
/-- Finite products of arbitrary arities are preserved by flattening their tuples. -/
private noncomputable def evalFunctorSumIsLimit (A : EquationalSetAlgebra.{s, v} S E)
    {I : Type} (a : I → (ℒ).Obj) {p : Nat} (e : (Σ i, Fin (a i).arity) ≃ Fin p) :
    IsLimit ((evalFunctor A).mapCone ((ℒ).toLawvereTheoryData.sumFan a e)) := by
  let t := (ℒ).toLawvereTheoryData.sumFan a e
  refine (isLimitMapFanEquiv (evalFunctor A) t).symm ?_
  refine Fan.IsLimit.mk _ (fun c => ↾fun x => chosenPowerEquiv A.Carrier p fun j =>
    (chosenPowerEquiv A.Carrier (a (e.symm j).1).arity).symm
      (c.proj (e.symm j).1 x) (e.symm j).2) ?_ ?_
  · intro c i
    ext x
    apply (chosenPowerEquiv A.Carrier (a i).arity).symm.injective
    funext j
    change (chosenPowerEquiv A.Carrier (a i).arity).symm
      ((evalFunctor A).map (show (ℒ).obj p ⟶ a i from (ℒ).pure (fun k => e ⟨i, k⟩)) _) j = _
    rw [evalFunctor_pure]
    change (chosenPowerEquiv A.Carrier p).symm (chosenPowerEquiv A.Carrier p (fun k =>
      (chosenPowerEquiv A.Carrier (a (e.symm k).1).arity).symm
        (c.proj (e.symm k).1 x) (e.symm k).2)) (e ⟨i, j⟩) = _
    rw [Equiv.symm_apply_apply, e.symm_apply_apply]
    rfl
  · intro c f hf
    ext x
    apply (chosenPowerEquiv A.Carrier p).symm.injective
    funext k
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
    have hi := types_congr_hom (hf i) x
    change (evalFunctor A).map (show (ℒ).obj p ⟶ a i from (ℒ).pure (fun k => e ⟨i, k⟩)) (f x) =
      c.proj i x at hi
    change (chosenPowerEquiv A.Carrier p).symm (f x) (e ⟨i, j⟩) =
      (chosenPowerEquiv A.Carrier p).symm (chosenPowerEquiv A.Carrier p (fun k =>
        (chosenPowerEquiv A.Carrier (a (e.symm k).1).arity).symm
          (c.proj (e.symm k).1 x) (e.symm k).2)) (e ⟨i, j⟩)
    rw [Equiv.symm_apply_apply, e.symm_apply_apply, ← hi, evalFunctor_pure]
    rfl

instance evalFunctor_preservesFiniteProducts (A : EquationalSetAlgebra.{s, v} S E) :
    PreservesFiniteProducts (evalFunctor A) := by
  refine ⟨fun r => ⟨?_⟩⟩
  intro F
  let a := F.obj ∘ Discrete.mk
  let e := Fintype.equivFin (Σ i : Fin r, Fin (a i).arity)
  have : PreservesLimit (Discrete.functor a) (evalFunctor A) :=
    preservesLimit_of_preserves_limit_cone ((ℒ).sumFanIsLimit a e) (evalFunctorSumIsLimit A a e)
  exact preservesLimit_of_iso_diagram (evalFunctor A) (Discrete.natIsoFunctor (F := F)).symm

/-- A Set-algebra, viewed as a product-preserving model of its presented theory. -/
noncomputable def evalModel (A : EquationalSetAlgebra.{s, v} S E) : (ℒ).Model.{s, v} :=
  ⟨evalFunctor A, inferInstanceAs (PreservesFiniteProducts (evalFunctor A))⟩

@[simp] theorem evalModel_coordinates (A : EquationalSetAlgebra.{s, v} S E)
    (b : ChosenPower A.Carrier n) :
    (evalModel A).coordinates n b = (chosenPowerEquiv A.Carrier n).symm b := rfl

set_option backward.isDefEq.respectTransparency false in
theorem interpret_evalModel (A : EquationalSetAlgebra.{s, v} S E)
    (f : (ℒ).Hom n 1) (a : Fin n → A.Carrier) :
    (evalModel A).interpret f a = evalTuple A f a 0 := by
  have ha : (evalModel A).coordinates n (chosenPowerEquiv A.Carrier n a) = a :=
    (chosenPowerEquiv A.Carrier n).symm_apply_apply a
  calc
    (evalModel A).interpret f a =
        (evalModel A).interpret f ((evalModel A).coordinates n (chosenPowerEquiv A.Carrier n a)) :=
      congrArg ((evalModel A).interpret f) ha.symm
    _ = evalTuple A f a 0 :=
      ((evalModel A).interpret_coordinates f (chosenPowerEquiv A.Carrier n a)).trans
        (evalFunctor_map A f a)

private theorem map_evalTuple {A B : EquationalSetAlgebra.{s, v} S E}
    (f : A ⟶ B) (p : (ℒ).Hom n m) (a : Fin n → A.Carrier) :
    (fun i => f (evalTuple A p a i)) = evalTuple B p (f ∘ a) := by
  obtain ⟨p, rfl⟩ := PresentedLawvereTheory.ofTerms_surjective p
  exact funext fun i => Hom.map_eval f a (p i)

set_option backward.isDefEq.respectTransparency false in
private theorem preserves_evalModel {A B : EquationalSetAlgebra.{s, v} S E} (f : A ⟶ B) :
    LawvereTheory.Model.PreservesOperations (evalModel A) (evalModel B) f := by
  intro n p a
  rw [interpret_evalModel, interpret_evalModel]
  exact congrFun (map_evalTuple f p a) 0

/-- An algebra homomorphism acts in each coordinate by the same carrier function. -/
noncomputable def evalModelHom {A B : EquationalSetAlgebra.{s, v} S E} (f : A ⟶ B) :
    evalModel A ⟶ evalModel B :=
  LawvereTheory.Model.homOfPreservesOperations f (preserves_evalModel f)

@[simp] theorem evalModelHom_app_one {A B : EquationalSetAlgebra.{s, v} S E} (f : A ⟶ B) :
    (evalModelHom f).hom.app ((ℒ).obj 1) = (↾(f : A.Carrier → B.Carrier)) :=
  LawvereTheory.Model.homOfPreservesOperations_app_one
    (M := evalModel A) (N := evalModel B) f (preserves_evalModel f)

/-- The comparison functor from equational algebras to functor models. -/
noncomputable def toModels (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    EquationalSetAlgebra.{s, v} S E ⥤ (presentedTheory S E).Model.{s, v} where
  obj := evalModel
  map := evalModelHom
  map_id A := LawvereTheory.Model.hom_ext (evalModelHom_app_one (𝟙 A))
  map_comp f g := by
    apply LawvereTheory.Model.hom_ext
    simp only [evalModelHom_app_one, CategoryTheory.ObjectProperty.FullSubcategory.comp_hom,
      NatTrans.comp_app]
    rfl

/-- Interpret each basic symbol using the corresponding arrow into arity one. -/
noncomputable def modelAlgebra (M : (ℒ).Model.{s, v}) : Algebra S M.Carrier where
  op σ := M.interpret (PresentedLawvereTheory.basicOperation S E σ)

private abbrev termArrow (t : Term S (Fin n)) : (ℒ).Hom n 1 :=
  PresentedLawvereTheory.ofTerms (fun _ => t)

set_option backward.isDefEq.respectTransparency false in
/-- The recovered term interpretation agrees with the corresponding arrow. -/
theorem eval_modelAlgebra (M : (ℒ).Model.{s, v}) (t : Term S (Fin n))
    (a : Fin n → M.Carrier) :
    t.eval (modelAlgebra M) a = M.interpret (termArrow (E := E) t) a := by
  induction t with
  | var i => exact (M.interpret_projection i a).symm
  | app σ ts ih =>
      let p : (ℒ).Hom n (S.arity σ) := PresentedLawvereTheory.ofTerms ts
      have happ : (ℒ).comp p (PresentedLawvereTheory.basicOperation S E σ) =
          termArrow (Term.app σ ts) :=
        PresentedLawvereTheory.comp_ofTerms ts (fun _ : Fin 1 => Term.app σ Term.var)
      rw [Term.eval_app, ← happ, M.interpret_comp]
      change M.interpret (PresentedLawvereTheory.basicOperation S E σ)
        (fun i => (ts i).eval (modelAlgebra M) a) = _
      congr 1
      funext i
      rw [ih i]
      congr 1
      exact (PresentedLawvereTheory.comp_projection p i).symm

theorem modelAlgebra_satisfies (M : (ℒ).Model.{s, v}) : (modelAlgebra M).SatisfiesIdentities E := by
  intro e he a
  rw [eval_modelAlgebra, eval_modelAlgebra]
  have heq : termArrow (E := E) e.2.1 = termArrow (E := E) e.2.2 :=
    funext fun _ => Quotient.sound (contextualCongruence_of_mem S E e he)
  rw [heq]

/-- A theory model gives an equational algebra on its value at arity one. -/
noncomputable def recoverAlgebra (M : (ℒ).Model.{s, v}) : EquationalSetAlgebra.{s, v} S E :=
  EquationalSetAlgebra.ofAlgebra (modelAlgebra M) (modelAlgebra_satisfies M)

/-- A model morphism preserves each basic operation by naturality. -/
noncomputable def recoverHom {M N : (ℒ).Model.{s, v}} (f : M ⟶ N) :
    recoverAlgebra M ⟶ recoverAlgebra N :=
  { toFun := fun x => f.hom.app ((ℒ).obj 1) x
    map_op' := fun σ a => LawvereTheory.Model.preservesOperations_of_hom f
      (S.arity σ) (PresentedLawvereTheory.basicOperation S E σ) a }

/-- The comparison functor from theory models to equational algebras. -/
noncomputable def toAlgebras (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    (presentedTheory S E).Model.{s, v} ⥤ EquationalSetAlgebra.{s, v} S E where
  obj := recoverAlgebra
  map := recoverHom
  map_id _ := Hom.ext fun _ => rfl
  map_comp _ _ := Hom.ext fun _ => rfl

private theorem recover_evalModel_op (A : EquationalSetAlgebra.{s, v} S E)
    (σ : S.Symbol) (a : Fin (S.arity σ) → A.Carrier) :
    (recoverAlgebra (evalModel A)).algebra.op σ a = A.algebra.op σ a :=
  interpret_evalModel A (PresentedLawvereTheory.basicOperation S E σ) a

/-- The algebra round trip has the identity as its carrier map in both directions. -/
private noncomputable def algebraUnit (A : EquationalSetAlgebra.{s, v} S E) :
    A ≅ (toModels S E ⋙ toAlgebras S E).obj A where
  hom := { toFun := id, map_op' := fun σ a => (recover_evalModel_op A σ a).symm }
  inv := { toFun := id, map_op' := recover_evalModel_op A }
  hom_inv_id := Hom.ext fun _ => rfl
  inv_hom_id := Hom.ext fun _ => rfl

set_option backward.isDefEq.respectTransparency false in
private noncomputable def unitIso (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    𝟭 (EquationalSetAlgebra.{s, v} S E) ≅ toModels S E ⋙ toAlgebras S E :=
  NatIso.ofComponents algebraUnit (by
    intro A B f
    apply Hom.ext
    intro x
    change f x = (evalModelHom f).hom.app ((presentedTheory S E).obj 1) x
    rw [evalModelHom_app_one]
    rfl)

private theorem interpret_recoverAlgebra (M : (ℒ).Model.{s, v})
    (p : (ℒ).Hom n 1) (a : Fin n → M.Carrier) :
    (evalModel (recoverAlgebra M)).interpret p a = M.interpret p a := by
  obtain ⟨q, rfl⟩ := PresentedLawvereTheory.ofTerms_surjective p
  have hq : q = fun _ => q 0 := funext fun i => congrArg q (Subsingleton.elim i 0)
  rw [hq]
  exact (interpret_evalModel (recoverAlgebra M) _ a).trans (eval_modelAlgebra M _ a)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def modelCounitHom (M : (ℒ).Model.{s, v}) :
    evalModel (recoverAlgebra M) ⟶ M :=
  LawvereTheory.Model.homOfPreservesOperations id
    (fun _ p a => interpret_recoverAlgebra M p a)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def modelCounitInv (M : (ℒ).Model.{s, v}) :
    M ⟶ evalModel (recoverAlgebra M) :=
  LawvereTheory.Model.homOfPreservesOperations id
    (fun _ p a => (interpret_recoverAlgebra M p a).symm)

@[simp] private theorem modelCounitHom_app_one (M : (ℒ).Model.{s, v}) :
    (modelCounitHom M).hom.app ((ℒ).obj 1) = 𝟙 M.Carrier :=
  LawvereTheory.Model.homOfPreservesOperations_app_one
    (M := evalModel (recoverAlgebra M)) (N := M) id _

@[simp] private theorem modelCounitInv_app_one (M : (ℒ).Model.{s, v}) :
    (modelCounitInv M).hom.app ((ℒ).obj 1) = 𝟙 M.Carrier :=
  LawvereTheory.Model.homOfPreservesOperations_app_one
    (M := M) (N := evalModel (recoverAlgebra M)) id _

set_option backward.isDefEq.respectTransparency false in
/-- The model round trip recovers the original functor via its power coordinates. -/
private noncomputable def modelCounit (M : (ℒ).Model.{s, v}) :
    (toAlgebras S E ⋙ toModels S E).obj M ≅ M where
  hom := modelCounitHom M
  inv := modelCounitInv M
  hom_inv_id := LawvereTheory.Model.hom_ext (by
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      modelCounitHom_app_one, modelCounitInv_app_one]
    rfl)
  inv_hom_id := LawvereTheory.Model.hom_ext (by
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      modelCounitHom_app_one, modelCounitInv_app_one]
    rfl)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def counitIso (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    toAlgebras S E ⋙ toModels S E ≅ 𝟭 ((presentedTheory S E).Model.{s, v}) :=
  NatIso.ofComponents modelCounit (by
    intro M N f
    apply LawvereTheory.Model.hom_ext
    change (evalModelHom (recoverHom f) ≫ modelCounitHom N).hom.app ((presentedTheory S E).obj 1) =
      (modelCounitHom M ≫ f).hom.app ((presentedTheory S E).obj 1)
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, evalModelHom_app_one,
      modelCounitHom_app_one]
    rfl)

/-- The equivalence of equational algebras and product-preserving functor models. -/
noncomputable def equivalence (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    EquationalSetAlgebra.{s, v} S E ≌ (presentedTheory S E).Model.{s, v} :=
  CategoryTheory.Equivalence.mk (toModels S E) (toAlgebras S E) (unitIso S E) (counitIso S E)

set_option backward.isDefEq.respectTransparency false in
/-- The equivalence lies over the category of sets, with the identity on every carrier. -/
noncomputable def equivalenceOverSet (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    (equivalence.{s, v} S E).functor ⋙ (presentedTheory S E).underlying ≅
      EquationalSetAlgebra.forget S E :=
  NatIso.ofComponents (fun A => Iso.refl A.Carrier) (by
    intro A B f
    change (evalModelHom f).hom.app ((presentedTheory S E).obj 1) ≫ 𝟙 B.Carrier =
      𝟙 A.Carrier ≫ TypeCat.ofHom (f : A.Carrier → B.Carrier)
    exact (Category.comp_id _).trans
      ((evalModelHom_app_one f).trans (Category.id_comp _).symm))

/-- An empty type is the carrier of a model exactly when there are no closed operations. -/
theorem emptyModel_iff (X : Type v) [IsEmpty X] :
    (∃ M : (ℒ).Model.{s, v}, M.Carrier = X) ↔ IsEmpty ((ℒ).Hom 0 1) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨fun p => isEmptyElim (cast hM (M.interpret p Fin.elim0))⟩
  · intro h
    have positive (σ : S.Symbol) : 0 < S.arity σ :=
      Nat.pos_of_ne_zero fun hσ => by
        obtain ⟨p⟩ := (PresentedLawvereTheory.zeroToOne_nonempty_iff S E).2 ⟨σ, hσ⟩
        exact h.false p
    obtain ⟨A, hA⟩ := (EquationalSetAlgebra.emptyCarrier_iff E X).2 positive
    exact ⟨evalModel A, hA⟩

theorem model_equivalence : PresentedTheoryModelsSpec.ModelEquivalence.{s, v} := by
  intro S E
  refine ⟨presentedTheory S E, rfl, ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩,
    equivalence S E, equivalenceOverSet S E, fun _ _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro A n m p a
    exact evalFunctor_map A (PresentedLawvereTheory.ofTerms p) a
  · intro M n p x
    let M' : (presentedTheory S E).Model.{s, v} := M
    exact (eval_modelAlgebra M' p (M'.coordinates n x)).trans (M'.interpret_coordinates _ x)
  · exact emptyModel_iff (S := S) (E := E)

end UniversalAlgebra.PresentedTheoryModels
