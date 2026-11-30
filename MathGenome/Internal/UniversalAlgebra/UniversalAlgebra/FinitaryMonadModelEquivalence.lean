import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitaryMonadModelEquivalence
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.ReconstructFinitaryMonadAction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! The equivalence over sets between algebras of a finitary monad and models of its
finite Kleisli Lawvere theory. -/

universe u

open CategoryTheory CategoryTheory.Limits

namespace UniversalAlgebra.FinitaryMonadModelEquivalence

open FiniteKleisliLawvereTheory
open LawvereTheory (Model ofMonad)
open LawvereTheory.Model (chosenPowerEquiv ChosenPower)
open Specs.UniversalAlgebra.FinitaryMonadModelEquivalence (ComparisonExists IsComparison)

variable {T : Monad (Type u)}

/-- Evaluate a finite operation of the monad in an algebra on a tuple of elements. -/
def evaluate (A : T.Algebra) {n : Nat} (s : T.obj (Arity n)) (x : Fin n → A.A) : A.A :=
  A.a (T.map (componentsEquiv x) s)

theorem evaluate_projection (A : T.Algebra) {n : Nat} (i : Fin n) (x : Fin n → A.A) :
    evaluate A (T.η.app (Arity n) (ULift.up i)) x = x i := by
  have hη := types_congr_hom (T.η.naturality (componentsEquiv x)) (ULift.up i) |>.symm
  change T.map (componentsEquiv x) (T.η.app (Arity n) (ULift.up i)) =
    T.η.app A.A (x i) at hη
  change A.a (T.map (componentsEquiv x) (T.η.app (Arity n) (ULift.up i))) = x i
  rw [hη]
  exact types_congr_hom A.unit (x i)

theorem evaluate_substitution (A : T.Algebra) {n m : Nat}
    (t : Fin m → T.obj (Arity n)) (s : T.obj (Arity m)) (x : Fin n → A.A) :
    evaluate A (T.μ.app (Arity n) (T.map (componentsEquiv t) s)) x =
      evaluate A s (fun i => evaluate A (t i) x) := by
  let j : Arity n ⟶ A.A := componentsEquiv x
  let b : Arity m ⟶ T.obj (Arity n) := componentsEquiv t
  change A.a (T.map j (T.μ.app (Arity n) (T.map b s))) =
    A.a (T.map (b ≫ T.map j ≫ A.a) s)
  rw [show T.map j (T.μ.app (Arity n) (T.map b s)) =
      T.μ.app A.A (T.map (T.map j) (T.map b s)) from
    (types_congr_hom (T.μ.naturality j) (T.map b s)).symm]
  rw [show A.a (T.μ.app A.A (T.map (T.map j) (T.map b s))) =
      A.a (T.map A.a (T.map (T.map j) (T.map b s))) from
    types_congr_hom A.assoc _]
  rw [T.toFunctor.map_comp, T.toFunctor.map_comp]
  rfl

theorem preserves_operations {A B : T.Algebra} (f : A ⟶ B) {n : Nat}
    (s : T.obj (Arity n)) (x : Fin n → A.A) :
    f.f (evaluate A s x) = evaluate B s (fun i => f.f (x i)) := by
  let j : Arity n ⟶ A.A := componentsEquiv x
  change f.f (A.a (T.map j s)) = B.a (T.map (j ≫ f.f) s)
  rw [T.toFunctor.map_comp]
  exact (types_congr_hom f.h (T.map j s)).symm

/-- The arrow action on the chosen powers of the underlying set of an algebra. -/
def powerFunctor (A : T.Algebra) : (ofMonad T).Obj ⥤ Type u where
  obj X := ChosenPower A.A X.arity
  map {X Y} f := ↾fun x =>
    chosenPowerEquiv A.A Y.arity (fun i =>
      evaluate A (f i) ((chosenPowerEquiv A.A X.arity).symm x))
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    change chosenPowerEquiv A.A X.arity (fun i =>
      evaluate A (T.η.app (Arity X.arity) (ULift.up i))
        ((chosenPowerEquiv A.A X.arity).symm x)) = x
    simp only [evaluate_projection, Equiv.apply_symm_apply]
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    let eX := chosenPowerEquiv A.A X.arity
    let eY := chosenPowerEquiv A.A Y.arity
    let eZ := chosenPowerEquiv A.A Z.arity
    change eZ (fun i => evaluate A ((ofMonad T).comp f g i) (eX.symm x)) =
      eZ (fun i => evaluate A (g i) (eY.symm (eY (fun j => evaluate A (f j) (eX.symm x)))))
    simp only [Equiv.symm_apply_apply]
    apply congrArg (fun a => eZ a)
    funext i
    rw [FiniteKleisliLawvereTheory.comp_apply]
    exact evaluate_substitution A f (g i) (eX.symm x)

theorem powerFunctor_map_pure (A : T.Algebra) {n m : Nat} (p : Fin m → Fin n)
    (x : ChosenPower A.A n) :
    (powerFunctor A).map (X := (ofMonad T).obj n) (Y := (ofMonad T).obj m) ((ofMonad T).pure p) x =
      chosenPowerEquiv A.A m (fun i => (chosenPowerEquiv A.A n).symm x (p i)) := by
  change chosenPowerEquiv A.A m (fun i =>
    evaluate A (T.η.app (Arity n) (ULift.up (p i))) ((chosenPowerEquiv A.A n).symm x)) = _
  simp only [evaluate_projection]

private noncomputable def mapSumFanIsLimit (A : T.Algebra) {I : Type}
    (a : I → (ofMonad T).Obj) {p : Nat} (e : (Σ i, Fin (a i).arity) ≃ Fin p) :
    IsLimit ((powerFunctor A).mapCone ((ofMonad T).toLawvereTheoryData.sumFan a e)) := by
  let F := powerFunctor A
  let g (i : I) : (ofMonad T).obj p ⟶ a i := (ofMonad T).pure (fun j => e ⟨i, j⟩)
  change IsLimit (F.mapCone (Fan.mk ((ofMonad T).obj p) g))
  refine (isLimitMapConeFanMkEquiv F a g).symm ?_
  let E := chosenPowerEquiv A.A p
  let E' (i : I) := chosenPowerEquiv A.A (a i).arity
  let S := Fan.mk (F.obj ((ofMonad T).obj p)) (fun i => F.map (g i))
  have hg (i : I) (x : ChosenPower A.A p) :
      F.map (g i) x = E' i (fun j => E.symm x (e ⟨i, j⟩)) :=
    powerFunctor_map_pure A _ x
  refine Fan.IsLimit.mk S (fun s => ↾fun x =>
    E (fun k => (E' (e.symm k).1).symm (s.proj (e.symm k).1 x) (e.symm k).2)) ?_ ?_
  · intro s i
    apply ConcreteCategory.hom_ext
    intro x
    change F.map (g i) (E (fun k =>
      (E' (e.symm k).1).symm (s.proj (e.symm k).1 x) (e.symm k).2)) = s.proj i x
    rw [hg, Equiv.symm_apply_apply, ← (E' i).apply_symm_apply (s.proj i x)]
    congr 1
    funext j
    rw [e.symm_apply_apply]
  · intro s f hf
    apply ConcreteCategory.hom_ext
    intro x
    apply E.symm.injective
    change E.symm (f x) = E.symm (E (fun k =>
      (E' (e.symm k).1).symm (s.proj (e.symm k).1 x) (e.symm k).2))
    rw [Equiv.symm_apply_apply]
    funext k
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
    have h : F.map (g i) (f x) = s.proj i x := types_congr_hom (hf i) x
    rw [e.symm_apply_apply]
    have hi := congrArg (fun y => (E' i).symm y j) ((hg i (f x)).symm.trans h)
    simpa only [Equiv.symm_apply_apply] using hi

theorem powerFunctor_preservesFiniteProducts (A : T.Algebra) :
    PreservesFiniteProducts (powerFunctor A) := by
  refine ⟨fun r => ⟨?_⟩⟩
  intro K
  let a := K.obj ∘ Discrete.mk
  let e := Fintype.equivFin (Σ i : Fin r, Fin (a i).arity)
  have : PreservesLimit (Discrete.functor a) (powerFunctor A) :=
    preservesLimit_of_preserves_limit_cone ((ofMonad T).sumFanIsLimit a e) (mapSumFanIsLimit A a e)
  exact preservesLimit_of_iso_diagram (powerFunctor A) (Discrete.natIsoFunctor (F := K)).symm

/-- The product-preserving model obtained by interpreting each finite operation. -/
noncomputable def modelOfAlgebra (A : T.Algebra) : Model.{u, u} (ofMonad T) :=
  ⟨powerFunctor A, powerFunctor_preservesFiniteProducts A⟩

theorem modelOfAlgebra_coordinates (A : T.Algebra) (n : Nat)
    (x : ChosenPower A.A n) :
    (modelOfAlgebra A).coordinates n x = (chosenPowerEquiv A.A n).symm x := by
  funext i
  exact powerFunctor_map_pure A (fun _ : Fin 1 => i) x

theorem modelOfAlgebra_map_operation (A : T.Algebra) {n : Nat} (s : T.obj (Arity n))
    (x : ChosenPower A.A n) :
    (modelOfAlgebra A).obj.map (X := (ofMonad T).obj n) (Y := (ofMonad T).obj 1)
      ((operationEquiv T n).symm s) x = evaluate A s ((chosenPowerEquiv A.A n).symm x) :=
  rfl

/-- In projection coordinates, the interpretation is the original algebra evaluation. -/
theorem modelOfAlgebra_interpret (A : T.Algebra) {n : Nat} (s : T.obj (Arity n))
    (x : Fin n → A.A) :
    (modelOfAlgebra A).interpret ((operationEquiv T n).symm s) x = evaluate A s x := by
  let M := modelOfAlgebra A
  let y := (M.coordinateEquiv n).symm x
  have hy : M.coordinates n y = x := M.coordinates_coordinateEquiv_symm n x
  exact (congrArg (M.interpret ((operationEquiv T n).symm s)) hy.symm).trans
    ((M.interpret_coordinates ((operationEquiv T n).symm s) y).trans
      ((modelOfAlgebra_map_operation A s y).trans
        (congrArg (evaluate A s) ((modelOfAlgebra_coordinates A n y).symm.trans hy))))

private def mapPowerFunctor {A B : T.Algebra} (f : A ⟶ B) : powerFunctor A ⟶ powerFunctor B where
  app X := ↾fun x => chosenPowerEquiv B.A X.arity (fun i =>
    f.f ((chosenPowerEquiv A.A X.arity).symm x i))
  naturality X Y g := by
    apply ConcreteCategory.hom_ext
    intro x
    let a := (chosenPowerEquiv A.A X.arity).symm x
    let eA := chosenPowerEquiv A.A Y.arity
    let eB := chosenPowerEquiv B.A Y.arity
    let eX := chosenPowerEquiv B.A X.arity
    change eB (fun i => f.f (eA.symm (eA (fun j => evaluate A (g j) a)) i)) =
      eB (fun i => evaluate B (g i) (eX.symm (eX (fun j => f.f (a j)))))
    simp only [Equiv.symm_apply_apply, preserves_operations]

/-- The comparison functor from algebras to models of the finite theory. -/
noncomputable def toModel (T : Monad (Type u)) : T.Algebra ⥤ Model.{u, u} (ofMonad T) where
  obj := modelOfAlgebra
  map f := ObjectProperty.homMk (mapPowerFunctor f)
  map_id A := by
    apply LawvereTheory.Model.hom_ext
    rfl
  map_comp f g := by
    apply LawvereTheory.Model.hom_ext
    rfl

/-- Passing from algebras to models preserves the carrier functor strictly. -/
theorem toModel_underlying (T : Monad (Type u)) :
    toModel T ⋙ (ofMonad T).underlying = T.forget :=
  rfl

section Reconstruction

open ReconstructFinitaryMonadAction (reconstruct reconstructMap action action_apply action_unique)

variable [PreservesFilteredColimits T.toFunctor]

/-- The reconstruction functor uses the carrier map at arity one. -/
noncomputable def toAlgebra (T : Monad (Type u)) [PreservesFilteredColimits T.toFunctor] :
    Model.{u, u} (ofMonad T) ⥤ T.Algebra where
  obj := reconstruct
  map := reconstructMap
  map_id _ := Monad.Algebra.Hom.ext rfl
  map_comp _ _ := Monad.Algebra.Hom.ext rfl

/-- Reconstruction preserves the carrier functor strictly. -/
theorem toAlgebra_underlying (T : Monad (Type u)) [PreservesFilteredColimits T.toFunctor] :
    toAlgebra T ⋙ T.forget = (ofMonad T).underlying :=
  rfl

theorem reconstruct_model_action (A : T.Algebra) :
    (reconstruct (modelOfAlgebra A)).a = A.a := by
  refine (action_unique (modelOfAlgebra A) A.a ?_).symm
  intro n s x
  change evaluate A s ((modelOfAlgebra A).coordinates n x) =
    (modelOfAlgebra A).obj.map (X := (ofMonad T).obj n) (Y := (ofMonad T).obj 1)
      ((operationEquiv T n).symm s) x
  exact (congrArg (evaluate A s) (modelOfAlgebra_coordinates A n x)).trans
    (modelOfAlgebra_map_operation A s x).symm

omit [PreservesFilteredColimits T.toFunctor] in
private theorem algebra_ext {A B : T.Algebra} (h : A.A = B.A) (ha : HEq A.a B.a) :
    A = B := by
  cases A
  cases B
  dsimp only at h ha
  cases h
  cases eq_of_heq ha
  rfl

theorem reconstruct_model (A : T.Algebra) : reconstruct (modelOfAlgebra A) = A :=
  algebra_ext rfl (heq_of_eq (reconstruct_model_action A))

/-- Reconstructing a model of an algebra recovers its action on the identical carrier. -/
noncomputable def algebraIso (A : T.Algebra) : A ≅ reconstruct (modelOfAlgebra A) :=
  Monad.Algebra.isoMk (Iso.refl A.A) (by
    change T.map (𝟙 A.A) ≫ (reconstruct (modelOfAlgebra A)).a = A.a ≫ 𝟙 A.A
    exact (congrArg (fun a : T.obj A.A ⟶ A.A => T.map (𝟙 A.A) ≫ a)
      (reconstruct_model_action A)).trans (by
        rw [T.toFunctor.map_id, Category.id_comp, Category.comp_id]))

/-- The canonical coordinate isomorphism from a model to the model of its algebra. -/
noncomputable def modelIso (M : Model.{u, u} (ofMonad T)) : M ≅ modelOfAlgebra (reconstruct M) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun X => (M.chosenCoordinateEquiv X).toIso) (by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro x
    let e := chosenPowerEquiv M.Carrier Y.arity
    let j := componentsEquiv (M.coordinates X.arity x)
    change e (M.coordinates Y.arity (M.obj.map f x)) =
      e (fun i => evaluate (reconstruct M) (f i)
        ((chosenPowerEquiv M.Carrier X.arity).symm
          (chosenPowerEquiv M.Carrier X.arity (M.coordinates X.arity x))))
    simp only [Equiv.symm_apply_apply]
    apply congrArg (fun a => e a)
    funext i
    have hf : (ofMonad T).comp f ((ofMonad T).π i) =
        (operationEquiv T X.arity).symm (f i) := by
      change (ofMonad T).comp f ((ofMonad T).pure (fun _ : Fin 1 => i)) = _
      rw [comp_pure]
      rfl
    rw [M.coordinates_map, hf]
    change M.interpret ((operationEquiv T X.arity).symm (f i)) (M.coordinates X.arity x) =
      action M (T.map j (f i))
    rw [action_apply]
    exact (congrArg (M.interpret ((operationEquiv T X.arity).symm (f i)))
      (componentsEquiv.symm_apply_apply (M.coordinates X.arity x))).symm))

private theorem modelIso_inv_one (M : Model.{u, u} (ofMonad T)) :
    (modelIso M).inv.hom.app ((ofMonad T).obj 1) = 𝟙 M.Carrier := by
  apply ConcreteCategory.hom_ext
  intro x
  apply (M.chosenCoordinateEquiv ((ofMonad T).obj 1)).injective
  exact ((M.chosenCoordinateEquiv ((ofMonad T).obj 1)).apply_symm_apply x).trans
    (M.chosenCoordinateEquiv_one x).symm

/-- The two functors, with unit and counit given by the identity on carriers and the
canonical power coordinates. -/
noncomputable def equivalence (T : Monad (Type u)) [PreservesFilteredColimits T.toFunctor] :
    T.Algebra ≌ Model.{u, u} (ofMonad T) where
  functor := toModel T
  inverse := toAlgebra T
  unitIso := NatIso.ofComponents algebraIso (by
    intro A B f
    apply Monad.Algebra.Hom.ext
    change f.f ≫ 𝟙 B.A = 𝟙 A.A ≫ f.f
    simp)
  counitIso := NatIso.ofComponents (fun M => (modelIso M).symm) (by
    intro M N f
    apply LawvereTheory.Model.hom_ext
    change f.hom.app ((ofMonad T).obj 1) ≫ (modelIso N).inv.hom.app ((ofMonad T).obj 1) =
      (modelIso M).inv.hom.app ((ofMonad T).obj 1) ≫ f.hom.app ((ofMonad T).obj 1)
    rw [modelIso_inv_one, modelIso_inv_one]
    rfl)
  functor_unitIso_comp A := by
    apply LawvereTheory.Model.hom_ext
    change (𝟙 A.A) ≫ (modelIso (modelOfAlgebra A)).inv.hom.app ((ofMonad T).obj 1) = 𝟙 A.A
    rw [modelIso_inv_one]
    rfl

theorem comparison (T : Monad (Type u)) [PreservesFilteredColimits T.toFunctor] :
    IsComparison (equivalence T) where
  forward_overSet := toModel_underlying T
  inverse_overSet := toAlgebra_underlying T
  powers _ _ := rfl
  arrows := fun _ {_ _} _ => HEq.rfl
  morphisms := fun {_ _} _ _ => HEq.rfl
  reconstructed_action M :=
    ⟨action M, ReconstructFinitaryMonadAction.action_evaluates M, HEq.rfl⟩
  algebra_round_trip := reconstruct_model
  model_round_trip _ _ := HEq.rfl

end Reconstruction

theorem comparison_exists : ComparisonExists.{u} :=
  fun T _ => ⟨equivalence T, comparison T⟩

end UniversalAlgebra.FinitaryMonadModelEquivalence
