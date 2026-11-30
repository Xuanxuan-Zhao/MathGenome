import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.LawvereTheory
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.LawvereModelCoordinates

/-! Power coordinates for set-valued models of a Lawvere theory. -/

universe u v

open CategoryTheory CategoryTheory.Limits

namespace UniversalAlgebra.LawvereTheory.Model

open Specs.UniversalAlgebra.LawvereModelCoordinates (Interprets Operations)

variable {L : LawvereTheory.{u}}

abbrev Carrier (M : Model.{u, v} L) := M.obj.obj (L.obj 1)

/-- Read the coordinates of an element by applying the model's projections. -/
def coordinates (M : Model.{u, v} L) (n : Nat) (x : M.obj.obj (L.obj n)) :
    Fin n → M.Carrier :=
  fun i => (M.obj.map (show L.obj n ⟶ L.obj 1 from L.π i)) x

/-- The chosen first power is the carrier itself. Other powers are tuple types. -/
abbrev ChosenPower := Specs.UniversalAlgebra.LawvereModelCoordinates.chosenPower

/-- The comparison with the chosen power evaluates at the single index at arity one. -/
abbrev chosenPowerEquiv := Specs.UniversalAlgebra.LawvereModelCoordinates.chosenPowerEquiv

theorem coordinates_bijective (M : Model.{u, v} L) (n : Nat) :
    Function.Bijective (M.coordinates n) := by
  let hM := L.modelPowerFanIsLimit M n
  let hA := LawvereTheory.setPowerLimit M.Carrier n
  let e := hM.conePointUniqueUpToIso hA
  have he : ∀ x, e.hom x = M.coordinates n x := by
    intro x
    funext i
    exact types_congr_hom (hM.conePointUniqueUpToIso_hom_comp hA ⟨i⟩) x
  exact (funext he : (fun x => e.toEquiv x) = M.coordinates n) ▸ e.toEquiv.bijective

/-- The projection comparison with the ordinary tuple power. -/
noncomputable def coordinateEquiv (M : Model.{u, v} L) (n : Nat) :
    M.obj.obj (L.obj n) ≃ (Fin n → M.Carrier) :=
  Equiv.ofBijective (M.coordinates n) (M.coordinates_bijective n)

@[simp] theorem coordinateEquiv_apply (M : Model.{u, v} L) (n : Nat)
    (x : M.obj.obj (L.obj n)) :
    M.coordinateEquiv n x = M.coordinates n x :=
  rfl

@[simp] theorem coordinates_coordinateEquiv_symm (M : Model.{u, v} L) (n : Nat)
    (a : Fin n → M.Carrier) :
    M.coordinates n ((M.coordinateEquiv n).symm a) = a :=
  (M.coordinateEquiv n).apply_symm_apply a

@[simp] theorem coordinateEquiv_symm_coordinates (M : Model.{u, v} L) (n : Nat)
    (x : M.obj.obj (L.obj n)) :
    (M.coordinateEquiv n).symm (M.coordinates n x) = x :=
  (M.coordinateEquiv n).symm_apply_apply x

private theorem projection_one (i : Fin 1) : L.π i = L.id 1 := by
  change L.pure (fun _ : Fin 1 => i) = _
  rw [← L.pure_id 1]
  congr
  funext j
  exact Subsingleton.elim i j

@[simp] theorem coordinates_one (M : Model.{u, v} L) (x : M.Carrier) (i : Fin 1) :
    M.coordinates 1 x i = x := by
  change (M.obj.map (show L.obj 1 ⟶ L.obj 1 from L.π i)) x = x
  have hi : (show L.obj 1 ⟶ L.obj 1 from L.π i) = 𝟙 (L.obj 1) := projection_one i
  rw [hi, M.obj.map_id]
  rfl

theorem first_and_zeroth_coordinates (M : Model.{u, v} L) :
    (∀ x : M.Carrier, chosenPowerEquiv M.Carrier 1 (M.coordinates 1 x) = x) ∧
    (∀ x : M.obj.obj (L.obj 0), M.coordinates 0 x = Fin.elim0) ∧
    (∃! _x : M.obj.obj (L.obj 0), True) := by
  refine ⟨fun x => ?_, fun x => funext fun i => i.elim0, ?_⟩
  · change M.coordinates 1 x default = x
    exact M.coordinates_one x default
  · obtain ⟨x, hx⟩ := (M.coordinates_bijective 0).surjective Fin.elim0
    exact ⟨x, trivial, fun y _ => (M.coordinates_bijective 0).injective
      ((funext fun i => i.elim0).trans hx.symm)⟩

/-- Interpret an arrow into arity one on ordinary tuples. -/
noncomputable def interpret (M : Model.{u, v} L) {n : Nat} (s : L.Operation n)
    (a : Fin n → M.Carrier) : M.Carrier :=
  (M.obj.map (show L.obj n ⟶ L.obj 1 from s)) ((M.coordinateEquiv n).symm a)

@[simp] theorem interpret_coordinates (M : Model.{u, v} L) {n : Nat}
    (s : L.Operation n) (x : M.obj.obj (L.obj n)) :
    M.interpret s (M.coordinates n x) = (M.obj.map (show L.obj n ⟶ L.obj 1 from s)) x := by
  simp [interpret]

theorem interprets (M : Model.{u, v} L) :
    Interprets M (fun _ s => M.interpret s) :=
  fun _ s x => M.interpret_coordinates s x

@[simp] theorem interpret_projection (M : Model.{u, v} L) {n : Nat} (i : Fin n)
    (a : Fin n → M.Carrier) : M.interpret (L.π i) a = a i :=
  congrFun (M.coordinates_coordinateEquiv_symm n a) i

theorem coordinates_map (M : Model.{u, v} L) {n m : Nat} (f : L.Hom n m)
    (x : M.obj.obj (L.obj n)) (i : Fin m) :
    M.coordinates m ((M.obj.map (show L.obj n ⟶ L.obj m from f)) x) i =
      M.interpret (L.comp f (L.π i)) (M.coordinates n x) := by
  rw [interpret_coordinates]
  let p : L.obj m ⟶ L.obj 1 := L.π i
  let g : L.obj n ⟶ L.obj m := f
  exact (types_congr_hom (M.obj.map_comp g p) x).symm

/-- The action of an arrow transported to ordinary tuples. -/
noncomputable def mapTuples (M : Model.{u, v} L) {n m : Nat} (f : L.Hom n m)
    (a : Fin n → M.Carrier) : Fin m → M.Carrier :=
  M.coordinates m ((M.obj.map (show L.obj n ⟶ L.obj m from f)) ((M.coordinateEquiv n).symm a))

theorem mapTuples_apply (M : Model.{u, v} L) {n m : Nat} (f : L.Hom n m)
    (a : Fin n → M.Carrier) (i : Fin m) :
    M.mapTuples f a i = M.interpret (L.comp f (L.π i)) a := by
  rw [mapTuples, M.coordinates_map, M.coordinates_coordinateEquiv_symm]

theorem interpret_comp (M : Model.{u, v} L) {n m : Nat} (f : L.Hom n m)
    (s : L.Operation m) (a : Fin n → M.Carrier) :
    M.interpret (L.comp f s) a = M.interpret s (fun i => M.interpret (L.comp f (L.π i)) a) := by
  rw [← show M.mapTuples f a = _ from funext (M.mapTuples_apply f a)]
  rw [mapTuples, interpret_coordinates]
  let g : L.obj n ⟶ L.obj m := f
  let t : L.obj m ⟶ L.obj 1 := s
  exact types_congr_hom (M.obj.map_comp g t) ((M.coordinateEquiv n).symm a)

theorem interpret_substitution (M : Model.{u, v} L) {n m : Nat}
    (r : Fin m → L.Operation n) (s : L.Operation m) (a : Fin n → M.Carrier) :
    M.interpret (L.comp (L.tuple r) s) a = M.interpret s (fun i => M.interpret (r i) a) := by
  rw [interpret_comp]
  simp

theorem interpret_comp_pure (M : Model.{u, v} L) {n m : Nat} (f : Fin m → Fin n)
    (s : L.Operation m) (a : Fin n → M.Carrier) :
    M.interpret (L.comp (L.pure f) s) a = M.interpret s (a ∘ f) := by
  rw [interpret_comp]
  congr
  funext i
  change M.interpret (L.comp (L.pure f) (L.pure (fun _ : Fin 1 => i))) a = _
  rw [← L.pure_comp]
  exact M.interpret_projection (f i) a

theorem operation_laws :
    Specs.UniversalAlgebra.LawvereModelCoordinates.OperationLaws.{u, v} := by
  intro L M
  exact ⟨fun _ s => interpret M s, interprets M,
    fun _ => interpret_projection M, fun _ _ => coordinates_map M,
    fun _ _ => interpret_comp M, fun _ _ => interpret_substitution M⟩

section Morphisms

variable {M N : Model.{u, v} L}

/-- Naturality at the projections makes every component act by the carrier map. -/
theorem morphism_coordinates (f : M ⟶ N) (n : Nat) (x : M.obj.obj (L.obj n)) (i : Fin n) :
    N.coordinates n ((f.hom.app (L.obj n)) x) i =
      (f.hom.app (L.obj 1)) (M.coordinates n x i) := by
  let p : L.obj n ⟶ L.obj 1 := L.π i
  exact (types_congr_hom (f.hom.naturality p) x).symm

/-- Model morphisms are determined by their component at arity one. -/
theorem hom_ext {f g : M ⟶ N} (h : f.hom.app (L.obj 1) = g.hom.app (L.obj 1)) : f = g := by
  apply ObjectProperty.hom_ext
  ext X x
  apply (N.coordinates_bijective X.arity).injective
  funext i
  exact (morphism_coordinates f X.arity x i).trans
    ((types_congr_hom h (M.coordinates X.arity x i)).trans
      (morphism_coordinates g X.arity x i).symm)

/-- A carrier map preserving the interpretation of every operation. -/
def PreservesOperations (M N : Model.{u, v} L) (h : M.Carrier → N.Carrier) : Prop :=
  ∀ n (s : L.Operation n) (a : Fin n → M.Carrier),
    h (M.interpret s a) = N.interpret s (fun i => h (a i))

private theorem preserves_coord (h : M.Carrier → N.Carrier) (hh : PreservesOperations M N h)
    {X Y : L.Obj} (f : X ⟶ Y) (i : Fin Y.arity) (x : M.obj.obj X) :
    h (M.coordinates Y.arity (M.obj.map f x) i) =
      N.interpret (L.comp f (L.π i)) (fun j => h (M.coordinates X.arity x j)) := by
  rw [M.coordinates_map]
  exact hh X.arity (L.comp f (L.π i)) (M.coordinates X.arity x)

/-- Construct the unique model morphism with a given operation-preserving carrier map. -/
noncomputable def homOfPreservesOperations (h : M.Carrier → N.Carrier)
    (hh : PreservesOperations M N h) : M ⟶ N :=
  ObjectProperty.homMk
    { app := fun X => ↾fun x =>
        (N.coordinateEquiv X.arity).symm (fun i => h (M.coordinates X.arity x i))
      naturality := by
        intro X Y f
        ext x
        change (N.coordinateEquiv Y.arity).symm (fun i => h (M.coordinates Y.arity (M.obj.map f x) i)) =
          (N.obj.map f) ((N.coordinateEquiv X.arity).symm (fun i => h (M.coordinates X.arity x i)))
        apply (N.coordinates_bijective Y.arity).injective
        rw [N.coordinates_coordinateEquiv_symm]
        funext i
        rw [N.coordinates_map, N.coordinates_coordinateEquiv_symm]
        exact preserves_coord h hh f i x }

@[simp] theorem homOfPreservesOperations_app_one (h : M.Carrier → N.Carrier)
    (hh : PreservesOperations M N h) :
    (homOfPreservesOperations h hh).hom.app (L.obj 1) = (↾h) := by
  ext x
  change (N.coordinateEquiv 1).symm (fun i => h (M.coordinates 1 x i)) = h x
  apply (N.coordinates_bijective 1).injective
  rw [N.coordinates_coordinateEquiv_symm]
  funext i
  simp

theorem preservesOperations_of_hom (f : M ⟶ N) :
    PreservesOperations M N (fun x => (f.hom.app (L.obj 1)) x) := by
  intro n s a
  obtain ⟨x, rfl⟩ := (M.coordinates_bijective n).surjective a
  have ha : (fun i => (f.hom.app (L.obj 1)) (M.coordinates n x i)) =
      N.coordinates n ((f.hom.app (L.obj n)) x) :=
    (funext (morphism_coordinates f n x)).symm
  rw [ha, interpret_coordinates, interpret_coordinates]
  exact types_congr_hom (f.hom.naturality (show L.obj n ⟶ L.obj 1 from s)) x

private theorem interpretation_eq (op : Operations M) (ho : Interprets M op)
    (n : Nat) (s : L.Operation n) (a : Fin n → M.Carrier) : op n s a = M.interpret s a := by
  obtain ⟨x, rfl⟩ := (M.coordinates_bijective n).surjective a
  exact (ho n s x).trans (M.interpret_coordinates s x).symm

theorem existsUnique_hom_iff (h : M.Carrier → N.Carrier) :
    (∃! f : M ⟶ N, (f.hom.app (L.obj 1)).hom = h) ↔ PreservesOperations M N h := by
  constructor
  · rintro ⟨f, hf, _⟩
    exact hf ▸ preservesOperations_of_hom f
  · intro hh
    let f := homOfPreservesOperations h hh
    have hf := homOfPreservesOperations_app_one h hh
    refine ⟨f, ?_, fun g hg => hom_ext ?_⟩
    · exact congrArg (fun q : M.Carrier ⟶ N.Carrier => fun x => q x) hf
    · exact (congrArg TypeCat.ofHom hg).trans hf.symm

theorem model_morphism_criterion :
    Specs.UniversalAlgebra.LawvereModelCoordinates.ModelMorphismCriterion.{u, v} := by
  intro L M N opM opN hM hN h
  simp only [interpretation_eq opM hM, interpretation_eq opN hN]
  exact existsUnique_hom_iff h

end Morphisms

/-- The comparison with the chosen power, with identity component at arity one. -/
noncomputable def chosenCoordinateEquiv (M : Model.{u, v} L) (X : L.Obj) :
    M.obj.obj X ≃ ChosenPower M.Carrier X.arity :=
  (M.coordinateEquiv X.arity).trans (chosenPowerEquiv M.Carrier X.arity)

@[simp] theorem chosenCoordinateEquiv_one (M : Model.{u, v} L) (x : M.Carrier) :
    M.chosenCoordinateEquiv (L.obj 1) x = x :=
  (M.first_and_zeroth_coordinates).1 x

/-- Conjugate the model's arrow action by the canonical chosen-power comparisons. -/
noncomputable def powerFunctor (M : Model.{u, v} L) : L.Obj ⥤ Type v where
  obj X := ChosenPower M.Carrier X.arity
  map {X Y} f := (M.chosenCoordinateEquiv X).toIso.inv ≫ M.obj.map f ≫
    (M.chosenCoordinateEquiv Y).toIso.hom
  map_id X := by simp
  map_comp f g := by simp

/-- On arrows into arity one, the normalized functor acts by the operation interpretation. -/
theorem powerFunctor_map_operation (M : Model.{u, v} L) {n : Nat} (s : L.Operation n)
    (a : Fin n → M.Carrier) :
    M.powerFunctor.map (show L.obj n ⟶ L.obj 1 from s) (chosenPowerEquiv M.Carrier n a) =
      M.interpret s a := by
  let f : L.obj n ⟶ L.obj 1 := s
  have hx :
      (M.chosenCoordinateEquiv (L.obj n)).symm (chosenPowerEquiv M.Carrier n a) =
        (M.coordinateEquiv n).symm a := by
    simp [chosenCoordinateEquiv]
  change M.chosenCoordinateEquiv (L.obj 1)
      (M.obj.map f ((M.chosenCoordinateEquiv (L.obj n)).symm
        (chosenPowerEquiv M.Carrier n a))) = M.interpret s a
  rw [M.chosenCoordinateEquiv_one, hx]
  rfl

/-- The comparison from the original functor to its chosen-power form. -/
noncomputable def powerFunctorIso (M : Model.{u, v} L) : M.obj ≅ M.powerFunctor :=
  NatIso.ofComponents (fun X => (M.chosenCoordinateEquiv X).toIso) (by
    intro X Y f
    change M.obj.map f ≫ (M.chosenCoordinateEquiv Y).toIso.hom =
      (M.chosenCoordinateEquiv X).toIso.hom ≫
        ((M.chosenCoordinateEquiv X).toIso.inv ≫ M.obj.map f ≫
          (M.chosenCoordinateEquiv Y).toIso.hom)
    simp)

/-- The functor in chosen-power form still preserves all finite products. -/
noncomputable def powerModel (M : Model.{u, v} L) : Model.{u, v} L :=
  ⟨M.powerFunctor,
    show PreservesFiniteProducts M.powerFunctor from
      ⟨fun _ => preservesLimitsOfShape_of_natIso M.powerFunctorIso⟩⟩

/-- The chosen-power comparison is also an isomorphism in the category of models. -/
noncomputable def powerModelIso (M : Model.{u, v} L) : M ≅ M.powerModel :=
  ObjectProperty.isoMk _ M.powerFunctorIso

/-- Transport model morphisms by the same comparisons as the objects. -/
noncomputable def normalize (L : LawvereTheory.{u}) : Model.{u, v} L ⥤ Model.{u, v} L where
  obj M := M.powerModel
  map {M N} f := M.powerModelIso.inv ≫ f ≫ N.powerModelIso.hom
  map_id _ := by simp
  map_comp _ _ := by simp

/-- The coordinate identification is natural in the model. -/
noncomputable def normalizeIso (L : LawvereTheory.{u}) :
    𝟭 (Model.{u, v} L) ≅ normalize L :=
  NatIso.ofComponents powerModelIso (by
    intro M N f
    change f ≫ N.powerModelIso.hom =
      M.powerModelIso.hom ≫ (M.powerModelIso.inv ≫ f ≫ N.powerModelIso.hom)
    simp)

theorem power_model_normalization :
    Specs.UniversalAlgebra.LawvereModelCoordinates.PowerModelNormalization.{u, v} := by
  intro L
  exact ⟨normalize L, normalizeIso L, fun _ _ => rfl, fun _ _ _ => rfl⟩

end UniversalAlgebra.LawvereTheory.Model
