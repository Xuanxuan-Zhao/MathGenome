import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.LawvereTheory
import Mathlib.CategoryTheory.Limits.Types.Products

/-! Specified powers and finite products for single-sorted Lawvere theories (F01). -/

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace UniversalAlgebra

namespace FinSetSkeleton

private abbrev asMap {X Y : FinSetSkeletonᵒᵖ} (f : X ⟶ Y) :
    Fin Y.unop.arity → Fin X.unop.arity := f.unop

/-- In the opposite skeleton the injections of the enumerated disjoint union are projections. -/
def sumFanIsLimit {I : Type w} (a : I → FinSetSkeletonᵒᵖ) {p : Nat}
    (e : (Σ i, Fin (a i).unop.arity) ≃ Fin p) : IsLimit (sumFan a e) :=
  Fan.IsLimit.mk (sumFan a e)
    (fun s => reverseMap fun j => asMap (s.proj (e.symm j).1) (e.symm j).2)
    (by
      intro s i
      apply Quiver.Hom.unop_inj
      change (fun j => asMap (s.proj (e.symm (e ⟨i, j⟩)).1) (e.symm (e ⟨i, j⟩)).2) =
        asMap (s.proj i)
      funext j
      rw [e.symm_apply_apply])
    (by
      intro s f hf
      apply Quiver.Hom.unop_inj
      change asMap f = fun j => asMap (s.proj (e.symm j).1) (e.symm j).2
      funext j
      obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective j
      have h := congrArg (fun g : s.pt ⟶ a i => asMap g k) (hf i)
      change asMap f (e ⟨i, k⟩) = asMap (s.proj i) k at h
      change asMap f (e ⟨i, k⟩) =
        asMap (s.proj (e.symm (e ⟨i, k⟩)).1) (e.symm (e ⟨i, k⟩)).2
      rw [e.symm_apply_apply]
      exact h)

theorem sumFan_isLimit {I : Type w} (a : I → FinSetSkeletonᵒᵖ) {p : Nat}
    (e : (Σ i, Fin (a i).unop.arity) ≃ Fin p) : Nonempty (IsLimit (sumFan a e)) :=
  ⟨sumFanIsLimit a e⟩

/-- The (n)-fold power of the singleton is the set of arity (n). -/
def powerFanIsLimit (n : Nat) : IsLimit (powerFan n) :=
  sumFanIsLimit (fun _ : Fin n => op (mk 1)) (Equiv.sigmaUnique (Fin n) (fun _ => Fin 1))

instance hasFiniteProducts : HasFiniteProducts FinSetSkeletonᵒᵖ where
  out r := ⟨fun F => by
    let a := F.obj ∘ Discrete.mk
    let e := Fintype.equivFin (Σ i : Fin r, Fin (a i).unop.arity)
    have : HasLimit (Discrete.functor a) := ⟨⟨⟨_, sumFanIsLimit a e⟩⟩⟩
    exact hasLimit_of_iso (Discrete.natIsoFunctor (F := F)).symm⟩

end FinSetSkeleton

private noncomputable def fanIsLimitOfBijective
    {C : Type*} [Category* C] {I : Type*} {a : I → C} (t : Fan a)
    (h : ∀ X : C, Function.Bijective (fun f : X ⟶ t.pt => fun i => f ≫ t.proj i)) :
    IsLimit t :=
  Fan.IsLimit.mk t
    (fun s => ((h s.pt).surjective s.proj).choose)
    (fun s i => congrFun (((h s.pt).surjective s.proj).choose_spec) i)
    (fun s _f hf => (h s.pt).injective
      ((funext hf).trans (((h s.pt).surjective s.proj).choose_spec).symm))

private theorem fanBijectiveOfIsLimit
    {C : Type*} [Category* C] {I : Type*} {a : I → C} {t : Fan a}
    (h : IsLimit t) (X : C) :
    Function.Bijective (fun f : X ⟶ t.pt => fun i => f ≫ t.proj i) :=
  ⟨fun f g eq => Fan.IsLimit.hom_ext h f g (congrFun eq),
    fun q => ⟨Fan.IsLimit.lift h q, funext (Fan.IsLimit.fac h q)⟩⟩

private def isLimitMapFanEquiv
    {C E : Type*} [Category* C] [Category* E] {I : Type*}
    {a : I → C} (F : C ⥤ E) (t : Fan a) :
    IsLimit (F.mapCone t) ≃ IsLimit (Fan.mk (F.obj t.pt) (fun i => F.map (t.proj i))) :=
  IsLimit.equivOfNatIsoOfIso (Discrete.compNatIsoDiscrete a F) _ _ <|
    Cone.ext (Iso.refl _) (fun i => by cases i; simp [Fan.proj])

namespace LawvereTheoryData

/-- Comparing two successive pure projections with the corresponding flattened projection. -/
private theorem sum_projection (D : LawvereTheoryData.{u}) {I : Type w} (a : I → D.Obj)
    {n p : Nat} (e : (Σ i, Fin (a i).arity) ≃ Fin p) (f : D.Hom n p)
    (i : I) (j : Fin (a i).arity) :
    D.comp (D.comp f (D.pure (fun k => e ⟨i, k⟩))) (D.π j) =
      D.components n p f (e ⟨i, j⟩) := by
  rw [D.assoc, π, ← D.pure_comp]
  rfl

/-- Flatten the maps to each arity into one tuple of maps to arity one. -/
noncomputable def sumFanIsLimit (D : LawvereTheoryData.{u})
    (h : ∀ n m, Function.Bijective (D.components n m))
    {I : Type w} (a : I → D.Obj) {p : Nat} (e : (Σ i, Fin (a i).arity) ≃ Fin p) :
    IsLimit (D.sumFan a e) := by
  apply fanIsLimitOfBijective
  intro X
  let n := X.arity
  change Function.Bijective
    (fun (f : D.Hom n p) i => D.comp f (D.pure (fun j => e ⟨i, j⟩)))
  constructor
  · intro f g hfg
    apply (h n p).injective
    funext k
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
    have hi : D.comp f (D.pure (fun k => e ⟨i, k⟩)) =
        D.comp g (D.pure (fun k => e ⟨i, k⟩)) := congrFun hfg i
    rw [← D.sum_projection a e f i j, ← D.sum_projection a e g i j, hi]
  · intro q
    obtain ⟨f, hf⟩ := (h n p).surjective
      (fun k => D.components n (a (e.symm k).1).arity (q (e.symm k).1) (e.symm k).2)
    refine ⟨f, funext fun i => (h n (a i).arity).injective ?_⟩
    funext j
    change D.comp (D.comp f (D.pure (fun k => e ⟨i, k⟩))) (D.π j) =
      D.components n (a i).arity (q i) j
    rw [D.sum_projection a e f i j, congrFun hf (e ⟨i, j⟩), e.symm_apply_apply]

/-- Encode any functor with the prescribed object function by its action on finite set maps. -/
def ofFunctor (C : ArityCategory.{u}) (F : FinSetSkeletonᵒᵖ ⥤ C.Obj)
    (h : ∀ X, F.obj X = (⟨X.unop.arity⟩ : C.Obj)) : LawvereTheoryData.{u} where
  toArityCategory := C
  pure {n m} f :=
    eqToHom (h (op (FinSetSkeleton.mk n))).symm ≫
      F.map (FinSetSkeleton.reverseMap f) ≫ eqToHom (h (op (FinSetSkeleton.mk m)))
  pure_id n := by
    change _ ≫ F.map (FinSetSkeleton.reverseMap id) ≫ _ = 𝟙 (⟨n⟩ : C.Obj)
    simp
  pure_comp {n m k} f g := by
    let f' := FinSetSkeleton.reverseMap f
    let g' := FinSetSkeleton.reverseMap g
    change _ ≫ F.map (f' ≫ g') ≫ _ = (_ ≫ F.map f' ≫ _) ≫ (_ ≫ F.map g' ≫ _)
    simp

@[simp] theorem ofFunctor_J (C : ArityCategory.{u}) (F : FinSetSkeletonᵒᵖ ⥤ C.Obj)
    (h : ∀ X, F.obj X = (⟨X.unop.arity⟩ : C.Obj)) : (ofFunctor C F h).J = F :=
  CategoryTheory.Functor.ext (fun X => (h X).symm) (fun _ _ _ => rfl)

/-- The specified products are preserved exactly when all arrows are determined by their
components at the specified powers of one. -/
theorem preservesFiniteProducts_iff (D : LawvereTheoryData.{u}) :
    PreservesFiniteProducts D.J ↔ ∀ n m, Function.Bijective (D.components n m) := by
  constructor
  · intro h n m
    let t := FinSetSkeleton.powerFan m
    have ht := isLimitOfPreserves D.J (FinSetSkeleton.powerFanIsLimit m)
    have hpower : IsLimit (D.powerFan m) := (isLimitMapFanEquiv D.J t) ht
    exact fanBijectiveOfIsLimit hpower (D.obj n)
  · intro h
    refine ⟨fun r => ⟨?_⟩⟩
    intro F
    let a := F.obj ∘ Discrete.mk
    let e := Fintype.equivFin (Σ i : Fin r, Fin (a i).unop.arity)
    let t := FinSetSkeleton.sumFan a e
    have : PreservesLimit (Discrete.functor a) D.J :=
      preservesLimit_of_preserves_limit_cone (FinSetSkeleton.sumFanIsLimit a e)
        ((isLimitMapFanEquiv D.J t).symm (D.sumFanIsLimit h (D.J.obj ∘ a) e))
    exact preservesLimit_of_iso_diagram D.J (Discrete.natIsoFunctor (F := F)).symm

end LawvereTheoryData

namespace LawvereTheory

abbrev Operation (L : LawvereTheory.{u}) (n : Nat) := L.Hom n 1

noncomputable def tupleEquiv (L : LawvereTheory.{u}) (n m : Nat) :
    L.Hom n m ≃ (Fin m → L.Operation n) :=
  Equiv.ofBijective (L.toLawvereTheoryData.components n m) (L.power_bijective n m)

@[simp] theorem tupleEquiv_apply (L : LawvereTheory.{u}) {n m : Nat}
    (f : L.Hom n m) (i : Fin m) :
    L.tupleEquiv n m f i = L.comp f (L.π i) := rfl

/-- Assemble an arrow from its operations. -/
noncomputable def tuple (L : LawvereTheory.{u}) {n m : Nat} (f : Fin m → L.Operation n) :
    L.Hom n m :=
  (L.tupleEquiv n m).symm f

@[simp] theorem tuple_π (L : LawvereTheory.{u}) {n m : Nat} (f : Fin m → L.Operation n)
    (i : Fin m) : L.comp (L.tuple f) (L.π i) = f i :=
  congrFun ((L.tupleEquiv n m).apply_symm_apply f) i

theorem hom_ext (L : LawvereTheory.{u}) {n m : Nat} {f g : L.Hom n m}
    (h : ∀ i : Fin m, L.comp f (L.π i) = L.comp g (L.π i)) : f = g :=
  (L.power_bijective n m).injective (funext h)

/-- The categorical definition constructs the arity-indexed theory with the same data. -/
def ofData (D : LawvereTheoryData.{u}) (h : PreservesFiniteProducts D.J) : LawvereTheory.{u} :=
  ⟨D, (D.preservesFiniteProducts_iff.mp h)⟩

/-- Construct the theory directly from the product-preserving functor of the source. -/
def ofFunctor (C : ArityCategory.{u}) (F : FinSetSkeletonᵒᵖ ⥤ C.Obj)
    (h : ∀ X, F.obj X = (⟨X.unop.arity⟩ : C.Obj)) (hF : PreservesFiniteProducts F) :
    LawvereTheory.{u} :=
  ofData (LawvereTheoryData.ofFunctor C F h) (by
    rw [LawvereTheoryData.ofFunctor_J]
    exact hF)

theorem realizesFunctor (C : ArityCategory.{u}) (F : FinSetSkeletonᵒᵖ ⥤ C.Obj)
    (h : ∀ X, F.obj X = (⟨X.unop.arity⟩ : C.Obj)) (hF : PreservesFiniteProducts F) :
    ∃ L : LawvereTheory.{u}, L.toArityCategory = C ∧ HEq L.J F :=
  ⟨ofFunctor C F h hF, rfl, heq_of_eq (LawvereTheoryData.ofFunctor_J C F h)⟩

instance preservesFiniteProductsJ (L : LawvereTheory.{u}) : PreservesFiniteProducts L.J :=
  L.toLawvereTheoryData.preservesFiniteProducts_iff.mpr L.power_bijective

noncomputable def powerFanIsLimit (L : LawvereTheory.{u}) (m : Nat) :
    IsLimit (L.powerFan m) :=
  fanIsLimitOfBijective _ (fun X => L.power_bijective X.arity m)

noncomputable def sumFanIsLimit (L : LawvereTheory.{u}) {I : Type w} (a : I → L.Obj) {p : Nat}
    (e : (Σ i, Fin (a i).arity) ≃ Fin p) : IsLimit (L.toLawvereTheoryData.sumFan a e) :=
  L.toLawvereTheoryData.sumFanIsLimit L.power_bijective a e

theorem sumFan_isLimit (L : LawvereTheory.{u}) {I : Type w} (a : I → L.Obj) {p : Nat}
    (e : (Σ i, Fin (a i).arity) ≃ Fin p) : Nonempty (IsLimit (L.toLawvereTheoryData.sumFan a e)) :=
  ⟨L.sumFanIsLimit a e⟩

instance hasFiniteProducts (L : LawvereTheory.{u}) : HasFiniteProducts L.Obj where
  out r := ⟨fun F => by
    let a := F.obj ∘ Discrete.mk
    let e := Fintype.equivFin (Σ i : Fin r, Fin (a i).arity)
    have : HasLimit (Discrete.functor a) := ⟨⟨⟨_, L.sumFanIsLimit a e⟩⟩⟩
    exact hasLimit_of_iso (Discrete.natIsoFunctor (F := F)).symm⟩

/-- The power with no projections is the terminal object. -/
noncomputable def zeroIsTerminal (L : LawvereTheory.{u}) : IsTerminal (L.obj 0) :=
  isLimitEquivIsTerminalOfIsEmpty L.Obj (L.powerFan 0) (L.powerFanIsLimit 0)

theorem zero_isTerminal (L : LawvereTheory.{u}) : Nonempty (IsTerminal (L.obj 0)) :=
  ⟨L.zeroIsTerminal⟩

namespace Morphism

variable {L K : LawvereTheory.{u}}

/-- The functor associated to a theory morphism. -/
def toFunctor (F : L.Morphism K) : L.Obj ⥤ K.Obj where
  obj X := K.obj X.arity
  map f := F.map f
  map_id X := F.map_id X.arity
  map_comp := F.map_comp

theorem commutesWithJ (F : L.Morphism K) : L.J ⋙ F.toFunctor = K.J := by
  refine CategoryTheory.Functor.hext (F := L.J ⋙ F.toFunctor) (G := K.J) (fun _ => rfl) ?_
  intro X Y f
  exact heq_of_eq (F.map_pure f.unop)

private theorem obj_eq (F : L.Obj ⥤ K.Obj) (h : L.J ⋙ F = K.J) (X : L.Obj) :
    F.obj X = K.obj X.arity :=
  Functor.congr_obj h (op (FinSetSkeleton.mk X.arity))

/-- Strict commutation with `J` supplies the fixed object map and the pure-arrow law. -/
def ofFunctor (F : L.Obj ⥤ K.Obj) (h : L.J ⋙ F = K.J) : L.Morphism K where
  map {n m} f :=
    eqToHom (obj_eq F h (L.obj n)).symm ≫ F.map f ≫ eqToHom (obj_eq F h (L.obj m))
  map_id n := by
    change _ ≫ F.map (𝟙 (L.obj n)) ≫ _ = 𝟙 (K.obj n)
    simp
  map_comp {n m k} f g := by
    let f' : L.obj n ⟶ L.obj m := f
    let g' : L.obj m ⟶ L.obj k := g
    change _ ≫ F.map (f' ≫ g') ≫ _ = (_ ≫ F.map f' ≫ _) ≫ (_ ≫ F.map g' ≫ _)
    simp
  map_pure {n m} f := by
    have hf := Functor.congr_hom h (FinSetSkeleton.reverseMap f)
    change F.map (show L.obj n ⟶ L.obj m from L.pure f) =
      eqToHom (obj_eq F h (L.obj n)) ≫ (show K.obj n ⟶ K.obj m from K.pure f) ≫
        eqToHom (obj_eq F h (L.obj m)).symm at hf
    rw [hf]
    simp

@[simp] theorem toFunctor_ofFunctor (F : L.Obj ⥤ K.Obj) (h : L.J ⋙ F = K.J) :
    (ofFunctor F h).toFunctor = F :=
  CategoryTheory.Functor.ext (fun X => (obj_eq F h X).symm) (fun _ _ _ => rfl)

theorem toFunctor_injective : Function.Injective (toFunctor : L.Morphism K → L.Obj ⥤ K.Obj) := by
  intro F G h
  apply Morphism.ext
  funext n m f
  exact eq_of_heq (CategoryTheory.Functor.hcongr_hom h
    (show L.obj n ⟶ L.obj m from f))

theorem strictFunctor_iff (F : L.Obj ⥤ K.Obj) :
    L.J ⋙ F = K.J ↔ ∃! Q : L.Morphism K, Q.toFunctor = F := by
  constructor
  · intro h
    exact ⟨ofFunctor F h, toFunctor_ofFunctor F h,
      fun Q hQ => toFunctor_injective (hQ.trans (toFunctor_ofFunctor F h).symm)⟩
  · rintro ⟨Q, rfl, _⟩
    exact Q.commutesWithJ

end Morphism

/-- The category of theories and functors strictly commuting with the specified functors. -/
instance category : Category.{u} LawvereTheory.{u} where
  Hom L K := L.Morphism K
  id _ :=
    { map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_pure := fun _ => rfl }
  comp F G :=
    { map := fun f => G.map (F.map f)
      map_id := fun n => (congrArg G.map (F.map_id n)).trans (G.map_id n)
      map_comp := fun f g => (congrArg G.map (F.map_comp f g)).trans (G.map_comp _ _)
      map_pure := fun f => (congrArg G.map (F.map_pure f)).trans (G.map_pure f) }
  id_comp _ := Morphism.ext rfl
  comp_id _ := Morphism.ext rfl
  assoc _ _ _ := Morphism.ext rfl

/-- Models are the full subcategory of set-valued functors preserving finite products. -/
abbrev Model (L : LawvereTheory.{u}) := (L.modelProperty.{u, v}).FullSubcategory

instance (L : LawvereTheory.{u}) (M : Model.{u, v} L) :
    PreservesFiniteProducts M.obj :=
  M.property

/-- The model sends each chosen power cone to a power cone of its carrier. -/
noncomputable def modelPowerFanIsLimit (L : LawvereTheory.{u}) (M : Model.{u, v} L) (n : Nat) :
    IsLimit (Fan.mk (f := fun _ : Fin n => M.obj.obj (L.obj 1))
      (M.obj.obj (L.obj n)) (fun i => M.obj.map (L.π i))) :=
  isLimitMapFanEquiv M.obj (L.powerFan n) (isLimitOfPreserves M.obj (L.powerFanIsLimit n))

/-- Evaluation at arity one on functors and natural transformations. -/
def underlying (L : LawvereTheory.{u}) : Model.{u, v} L ⥤ Type v :=
  (L.modelProperty.{u, v}).ι ⋙ (evaluation L.Obj (Type v)).obj (L.obj 1)

@[simp] theorem underlying_obj (L : LawvereTheory.{u}) (M : Model.{u, v} L) :
    (L.underlying.obj M) = M.obj.obj (L.obj 1) := rfl

@[simp] theorem underlying_map (L : LawvereTheory.{u}) {M N : Model.{u, v} L} (f : M ⟶ N) :
    L.underlying.map f = f.hom.app (L.obj 1) := rfl

/-- The ordinary finite power of a set, including the empty tuple at arity zero. -/
abbrev SetPower (X : Type v) (n : Nat) := Fin n → X

/-- Evaluation at the unique argument identifies the first power with the carrier. -/
def firstPowerEquiv (X : Type v) : SetPower X 1 ≃ X :=
  Equiv.funUnique (Fin 1) X

/-- There is exactly one empty tuple, for every carrier. -/
def zerothPowerEquiv (X : Type v) : SetPower X 0 ≃ (PUnit : Type v) where
  toFun _ := PUnit.unit
  invFun _ := Fin.elim0
  left_inv _ := funext fun i => i.elim0
  right_inv x := by cases x; rfl

/-- The power in `Type` has pointwise projections. -/
def setPowerLimit (X : Type v) (n : Nat) :
    IsLimit (Fan.mk (f := fun _ : Fin n => X) (SetPower X n) (fun i => ↾fun x => x i)) :=
  (Types.productLimitCone.{0, v} (fun _ : Fin n => X)).isLimit

theorem setPower_limit (X : Type v) (n : Nat) :
    Nonempty (IsLimit (Fan.mk (f := fun _ : Fin n => X) (SetPower X n) (fun i => ↾fun x => x i))) :=
  ⟨setPowerLimit X n⟩

end LawvereTheory
end UniversalAlgebra
