import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.Algebra.FiveLemma
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DualTest
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.MorphismProperty.Retract

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
namespace IndexGeometry.TOP05.DualTest
open DualTestSpec
universe u v w

section
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [MonoidalClosed C]

theorem naturality : natural C := by
  constructor
  · intro X Y f E
    unfold theta
    rw [curry_pre_app, ← curry_natural_left, associator_inv_naturality_middle_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      id_tensor_pre_app_comp_ev, comp_whiskerRight, Category.assoc]
  · intro X E G g
    unfold theta
    rw [← curry_natural_right, ← curry_natural_left, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, Category.assoc, Category.assoc, ← leftUnitor_naturality g]
    rfl

theorem retract {X Y : C} (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 X)
    (E : C) (a : IsIso (theta Y E)) : IsIso (theta X E) := by
  have k (T : C) : (pre r).app T ≫ (pre i).app T = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, h, pre_id]; rfl
  apply MorphismProperty.of_retract (P := MorphismProperty.isomorphisms C) _ a
  refine ⟨Arrow.homMk _ _ (naturality.1 r E), Arrow.homMk _ _ (naturality.1 i E), ?_⟩
  ext
  · exact (comp_whiskerRight _ _ E).symm.trans (by rw [k, id_whiskerRight]; rfl)
  · exact k E

theorem invertible (X E : C) [(tensorLeft X).IsEquivalence] : IsIso (theta X E) := by
  have h : IsIso ((ihom.ev X).app (𝟙_ C)) :=
    inferInstanceAs (IsIso ((ihom.adjunction X).counit.app (𝟙_ C)))
  unfold theta
  rw [curry_eq]
  have : IsIso ((ihom.coev X).app (dual X ⊗ E)) :=
    inferInstanceAs (IsIso ((ihom.adjunction X).unit.app (dual X ⊗ E)))
  infer_instance

end

section
open Preadditive
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [MonoidalClosed C]
  [Preadditive C]

/-- Exactness at the middle term, in the two rows tested by maps from T. -/
def rows {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (E : C) : Prop :=
  ∀ T : C,
    Function.Exact (rightComp T ((pre g).app (𝟙_ C) ▷ E))
      (rightComp T ((pre f).app (𝟙_ C) ▷ E)) ∧
    Function.Exact (rightComp T ((pre g).app E)) (rightComp T ((pre f).app E))

lemma square {X Y : C} (f : X ⟶ Y) (E T : C) :
    (rightComp T ((pre f).app E)).comp (rightComp T (theta Y E)) =
    (rightComp T (theta X E)).comp (rightComp T ((pre f).app (𝟙_ C) ▷ E)) := by
  ext x
  change (x ≫ theta Y E) ≫ _ = (x ≫ _) ≫ theta X E
  rw [Category.assoc, Category.assoc, naturality.1 f E]

theorem third {A B D U V : C} (f : A ⟶ B) (g : B ⟶ D) (d : D ⟶ U) (s : U ⟶ V)
    (E : C) (h : rows f g E) (k : rows g d E) (l : rows d s E)
    (a : IsIso (theta A E)) (b : IsIso (theta B E))
    (u : IsIso (theta U E)) (v : IsIso (theta V E)) : IsIso (theta D E) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _ (square s E T) (square d E T) (square g E T) (square f E T)
    (l T).1 (k T).1 (h T).1 (l T).2 (k T).2 (h T).2
    ((isIso_iff_yoneda_map_bijective _).mp v T).2
    ((isIso_iff_yoneda_map_bijective _).mp u T)
    ((isIso_iff_yoneda_map_bijective _).mp b T)
    ((isIso_iff_yoneda_map_bijective _).mp a T).1
end

open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs

section
variable [MonoidalCategory Ho.{u}] [MonoidalClosed Ho.{u}] [Preadditive Ho.{u}]
  (L : ConvenientSpectrum.{u} ⥤ Ho.{u}) (S : ℕ → Ho.{u} ⥤ Ho.{u})

def rotatedRows : Prop :=
  ∀ n {A B : ConvenientSpectrum.{u}} (f : A ⟶ B) (E : Ho.{u}),
    let F := L ⋙ S n
    let g := F.map (convenientCofiberInclusion f)
    let d := F.map (convenientBoundary f)
    rows (F.map f) g E ∧ rows g d E ∧ rows d (F.map (convenientSuspendedMap f)) E

theorem inductionStep
    (z : S 0 ≅ 𝟭 _)
    (hz : ∀ n X, IsZero X → IsZero ((S n).obj X))
    (hs : ∀ n A, (S (n+1)).obj (L.obj A) ≅ (S n).obj (L.obj (convenientSuspension A)))
    (sp : ∀ n (A : ConvenientSpectrum.{u}), A.obj = sphereSpectrum → ∀ j : ℤ,
      (tensorLeft ((S n).obj (L.obj (convenientShift j A)))).IsEquivalence)
    (ex : rotatedRows L S) (X : Ho.{u}) (hx : finite L X) (E : Ho.{u}) : IsIso (theta X E) := by
  obtain ⟨Y,hY,i,r,w⟩ := hx
  apply retract i r w
  suffices h : ∀ n, IsIso (theta ((S n).obj Y) E) from
    retract (z.inv.app Y) (z.hom.app Y) (z.inv_hom_id_app Y) E (h 0)
  clear w i r X
  induction hY with
  | empty X h =>
    intro n
    have a := hz n X h
    have : (tensorLeft (𝟙_ Ho.{u})).IsEquivalence :=
      Functor.isEquivalence_of_iso (leftUnitorNatIso Ho.{u}).symm
    exact retract (a.to_ (𝟙_ _)) (a.from_ _) (a.eq_of_src _ _) E (invertible _ E)
  | sphere A h j =>
    intro n
    have := sp n A h j
    exact invertible _ E
  | iso e _ ih =>
    intro n
    let k := (S n).mapIso e
    exact retract k.inv k.hom k.inv_hom_id E (ih n)
  | @attach A B f _ _ ia ib =>
    intro n
    obtain ⟨h,k,l⟩ := ex n f E
    exact third _ _ _ _ E h k l (ia n) (ib n)
      (retract (hs n A).inv (hs n A).hom (hs n A).inv_hom_id E (ia (n+1)))
      (retract (hs n B).inv (hs n B).hom (hs n B).inv_hom_id E (ib (n+1)))
end


open JointGeometry.StableModels.SuspensionGeometry.Specs
open private forwardShift_convenientShift from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

section
variable (e : stableCategory.{u} ≌ Ho.{u}) (s : stableCategory.{u} ≌ stableCategory.{u})

abbrev transfer := stableLocalization ⋙ e.functor
abbrev shiftEquiv := (e.symm.trans s).trans e

def suspensions : ℕ → (Ho.{u} ≌ Ho.{u})
  | 0 => CategoryTheory.Equivalence.refl
  | n+1 => (shiftEquiv e s).trans (suspensions n)

def compareShift {F : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}}
    (a : F ⋙ stableLocalization ≅ stableLocalization ⋙ s.functor) (A : ConvenientSpectrum.{u}) :
    (shiftEquiv e s).functor.obj ((transfer e).obj A) ≅ (transfer e).obj (F.obj A) :=
  e.functor.mapIso (s.functor.mapIso (e.unitIso.symm.app (stableLocalization.obj A)) ≪≫
    (a.symm.app A))

variable [MonoidalCategory Ho.{u}]

def compat : Prop :=
  ∀ X, Nonempty (tensorLeft ((shiftEquiv e s).functor.obj X) ≅
    tensorLeft X ⋙ (shiftEquiv e s).functor)

lemma shiftIff (h : compat e s) (X : Ho.{u}) :
    (tensorLeft ((shiftEquiv e s).functor.obj X)).IsEquivalence ↔
    (tensorLeft X).IsEquivalence := by
  rw [Functor.isEquivalence_iff_of_iso (h X).some]
  exact ⟨fun _ => Functor.isEquivalence_of_comp_right _ (shiftEquiv e s).functor,
    fun _ => by infer_instance⟩

lemma allSpheres
    (a : forwardShiftFunctor ⋙ stableLocalization ≅ stableLocalization ⋙ s.functor)
    (unit : ∀ A : ConvenientSpectrum.{u}, A.obj = sphereSpectrum →
      Nonempty ((transfer e).obj A ≅ 𝟙_ Ho.{u}))
    (h : compat e s)
    (n : ℕ) (A : ConvenientSpectrum.{u}) (ha : A.obj = sphereSpectrum) (j : ℤ) :
    (tensorLeft ((suspensions e s n).functor.obj
      ((transfer e).obj (convenientShift j A)))).IsEquivalence := by
  have iter (m : ℕ) (X : Ho.{u}) :
      (tensorLeft ((suspensions e s m).functor.obj X)).IsEquivalence ↔
        (tensorLeft X).IsEquivalence := by
    induction m generalizing X with
    | zero => exact Iff.rfl
    | succ m ih => exact (ih _).trans (shiftIff e s h X)
  rw [iter]
  let P (k : ℤ) := (tensorLeft ((transfer e).obj (convenientShift k A))).IsEquivalence
  have step (k : ℤ) : P (k+1) ↔ P k := by
    let b := compareShift e s a (convenientShift k A) ≪≫
      (transfer e).mapIso (eqToIso (forwardShift_convenientShift A k))
    exact (Functor.isEquivalence_iff_of_iso ((tensoringLeft _).mapIso b.symm)).trans
      (shiftIff e s h _)
  have base : P 0 := by
    exact Functor.isEquivalence_of_iso ((leftUnitorNatIso Ho.{u}).symm ≪≫
      (tensoringLeft _).mapIso (unit A ha).some.symm)
  change P j
  induction j using Int.induction_on with
  | zero => exact base
  | succ k ih => exact (step _).mpr ih
  | pred k ih => exact (step _).mp (by simpa using ih)

end

open ConvolutionSpec OrthogonalSpec OrthogonalComparison Enriched
open scoped OnePoint
abbrev two : Spaces.Objects.{u} := ⟨Triangles.S0, Triangles.sphereSeq.property 0⟩

lemma sphereFree (U : Sp.{u})
    (b : ∀ n, homSpace.{u} 0 n ≃ₜ U.val.level n)
    (base : ∀ n, b n ⟨∞⟩ = (U.val.level n).point)
    (act : ∀ m n (j : J m n) k, U.val.act j (b m ⟨k⟩) = b n ⟨compose j k⟩) :
    Nonempty (F two 0 ≅ U) := by
  let : DiscreteTopology two.{u}.val := inferInstanceAs (DiscreteTopology (ULift.{u} Bool))
  let t : BasedMap two.val (U.val.level 0) :=
    ⟨⟨fun x : ULift.{u} Bool => if x.down then b 0 ⟨unit 0⟩ else (U.val.level 0).point,
      continuous_of_discreteTopology⟩,rfl⟩
  let p : Map (F two 0) U := freeLift t
  let q : Map U (F two 0) := {
    level n := ⟨⟨fun x => cell two ((b n).symm x).down ⟨true⟩,
      (cellQ two).continuous.comp
        ((Homeomorph.ulift.continuous.comp (b n).symm.continuous).prodMk continuous_const)⟩,by
      change cell two ((b n).symm (U.val.level n).point).down ⟨true⟩ = _
      erw [← base n, Homeomorph.symm_apply_apply]
      exact cellBase _ _ _ (.inl rfl)⟩
    natural := by
      intro m n j x
      obtain ⟨⟨k⟩,rfl⟩ := (b m).surjective x
      change cell two ((b n).symm (U.val.act j _)).down ⟨true⟩ =
        (free 0 two).act j (cell two ((b m).symm _).down ⟨true⟩)
      erw [act, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
      rfl }
  have pos (n) (j : J 0 n) : p.level n (cell two j ⟨true⟩) = b n ⟨j⟩ := by
    change U.val.act j (b 0 ⟨unit 0⟩) = _
    rw [act, compose_unit]
  have inv (n) (j : J 0 n) : q.level n (b n ⟨j⟩) = cell two j ⟨true⟩ := by
    change cell two ((b n).symm _).down ⟨true⟩ = _
    erw [Homeomorph.symm_apply_apply]
  refine ⟨⟨p,q,?_,?_⟩⟩
  · apply Map.ext; funext n; apply BasedMap.ext; intro x
    change q.level n (p.level n x) = x
    obtain ⟨⟨j,⟨y⟩⟩,rfl⟩ := (cellQ two).surjective x
    cases y
    · have h : cell two j ⟨false⟩ = ((F two 0).val.level n).point := cellBase two j _ (.inr rfl)
      exact (congrArg (fun y => q.level n (p.level n y)) h).trans
        ((congrArg (q.level n).hom (p.level n).point_eq).trans ((q.level n).point_eq.trans h.symm))
    · rw [pos,inv]
  · apply Map.ext; funext n; apply BasedMap.ext; intro x
    change p.level n (q.level n x) = x
    obtain ⟨⟨j⟩,rfl⟩ := (b n).surjective x
    rw [inv,pos]

open HomotopicalAlgebra
lemma transferUnit [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    [(cofibrantObjects Sp.{u}).IsMonoidal] [MonoidalCategory Ho.{u}]
    [(CofibrantObject.ι ⋙ orthQ.{u}).Monoidal]
    (e : stableCategory.{u} ≌ Ho.{u})
    (t : orthQ ⋙ e.inverse ≅ OrthogonalSpec.restriction ⋙ stableLocalization)
    (a : F two 0 ≅ 𝟙_ Sp.{u}) (A : ConvenientSpectrum.{u}) (h : A.obj = sphereSpectrum) :
    Nonempty ((transfer e).obj A ≅ 𝟙_ Ho.{u}) := by
  have eq : A = S two := by
    obtain ⟨A,p⟩ := A
    change A = sphereSpectrum at h
    subst A
    rfl
  subst A
  let b : S two ≅ OrthogonalSpec.restriction.obj (𝟙_ Sp.{u}) :=
    (suspensionIso two).some ≪≫ OrthogonalSpec.restriction.mapIso a
  let c : stableLocalization.obj (S two) ≅ e.inverse.obj (orthQ.obj (𝟙_ Sp.{u})) :=
    stableLocalization.mapIso b ≪≫ t.symm.app _
  exact ⟨e.functor.mapIso c ≪≫ e.counitIso.app _ ≪≫
    (Functor.Monoidal.εIso (CofibrantObject.ι ⋙ orthQ)).symm⟩
open LevelSpec StableModelSpec JointGeometry.StableModels
abbrev susp (n : ℕ) :=
  (suspensions stableComparison.{u} stableShiftEquivalence n).functor

section
open Preadditive
variable {C : Type v} [Category.{w} C] [Preadditive C]
variable {D : Type u} [Category.{u} D] [Preadditive D]

lemma outLeft (G : C ⥤ D) [G.IsLeftAdjoint] {A B Z : C} (f : A ⟶ B) (g : B ⟶ Z)
    (h : ∀ W, Function.Exact (fun x : Z ⟶ W => g ≫ x) (fun y : B ⟶ W => f ≫ y))
    (E : D) : Function.Exact (fun x : G.obj Z ⟶ E => G.map g ≫ x)
      (fun y : G.obj B ⟶ E => G.map f ≫ y) := by
  let a := Adjunction.ofIsLeftAdjoint G
  intro y
  change G.map f ≫ y = 0 ↔ ∃ x, G.map g ≫ x = y
  have z : a.homEquiv A E 0 = 0 := by
    rw [a.homEquiv_unit, Functor.map_zero, comp_zero]
  rw [← (a.homEquiv A E).injective.eq_iff, z, a.homEquiv_naturality_left, h _]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨(a.homEquiv Z E).symm x, (a.homEquiv B E).injective ?_⟩
    rw [a.homEquiv_naturality_left, Equiv.apply_symm_apply]
    exact hx
  · rintro ⟨x,rfl⟩
    exact ⟨a.homEquiv Z E x, (a.homEquiv_naturality_left g x).symm⟩

variable [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]

lemma functionRow (G : C ⥤ D) [G.IsLeftAdjoint] {A B Z : C} (f : A ⟶ B) (g : B ⟶ Z)
    (h : ∀ W, Function.Exact (fun x : Z ⟶ W => g ≫ x) (fun y : B ⟶ W => f ≫ y))
    (E T : D) : Function.Exact (rightComp T ((pre (G.map g)).app E))
      (rightComp T ((pre (G.map f)).app E)) := by
  intro y
  change y ≫ (pre (G.map f)).app E = 0 ↔ ∃ x, x ≫ (pre (G.map g)).app E = y
  have z : uncurry (0 : T ⟶ (ihom (G.obj A)).obj E) = 0 := by
    rw [uncurry_eq]
    change (tensorLeft (G.obj A)).map (0 : T ⟶ _) ≫ _ = _
    rw [Functor.map_zero, zero_comp]
  have k := outLeft (G ⋙ tensorRight T) f g h E (uncurry y)
  rw [← uncurry_injective.eq_iff, z, uncurry_pre_app]
  refine k.trans ?_
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨curry x, uncurry_injective ?_⟩
    rw [uncurry_pre_app, uncurry_curry]
    exact hx
  · rintro ⟨x,rfl⟩
    exact ⟨uncurry x, (uncurry_pre_app E x (G.map g)).symm⟩
end

section
open Preadditive
variable [MonoidalCategory Ho.{u}] [SymmetricCategory Ho.{u}] [MonoidalClosed Ho.{u}]
  [Preadditive Ho.{u}]

def dualRow {A B Z : Ho.{u}} (f : A ⟶ B) (g : B ⟶ Z) (E : Ho.{u}) : Prop :=
  ∀ T : Ho.{u}, Function.Exact (rightComp T ((pre g).app (𝟙_ Ho.{u}) ▷ E))
    (rightComp T ((pre f).app (𝟙_ Ho.{u}) ▷ E))

def dualRotations : Prop :=
  ∀ n {A B : ConvenientSpectrum.{u}} (f : A ⟶ B) (E : Ho.{u}),
    let G := transfer stableComparison ⋙ susp n
    let g := G.map (convenientCofiberInclusion f)
    let d := G.map (convenientBoundary f)
    dualRow (G.map f) g E ∧ dualRow g d E ∧ dualRow d (G.map (convenientSuspendedMap f)) E

lemma completeRows (h : dualRotations.{u}) :
    rotatedRows (transfer stableComparison) susp := by
  intro n A B f E
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  obtain ⟨a,b,c⟩ := Triangles.exactness p f
  obtain ⟨r,t,u⟩ := h n f E
  let G := stableComparison.functor ⋙ susp n
  have : G.IsEquivalence := inferInstanceAs
    (stableComparison.functor ⋙ (suspensions stableComparison stableShiftEquivalence n).functor).IsEquivalence
  exact ⟨fun T => ⟨r T, functionRow G _ _ (fun W => (a W).1) E T⟩,
    fun T => ⟨t T, functionRow G _ _ (fun W => (b W).1) E T⟩,
    fun T => ⟨u T, functionRow G _ _ (fun W => (c W).1) E T⟩⟩
end

/-- It suffices to identify stable suspension with tensoring by a fixed object. -/
lemma compatOfTensor [MonoidalCategory Ho.{u}]
    (e : stableCategory.{u} ≌ Ho.{u}) (s : stableCategory.{u} ≌ stableCategory.{u})
    (K : Ho.{u}) (a : (shiftEquiv e s).functor ≅ tensorLeft K) : compat e s :=
  fun X => ⟨(tensoringLeft _).mapIso (a.app X) ≪≫ tensorLeftTensor K X ≪≫
    Functor.isoWhiskerLeft (tensorLeft X) a.symm⟩

namespace Suspension
open Triangles (raw inc bd reflCone)
open TriangleSpec (L)
open JointGeometry.StableExcision.Specs JointGeometry.StableExact.Biproducts
open StableModel LevelModel
abbrev Rst := OrthogonalSpec.restriction.{u}
variable {A B A' B' : ConvenientSpectrum.{u}} {i : A ⟶ B} {j : A' ⟶ B'}

def cm (f : A ⟶ A') (g : B ⟶ B') (w : i ≫ g = f ≫ j) : raw i ⟶ raw j :=
  ⟨cofiberMap f.hom g.hom (congrArg (fun k => k.hom) w)⟩

lemma cmInc (f : A ⟶ A') (g : B ⟶ B') (w : i ≫ g = f ≫ j) :
    inc i ≫ cm f g w = g ≫ inc j :=
  ObjectProperty.hom_ext _ (SpectrumMap.ext fun _ _ => rfl)

open private cofiberBoundary_natural from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

lemma cmBd (f : A ⟶ A') (g : B ⟶ B') (w : i ≫ g = f ≫ j) :
    bd i ≫ suspensionFunctor.map f = cm f g w ≫ bd j :=
  ObjectProperty.hom_ext _ (cofiberBoundary_natural _ _ (congrArg (fun k => k.hom) w))

section
variable [Preadditive (stableCategory.{u})]

lemma shiftZero (A : ConvenientSpectrum.{u}) (h : IsZero (L.obj A)) :
    IsZero (L.obj (convenientSuspension A)) := by
  obtain ⟨e,⟨a⟩,_⟩ := Triangles.suspensionEquivalence.{u}
  exact (e.functor.map_isZero h).of_iso (a.app A)

lemma bdIso (i : A ⟶ B) (h : IsZero (L.obj B)) : IsIso (L.map (bd i)) := by
  have b : (reflCone i).hom ≫ convenientBoundary i = bd i :=
    ObjectProperty.hom_ext _ (spectrumReflectionDesc_fac _ (F := convenientSuspension A) _)
  rw [← b,L.map_comp]
  have d : IsIso (L.map (convenientBoundary i)) := by
    obtain ⟨s,hs⟩ := Triangles.splitBoundary i (h.eq_of_tgt _ _)
    obtain ⟨_,k,_⟩ := Triangles.exactness (inferInstance) i
    refine ⟨s,?_,hs⟩
    apply sub_eq_zero.mp
    obtain ⟨y,hy⟩ := ((k _).2 (L.map (convenientBoundary i) ≫ s - 𝟙 _)).mp (by
      simp [Preadditive.sub_comp,Category.assoc,hs])
    exact hy.symm.trans (by rw [h.eq_of_tgt y 0]; exact zero_comp)
  infer_instance

lemma incIso (i : A ⟶ B) (h : IsZero (L.obj A)) : IsIso (L.map (inc i)) := by
  have b : inc i ≫ (reflCone i).hom = convenientCofiberInclusion i := rfl
  obtain ⟨a,k,_⟩ := Triangles.exactness (inferInstance) i
  have d : IsIso (L.map (convenientCofiberInclusion i)) := by
    obtain ⟨s,hs⟩ := ((a _).1 (𝟙 _)).mp (h.eq_of_src _ _)
    change L.map (convenientCofiberInclusion i) ≫ s = 𝟙 _ at hs
    refine ⟨s,hs,?_⟩
    apply sub_eq_zero.mp
    obtain ⟨y,hy⟩ := ((k _).1 (s ≫ L.map (convenientCofiberInclusion i) - 𝟙 _)).mp (by
      simp [Preadditive.comp_sub,← Category.assoc,hs])
    exact hy.symm.trans (by rw [(shiftZero A h).eq_of_src y 0]; exact comp_zero)
  rw [← b,L.map_comp] at d
  exact IsIso.of_isIso_comp_right _ (L.map (reflCone i).hom)

lemma initialZero {X : Sp.{u}} (h : IsInitial X) : IsZero (L.obj (Rst.obj X)) := by
  rw [IsZero.iff_id_eq_zero,← L.map_id,← localizationMap_constant]
  obtain ⟨z,hz⟩ := orthConcrete.zero X X
  have e : 𝟙 (Rst.obj X) = constantConvenientMap _ _ := by
    rw [← Rst.map_id,h.hom_ext (𝟙 X) z]
    exact ObjectProperty.hom_ext _ (SpectrumMap.ext hz)
  rw [e]
end

lemma coneComparison {X Y Z W : Sp.{u}} {i : X ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ W}
    {j : Z ⟶ W} (sq : IsPushout i f g j) (hi : cof orth i) :
    IsIso (L.map (cm (i := Rst.map i) (j := Rst.map j) (Rst.map f) (Rst.map g)
      (by rw [← Rst.map_comp,← Rst.map_comp,sq.w]))) := by
  have := orthLimits.{u}
  obtain ⟨a,ha,h₀,hh⟩ := liftTrack (U := Rst) orthConcrete orthPowers orthFree
    orthGenerators.some hi (orthData i)
  let : L.{u}.IsLocalization convenientStableEquivalence := inferInstanceAs (convenientStableEquivalence.{u}.Q.IsLocalization _)
  apply Localization.inverts L convenientStableEquivalence
  exact JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence _
    (coneWeak orthConcrete orthPowers sq (orthSquare sq.w) a ha h₀ hh)


open JointGeometry.SpaceCofibers.Specs
lemma coneSquare {A₁ A₂ B₁ B₂ A₃ A₄ B₃ B₄ : ConvenientSpectrum.{u}}
    {i₁ : A₁ ⟶ B₁} {i₂ : A₂ ⟶ B₂} {i₃ : A₃ ⟶ B₃} {i₄ : A₄ ⟶ B₄}
    {a : A₁ ⟶ A₂} {b : B₁ ⟶ B₂} {c : A₁ ⟶ A₃} {d : B₁ ⟶ B₃}
    {e : A₂ ⟶ A₄} {f : B₂ ⟶ B₄} {g : A₃ ⟶ A₄} {h : B₃ ⟶ B₄}
    (p : i₁ ≫ b = a ≫ i₂) (q : i₁ ≫ d = c ≫ i₃)
    (r : i₂ ≫ f = e ≫ i₄) (s : i₃ ≫ h = g ≫ i₄)
    (u : a ≫ e = c ≫ g) (v : b ≫ f = d ≫ h) :
    cm a b p ≫ cm e f r = cm c d q ≫ cm g h s := by
  apply ObjectProperty.hom_ext _
  apply SpectrumMap.ext
  intro n z
  refine Quot.inductionOn z ?_
  rintro (y|⟨t,x⟩)
  · exact congrArg (coneInclusion (i₄.hom.level n))
      (congrArg (fun k => k.hom.level n y) v)
  · exact congrArg (fun w => coneCylinder (i₄.hom.level n) (t,w))
      (congrArg (fun k => k.hom.level n x) u)

section
variable [Preadditive (stableCategory.{u})]
variable {D : Type v} [Category.{w} D] {P Q R S : D ⥤ Sp.{u}}
  (a : P ⟶ Q) (b : P ⟶ R) (c : Q ⟶ S) (d : R ⟶ S)
  (sq : ∀ X, IsPushout (a.app X) (b.app X) (c.app X) (d.app X))
  (ha : ∀ X, cof orth (a.app X))
  (hq : ∀ X, IsZero (L.obj (Rst.obj (Q.obj X))))
  (hr : ∀ X, IsZero (L.obj (Rst.obj (R.obj X))))

def arrow {P Q : D ⥤ Sp.{u}} (a : P ⟶ Q) {X Y : D} (f : X ⟶ Y) :=
  cm (i := Rst.map (a.app X)) (j := Rst.map (a.app Y)) (Rst.map (P.map f))
    (Rst.map (Q.map f)) (by rw [← Rst.map_comp,← Rst.map_comp,a.naturality])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
include sq ha hq hr in
lemma suspensionSquare :
    Nonempty ((P ⋙ Rst ⋙ suspensionFunctor ⋙ L) ≅ (S ⋙ Rst ⋙ L)) := by
  let m (X : D) := cm (i := Rst.map (a.app X)) (j := Rst.map (d.app X))
    (Rst.map (b.app X)) (Rst.map (c.app X))
    (by rw [← Rst.map_comp,← Rst.map_comp,(sq X).w])
  let l (X : D) := bd (Rst.map (a.app X))
  let r (X : D) := inc (Rst.map (d.app X))
  have il (X : D) : IsIso (L.map (l X)) := bdIso _ (hq X)
  have ir (X : D) : IsIso (L.map (r X)) := incIso _ (hr X)
  have im (X : D) : IsIso (L.map (m X)) := coneComparison (sq X) (ha X)
  refine ⟨NatIso.ofComponents (fun X =>
    (asIso (L.map (l X))).symm ≪≫ asIso (L.map (m X)) ≪≫ (asIso (L.map (r X))).symm) ?_⟩
  intro X Y f
  have t : l X ≫ suspensionFunctor.map (Rst.map (P.map f)) = arrow a f ≫ l Y :=
    cmBd _ _ _
  have u : r X ≫ arrow d f = Rst.map (S.map f) ≫ r Y := cmInc _ _ _
  have v : arrow a f ≫ m Y = m X ≫ arrow d f :=
    coneSquare _ _ _ _ (by rw [← Rst.map_comp,← Rst.map_comp,b.naturality])
      (by rw [← Rst.map_comp,← Rst.map_comp,c.naturality])
  have := il Y
  have := il X
  have := ir Y
  have := ir X
  simp only [Functor.comp_map, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom]
  rw [← cancel_epi (L.map (l X)), ← cancel_mono (L.map (r Y))]
  simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id,IsIso.hom_inv_id_assoc]
  rw [← Category.assoc,← L.map_comp,t,L.map_comp,Category.assoc,IsIso.hom_inv_id_assoc,
    ← L.map_comp,v,L.map_comp,← L.map_comp (Rst.map (S.map f)),← u,L.map_comp,
    IsIso.inv_hom_id_assoc]
end

open DerivedSmash
section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
  [MonoidalClosed Sp.{u}] [(cofibrantObjects Sp.{u}).IsMonoidal]

abbrev ct (A : Sp.{u}) := CofibrantObject.ι ⋙ tensorLeft A
def arr {A B : Sp.{u}} (f : A ⟶ B) : ct A ⟶ ct B :=
  Functor.whiskerLeft CofibrantObject.ι ((tensoringLeft _).map f)

set_option maxHeartbeats 900000 in
lemma tensorSuspension (hw : weakEquivalences Sp.{u} = orthWeak)
    (hc : cofibrations Sp.{u} = cof orth) (box : BoxLaw Sp.{u}) :
    ∃ K : CofibrantObject Sp.{u},
      Nonempty ((CofibrantObject.ι ⋙ Rst ⋙ suspensionFunctor ⋙ L) ≅
        (ct K.obj ⋙ Rst ⋙ L)) := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let O := ⊥_ Sp.{u}
  let z := (orthConcrete.zero (𝟙_ Sp.{u}) O).choose
  let m := MorphismProperty.factorizationData (cofibrations Sp) (trivialFibrations Sp) z
  let k := pushout.inr m.i z
  have sq : IsPushout m.i z (pushout.inl _ _) k := IsPushout.of_hasPushout _ _
  have ho : IsCofibrant O := by
    rw [isCofibrant_iff_of_isInitial (𝟙 O) initialIsInitial]
    infer_instance
  have hu : IsCofibrant (𝟙_ Sp.{u}) := (cofibrantObjects Sp.{u}).prop_unit
  have hi : Cofibration m.i := by infer_instance
  have hm := isCofibrant_of_cofibration m.i
  have hk : Cofibration k := (cofibration_iff _).mpr
    ((cofibrations Sp).of_isPushout sq.flip ((cofibration_iff _).mp hi))
  have := isCofibrant_of_cofibration k
  let K := CofibrantObject.mk (pushout m.i z)
  let l : ct (𝟙_ Sp.{u}) ≅ CofibrantObject.ι :=
    Functor.isoWhiskerLeft _ (leftUnitorNatIso _)
  refine ⟨K, ?_⟩
  have h : Nonempty ((ct (𝟙_ Sp.{u}) ⋙ Rst ⋙ suspensionFunctor ⋙ L) ≅
      (ct K.obj ⋙ Rst ⋙ L)) := by
    apply suspensionSquare (arr m.i) (arr z) (arr (pushout.inl m.i z)) (arr k)
    · exact fun X => sq.map (tensorRight X.obj)
    · intro X
      rw [← hc]
      exact (cofibration_iff _).mp ((rightTensor box X.obj X.property m.i hi).1)
    · intro X
      have w := brownLeft _ (rightTensor box X.obj X.property) m.p (by infer_instance)
      rw [weakEquivalence_iff, hw] at w
      let : L.{u}.IsLocalization convenientStableEquivalence :=
        inferInstanceAs (convenientStableEquivalence.{u}.Q.IsLocalization _)
      have : IsIso (L.map (Rst.map ((tensorRight X.obj).map m.p))) :=
        Localization.inverts L convenientStableEquivalence _ w
      exact (initialZero (IsInitial.isInitialObj (tensorRight X.obj) O initialIsInitial)).of_iso
        (asIso (L.map (Rst.map ((tensorRight X.obj).map m.p))))
    · exact fun X => initialZero (IsInitial.isInitialObj (tensorRight X.obj) O initialIsInitial)
  exact ⟨Functor.isoWhiskerRight l.symm _ ≪≫ h.some⟩

variable [MonoidalCategory Ho.{u}] [(CofibrantObject.ι ⋙ orthQ.{u}).Monoidal]

set_option maxHeartbeats 1000000 in
lemma stableSuspension (hw : weakEquivalences Sp.{u} = orthWeak)
    (hc : cofibrations Sp.{u} = cof orth) (box : BoxLaw Sp.{u}) :
    compat stableComparison.{u} stableShiftEquivalence := by
  let : orthQ.{u}.IsLocalization (weakEquivalences Sp) := by
    rw [hw]
    infer_instance
  obtain ⟨K,⟨h⟩⟩ := tensorSuspension hw hc box
  let e := stableComparison.{u}
  let s := stableShiftEquivalence.{u}
  let F := CofibrantObject.ι ⋙ orthQ.{u}
  let t : orthQ ⋙ e.inverse ≅ Rst ⋙ L := Localization.fac _ invertRestriction orthQ
  let b : suspensionFunctor ⋙ L ≅ L ⋙ s.functor :=
    JointGeometry.StableModels.SuspensionStableComparison.suspensionLocalizationIso.{u}.some ≪≫
      stableShiftEquivalence_forward.{u}.some
  let r : Rst ⋙ L ⋙ e.functor ≅ orthQ :=
    Functor.isoWhiskerRight t.symm e.functor ≪≫ Functor.isoWhiskerLeft orthQ e.counitIso
  let a : orthQ ⋙ (shiftEquiv e s).functor ≅ Rst ⋙ suspensionFunctor ⋙ L ⋙ e.functor :=
    Functor.isoWhiskerRight t (s.functor ⋙ e.functor) ≪≫
      Functor.isoWhiskerLeft Rst (Functor.isoWhiskerRight b.symm e.functor)
  let c : F ⋙ (shiftEquiv e s).functor ≅ F ⋙ tensorLeft (F.obj K) :=
    Functor.isoWhiskerLeft CofibrantObject.ι a ≪≫ Functor.isoWhiskerRight h e.functor ≪≫
      Functor.isoWhiskerLeft (ct K.obj) r ≪≫ (Functor.Monoidal.commTensorLeft F K).symm
  exact compatOfTensor e s (F.obj K)
    (Localization.liftNatIso F (weakEquivalences (CofibrantObject Sp))
      (F ⋙ (shiftEquiv e s).functor) (F ⋙ tensorLeft (F.obj K)) _ _ c)

end
end Suspension

namespace ExactPairs
open TriangleSpec (L)
section
variable {C : Type v} [Category.{w} C] [Preadditive C]
  {A B D : C} (f : A ⟶ B) (g : B ⟶ D)

def out : Prop :=
  ∀ T : C, Function.Exact (fun x : D ⟶ T => g ≫ x) (fun y : B ⟶ T => f ≫ y)
def into : Prop :=
  ∀ T : C, Function.Exact (fun x : T ⟶ A => x ≫ f) (fun y : T ⟶ B => y ≫ g)
def both : Prop := out f g ∧ into f g

lemma outToIn (h : out f g) (k : ∃ (Z : C) (q : B ⟶ Z), both f q) : into f g := by
  obtain ⟨Z,q,l,r⟩ := k
  have z : f ≫ q = 0 := (l Z q).mpr ⟨𝟙 _,Category.comp_id _⟩
  obtain ⟨u,hu⟩ := (h Z q).mp z
  change g ≫ u = q at hu
  have w : f ≫ g = 0 := (h D g).mpr ⟨𝟙 _,Category.comp_id _⟩
  intro T y
  change y ≫ g = 0 ↔ ∃ x, x ≫ f = y
  constructor
  · intro hy
    apply (r T y).mp
    change y ≫ q = 0
    rw [← hu,← Category.assoc,hy,zero_comp]
  · rintro ⟨x,rfl⟩
    rw [Category.assoc,w,comp_zero]

lemma inToOut (h : into f g) (k : ∃ (Z : C) (q : Z ⟶ B), both q g) : out f g := by
  obtain ⟨Z,q,l,r⟩ := k
  have z : q ≫ g = 0 := (r Z q).mpr ⟨𝟙 _,Category.id_comp _⟩
  obtain ⟨u,hu⟩ := (h Z q).mp z
  change u ≫ f = q at hu
  have w : f ≫ g = 0 := (h A f).mpr ⟨𝟙 _,Category.id_comp _⟩
  intro T y
  change f ≫ y = 0 ↔ ∃ x, g ≫ x = y
  constructor
  · intro hy
    apply (l T y).mp
    change q ≫ y = 0
    rw [← hu,Category.assoc,hy,comp_zero]
  · rintro ⟨x,rfl⟩
    rw [← Category.assoc,w,zero_comp]
end
section
variable {C : Type v} [Category.{w} C] [Preadditive C] {A B Z A' B' Z' : C}
  {f : A ⟶ B} {g : B ⟶ Z} {f' : A' ⟶ B'} {g' : B' ⟶ Z'}

lemma move (a : A ≅ A') (b : B ≅ B') (c : Z ≅ Z')
    (s : f ≫ b.hom = a.hom ≫ f') (t : g ≫ c.hom = b.hom ≫ g')
    (h : both f g) : both f' g' := by
  obtain ⟨p,_⟩ := Triangles.additive.{0}
  refine ⟨fun T => Triangles.transportOut a b c s t T (h.1 T),?_⟩
  intro T y
  change y ≫ g' = 0 ↔ ∃ x, x ≫ f' = y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := (h.2 T (y ≫ b.inv)).mp (by
      change (y ≫ b.inv) ≫ g = 0
      rw [← cancel_mono c.hom,Category.assoc,t,Category.assoc,Iso.inv_hom_id_assoc,hy,zero_comp])
    change x ≫ f = y ≫ b.inv at hx
    exact ⟨x ≫ a.hom, by rw [Category.assoc,← s,← Category.assoc,hx,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩
  · rintro ⟨x,rfl⟩
    have h0 : f' ≫ g' = 0 := (Triangles.transportOut a b c s t Z' (h.1 Z') g').mpr
      ⟨𝟙 _,Category.comp_id _⟩
    rw [Category.assoc,h0,comp_zero]

variable {D : Type u} [Category.{u} D] [Preadditive D]
lemma mapBoth (G : C ⥤ D) [G.IsEquivalence] (h : both f g) : both (G.map f) (G.map g) := by
  refine ⟨outLeft G f g h.1,?_⟩
  let a := Adjunction.ofIsRightAdjoint G
  intro T y
  change y ≫ G.map g = 0 ↔ ∃ x, x ≫ G.map f = y
  have z : (a.homEquiv T Z).symm 0 = 0 := by
    rw [a.homEquiv_counit,Functor.map_zero,zero_comp]
  rw [← (a.homEquiv T Z).symm.injective.eq_iff,z,a.homEquiv_naturality_right_symm,h.2 _]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨a.homEquiv T A x,(a.homEquiv T B).symm.injective ?_⟩
    rw [a.homEquiv_naturality_right_symm,Equiv.symm_apply_apply]
    exact hx
  · rintro ⟨x,rfl⟩
    exact ⟨(a.homEquiv T A).symm x,(a.homEquiv_naturality_right_symm x f).symm⟩
end

section
variable [Preadditive (stableCategory.{u})]
lemma pairBoth {A B Z : stableCategory.{u}} {f : A ⟶ B} {g : B ⟶ Z}
    (h : TriangleSpec.pair f g) : both f g :=
  ⟨fun T => (h T).1,fun T => (h T).2⟩
end

variable [Preadditive Ho.{u}]
omit [Preadditive Ho.{u}] in
lemma represent {A B : Ho.{u}} (f : A ⟶ B) (G : stableCategory.{u} ⥤ Ho.{u})
    [G.IsEquivalence] :
    ∃ (X Y : ConvenientSpectrum.{u}) (k : X ⟶ Y) (a : G.obj (L.obj X) ≅ A)
      (b : G.obj (L.obj Y) ≅ B), G.map (L.map k) ≫ b.hom = a.hom ≫ f := by
  let a := G.objObjPreimageIso A
  let b := G.objObjPreimageIso B
  obtain ⟨X,Y,k,s,t,h⟩ := Triangles.strictRepresentative (G.preimage (a.hom ≫ f ≫ b.inv))
  refine ⟨X,Y,k,G.mapIso s ≪≫ a,G.mapIso t.symm ≪≫ b,?_⟩
  simp [h,Category.assoc]

lemma next {A B : Ho.{u}} (f : A ⟶ B) : ∃ (Z : Ho.{u}) (g : B ⟶ Z), both f g := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let G := stableComparison.{u}.functor
  obtain ⟨X,Y,k,a,b,h⟩ := represent f G
  let q := G.map (L.map (convenientCofiberInclusion k))
  refine ⟨_,b.inv ≫ q,move a b (Iso.refl _) h ?_ (mapBoth G
    (pairBoth (Triangles.exactness p k).1))⟩
  change q ≫ 𝟙 _ = _
  rw [Category.comp_id,Iso.hom_inv_id_assoc]

lemma prev {A B : Ho.{u}} (g : A ⟶ B) : ∃ (Z : Ho.{u}) (f : Z ⟶ A), both f g := by
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  obtain ⟨s,⟨b⟩,_⟩ := Triangles.suspensionEquivalence.{u}
  let G := stableComparison.{u}.functor
  let F := s.inverse ⋙ G
  let t : suspensionFunctor ⋙ L ⋙ F ≅ L ⋙ G :=
    Functor.isoWhiskerRight b F ≪≫
      Functor.isoWhiskerLeft L (Functor.isoWhiskerRight s.unitIso.symm G)
  obtain ⟨X,Y,k,a,c,h⟩ := represent g G
  let q := F.map (L.map (convenientBoundary k))
  refine ⟨_,q ≫ (t.app X ≪≫ a).hom,move (Iso.refl _) (t.app X ≪≫ a) (t.app Y ≪≫ c)
    (Category.id_comp _).symm ?_ (mapBoth F (pairBoth (Triangles.exactness p k).2.2))⟩
  change (suspensionFunctor ⋙ L ⋙ F).map k ≫ t.hom.app Y ≫ c.hom =
    (t.hom.app X ≫ a.hom) ≫ g
  rw [← Category.assoc,t.hom.naturality,Category.assoc,Category.assoc,← h]
  rfl

variable [MonoidalCategory Ho.{u}] [SymmetricCategory Ho.{u}] [MonoidalClosed Ho.{u}]

/-- Use the rotation preceding the second map to test exactness by maps out.
This is preserved by smashing, by adjunction. Complete the first map of the
smashed pair to switch back to maps in. -/
lemma dualExact {A B Z : Ho.{u}} {f : A ⟶ B} {g : B ⟶ Z} (h : out f g)
    (E : Ho.{u}) : dualRow f g E := by
  let r := (pre g).app (𝟙_ Ho.{u})
  let t := (pre f).app (𝟙_ Ho.{u})
  have i : into r t := functionRow (𝟭 Ho.{u}) f g h (𝟙_ Ho.{u})
  have o := inToOut r t i (prev t)
  have k : out (r ▷ E) (t ▷ E) := outLeft (tensorRight E) r t o
  exact outToIn _ _ k (next (r ▷ E))

theorem rotations : dualRotations.{u} := by
  intro n A B f E
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  obtain ⟨a,b,c⟩ := Triangles.exactness p f
  let G := stableComparison.functor ⋙ susp n
  have : G.IsEquivalence := inferInstanceAs
    (stableComparison.functor ⋙ (suspensions stableComparison stableShiftEquivalence n).functor).IsEquivalence
  exact ⟨dualExact (mapBoth G (pairBoth a)).1 E,dualExact (mapBoth G (pairBoth b)).1 E,
    dualExact (mapBoth G (pairBoth c)).1 E⟩

end ExactPairs

set_option maxHeartbeats 1000000 in
theorem result : DualTestSpec.result.{u} := by
  obtain ⟨M,T,B,C,I,d,b,hb,ha,hm,hw,hc,_,_,H,J,K,R,a,_,_,_,rep,_⟩ :=
    DerivedSmash.result.{u}
  let cl : MonoidalClosed Ho.{u} := ⟨fun X =>
    ⟨R (rep X).choose, (a (rep X).choose).ofNatIsoLeft
      ((tensoringLeft _).mapIso (rep X).choose_spec.some)⟩⟩
  let t : orthQ ⋙ stableComparison.inverse ≅ OrthogonalSpec.restriction ⋙ stableLocalization :=
    Localization.fac _ invertRestriction orthQ
  refine ⟨M,T,B,C,I,d,b,hb,ha,hm,hw,hc,H,J,K,cl,stableComparison,⟨t⟩,naturality,?_⟩
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let add := Preadditive.ofFullyFaithful stableComparison.{u}.fullyFaithfulInverse
  have co := Suspension.stableSuspension hw hc (DerivedSmash.boxOfDay hw hc d hm)
  have ex := ExactPairs.rotations.{u}
  let α := Classical.choice stableShiftEquivalence_forward.{u}
  let β := Classical.choice
    JointGeometry.StableModels.SuspensionStableComparison.suspensionLocalizationIso.{u} ≪≫ α
  have unit := transferUnit stableComparison t (sphereFree _ b hb ha).some
  refine inductionStep _ susp (Iso.refl _) ?_ ?_
    (allSpheres _ _ α unit co) (completeRows ex)
  · intro n X h
    exact (susp n).map_isZero h
  · intro n A
    exact (susp n).mapIso (compareShift _ _ β A)

end IndexGeometry.TOP05.DualTest
