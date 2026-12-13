import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingCore
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotKan
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotMappingCore
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.MappingCore SSet

variable {A B C T U J : SSet.{u}}

theorem exponentials : MappingCore.Expected.exponentials.{u} :=
  ⟨fun _ _ _ => inferInstance, fun _ _ _ => inferInstance⟩

def pairOver {f : A ⟶ C} {g : B ⟶ C} (a : T ⟶ A) (b : T ⟶ B)
    (h : a ≫ f = b ≫ g) : T ⟶ fiberProduct f g where
  app n := ↾fun t => ⟨(a.app n t, b.app n t), ConcreteCategory.congr_hom (NatTrans.congr_app h n) t⟩
  naturality := by
    intro n m i
    ext t
    apply Subtype.ext; apply Prod.ext
    · exact NatTrans.naturality_apply a i t
    · exact NatTrans.naturality_apply b i t

lemma over_ext {f : A ⟶ C} {g : B ⟶ C} {a b : T ⟶ fiberProduct f g}
    (h : a ≫ first _ _ = b ≫ first _ _) (k : a ≫ second _ _ = b ≫ second _ _) : a = b := by
  ext n t
  apply Subtype.ext; apply Prod.ext
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) t
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app k n) t

lemma end_uncurry (p : T ⟶ Mapping Δ[1] C) (i : Fin 2) :
    atEnd i T ≫ uncurry p = p ≫ evalAt C 1 i := by
  have h := uncurry_natural_left p (𝟙 (Mapping Δ[1] C))
  rw [Category.comp_id] at h
  rw [h, ← Category.assoc]
  rfl

lemma end_condition {a : T ⟶ A} {p : T ⟶ Mapping Δ[1] C} {f g : A ⟶ C} :
    a ≫ ends f g = p ≫ ends (evalAt C 1 0) (evalAt C 1 1) ↔
    atEnd 0 T ≫ uncurry p = a ≫ f ∧ atEnd 1 T ≫ uncurry p = a ≫ g := by
  rw [end_uncurry, end_uncurry]
  constructor
  · intro h
    exact ⟨congrArg (· ≫ fst _ _) h.symm, congrArg (· ≫ snd _ _) h.symm⟩
  · rintro ⟨h,k⟩
    exact CartesianMonoidalCategory.hom_ext _ _ h.symm k.symm

lemma condition {f g : A ⟶ C} (p : T ⟶ paths f g) :
    atEnd 0 T ≫ uncurry (p ≫ second _ _) = (p ≫ first _ _) ≫ f ∧
    atEnd 1 T ≫ uncurry (p ≫ second _ _) = (p ≫ first _ _) ≫ g := by
  apply end_condition.mp
  ext n t
  · exact congrArg Prod.fst (p.app n t).property
  · exact congrArg Prod.snd (p.app n t).property

def makePath {f g : A ⟶ C} (a : T ⟶ A) (h : Δ[1] ⊗ T ⟶ C)
    (e : atEnd 0 T ≫ h = a ≫ f ∧ atEnd 1 T ≫ h = a ≫ g) : T ⟶ paths f g :=
  pairOver a (curry h) (end_condition.mpr (by rw [uncurry_curry]; exact e))

def spanEquiv (T : SSet.{u}) (f : A ⟶ C) (g : B ⟶ C) :
    (T ⟶ pathPullback f g) ≃ SpanData T f g where
  toFun p := ⟨(p ≫ first _ _ ≫ fst A B, p ≫ first _ _ ≫ snd A B,
    uncurry (p ≫ second _ _)), condition p⟩
  invFun z := makePath (CartesianMonoidalCategory.lift z.val.1 z.val.2.1) z.val.2.2 z.property
  left_inv p := by
    apply over_ext
    · rfl
    · exact curry_uncurry (p ≫ second _ _)
  right_inv z := by
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact uncurry_curry z.val.2.2

lemma kanOfExtensions {X : SSet.{u}}
    (h : ∀ {T U : SSet.{u}} (i : T ⟶ U), anodyneExtensions i →
      ∀ p : T ⟶ X, ∃ q : U ⟶ X, i ≫ q = p) : X.KanComplex := by
  apply (isFibrant_iff _).mpr
  constructor
  rw [modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {p _} _ => ?_⟩
  obtain ⟨q,e⟩ := h _ (anodyneExtensions.horn_ι i) p
  exact ⟨⟨q,e,by subsingleton⟩⟩

lemma extendKan [A.KanComplex] (i : T ⟶ U) (hi : anodyneExtensions i) (p : T ⟶ A) :
    ∃ q : U ⟶ A, i ≫ q = p := by
  have : HasLiftingProperty i (terminal.from A) :=
    hi _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  have sq : CommSq p i (terminal.from A) (terminal.from _) := ⟨by simp⟩
  exact ⟨sq.lift,sq.fac_left⟩

lemma productKan [A.KanComplex] [B.KanComplex] : (A ⊗ B).KanComplex := by
  apply kanOfExtensions
  intro T U i hi p
  obtain ⟨a,ha⟩ := extendKan i hi (p ≫ fst _ _)
  obtain ⟨b,hb⟩ := extendKan i hi (p ≫ snd _ _)
  exact ⟨CartesianMonoidalCategory.lift a b, CartesianMonoidalCategory.hom_ext _ _ ha hb⟩

open GeoVolumeTwo.MotKan in
lemma pathExtension [C.KanComplex] (i : T ⟶ U) (hi : anodyneExtensions i)
    (a b : U ⟶ C) (p : T ⟶ Mapping Δ[1] C)
    (h : atEnd 0 T ≫ uncurry p = i ≫ a) (k : atEnd 1 T ≫ uncurry p = i ≫ b) :
    ∃ q : U ⟶ Mapping Δ[1] C, i ≫ q = p ∧
      atEnd 0 U ≫ uncurry q = a ∧ atEnd 1 U ≫ uncurry q = b := by
  let d := (β_ _ _).hom ≫ both a b
  let r := (pre ∂Δ[1].ι).app C
  have w : i ≫ curry d = p ≫ r := by
    apply uncurry_injective
    unfold r
    rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app]
    apply (cancel_epi (β_ T (∂Δ[1] : SSet)).hom).mp
    apply both_ext
    · exact h.symm
    · exact k.symm
  have : HasLiftingProperty i r :=
    hi _ ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  have sq : CommSq p i r (curry d) := ⟨w.symm⟩
  have e := congrArg uncurry sq.fac_right
  unfold r at e
  rw [uncurry_pre_app, uncurry_curry] at e
  exact ⟨sq.lift,sq.fac_left,congrArg ((ins U 0 ≫ (β_ _ _).hom) ≫ ·) e,
    congrArg ((ins U 1 ≫ (β_ _ _).hom) ≫ ·) e⟩

lemma pathsKan [A.KanComplex] [C.KanComplex] (f g : A ⟶ C) :
    (paths f g).KanComplex := by
  apply kanOfExtensions
  intro T U i hi p
  obtain ⟨a,ha⟩ := extendKan i hi (p ≫ first _ _)
  obtain ⟨q,hq,h,k⟩ := pathExtension i hi (a ≫ f) (a ≫ g) (p ≫ second _ _)
    (by rw [← Category.assoc,ha]; exact (condition p).1)
    (by rw [← Category.assoc,ha]; exact (condition p).2)
  exact ⟨pairOver a q (end_condition.mpr ⟨h,k⟩), over_ext ha hq⟩

theorem pullbacks : MappingCore.Expected.pullbacks.{u} := by
  intro A B C _ _ _ f g
  have : (A ⊗ B).KanComplex := productKan
  exact ⟨pathsKan _ _, fun T => spanEquiv T f g, fun _ _ => rfl⟩

lemma constName (T : SSet.{u}) (F : J ⟶ C) :
    SSet.const (X := T) (Named F) = toUnit _ ≫ name F := by
  rw [show toUnit T = SSet.const (X := T) (Y := 𝟙_ SSet) PUnit.unit from
    SemiCartesianMonoidalCategory.toUnit_unique _ _, SSet.const_comp]
  rfl

lemma prismEnd (F : J ⟶ C) (i : Fin 2) (p : T ⟶ Mapping Δ[1] (Mapping J C)) :
    (J ◁ atEnd i T) ≫ uncurry (uncurry p) = fst J T ≫ F ↔
      atEnd i T ≫ uncurry p = SSet.const (Named F) := by
  rw [← uncurry_natural_left, constName]
  have e : uncurry (toUnit T ≫ name F) = fst J T ≫ F := by
    unfold name
    rw [uncurry_natural_left,uncurry_curry]
    rfl
  rw [← e, uncurry_injective.eq_iff]

def prismEquiv (T : SSet.{u}) (F G : J ⟶ C) :
    (T ⟶ mappingSpace (Named F) (Named G)) ≃ Prism T F G where
  toFun p := ⟨uncurry (uncurry (p ≫ second _ _)), by
    rw [prismEnd,prismEnd]
    have h := condition p
    simp only [SSet.comp_const] at h
    exact h⟩
  invFun z := makePath (toUnit _) (curry z.val) (by
    rw [SSet.comp_const, SSet.comp_const]
    have h := z.property
    rw [← uncurry_curry z.val, ← uncurry_curry (curry z.val), prismEnd, prismEnd] at h
    simpa only [uncurry_curry] using h)
  left_inv p := by
    apply over_ext
    · exact SemiCartesianMonoidalCategory.toUnit_unique _ _
    · change curry (curry (uncurry (uncurry (p ≫ second _ _)))) = _
      rw [curry_uncurry,curry_uncurry]; rfl
  right_inv z := by
    apply Subtype.ext
    change uncurry (uncurry (curry (curry z.val))) = _
    rw [uncurry_curry,uncurry_curry]

theorem diagramMaps : MappingCore.Expected.diagramMaps.{u} := by
  intro J C F G
  refine ⟨fun T => prismEquiv T F G, ?_⟩
  intro T U a p
  change uncurry (uncurry (a ≫ (p ≫ second _ _)) ) =
    _ ≫ uncurry (uncurry (p ≫ second _ _))
  rw [uncurry_natural_left, uncurry_natural_left]

def spaceSimplex (X : Space.{u}) (n : SimplexCategory) :
    CoherentSimplex KanComplex false n where
  ob _ := X
  act _ _ _ _ _ := snd _ _
  inv _ _ _ _ _ h := by contradiction
  natural _ _ _ _ _ _ _ _ := rfl
  unit _ _ _ _ _ _ := rfl
  comp _ _ _ _ _ _ _ _ _ _ _ _ := rfl

theorem spaceObjects : Function.Surjective
    (fun x : Vertex Spaces.{u} => (x.ob 0 : Space.{u})) :=
  fun X => ⟨spaceSimplex X ⦋0⦌,rfl⟩

theorem isoEvaluates {J C : SSet.{u}} {x y : (Mapping J C).HomotopyCategory}
    (f : x ⟶ y) [IsIso f] (j : Vertex J) :
    IsIso ((SSet.mapHomotopyCategory (evaluate C j)).map f) := by infer_instance

lemma diagonalNamed (A : SSet.{u}) (x : Vertex C) :
    (diagonal A C).app _ x = Named (SSet.const (X := A) x) := by
  have h : SSet.const (X := 𝟙_ SSet) x ≫ diagonal A C = name (SSet.const x) := by
    unfold diagonal name
    rw [← curry_natural_left,SSet.comp_const]
    apply congrArg curry
    exact SSet.comp_const (snd A _) x
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit
  simpa [Named] using e

def swap (A T : SSet.{u}) : Δ[1] ⊗ (A ⊗ T) ⟶ A ⊗ (Δ[1] ⊗ T) :=
  (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ T) ≫ (α_ _ _ _).hom

def constantPrism (A T : SSet.{u}) (x y : Vertex C) :
    Prism T (SSet.const (X := A) x) (SSet.const y) ≃ (A ⊗ T ⟶ mappingSpace x y) where
  toFun z := makePath (toUnit _) (swap A T ≫ z.val) (by
    have h := z.property
    exact h)
  invFun p := ⟨(α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ T) ≫ (α_ _ _ _).hom ≫
    uncurry (p ≫ forgetEndpoints x y), by
      have h := condition p
      exact h⟩
  left_inv z := by
    apply Subtype.ext
    dsimp only
    change _ ≫ _ ≫ _ ≫ uncurry (curry (swap A T ≫ z.val)) = _
    rw [uncurry_curry]
    rfl
  right_inv p := by
    apply over_ext
    · exact SemiCartesianMonoidalCategory.toUnit_unique _ _
    · exact curry_uncurry (p ≫ forgetEndpoints x y)

def representIso (e : ∀ T : SSet.{u}, (T ⟶ A) ≃ (T ⟶ B))
    (h : ∀ {T U : SSet.{u}} (a : U ⟶ T) (p : T ⟶ A), e U (a ≫ p) = a ≫ e T p) :
    A ≅ B where
  hom := e A (𝟙 _)
  inv := (e B).symm (𝟙 _)
  hom_inv_id := by
    apply (e A).injective
    rw [h,Equiv.apply_symm_apply,Category.comp_id]
  inv_hom_id := by rw [← h,Category.comp_id,Equiv.apply_symm_apply]

def constantMaps (A : SSet.{u}) (x y : Vertex C) :
    mappingSpace (Named (SSet.const (X := A) x)) (Named (SSet.const (X := A) y)) ≅
      Mapping A (mappingSpace x y) := by
  let e := fun T => (prismEquiv T (SSet.const (X := A) x) (SSet.const y)).trans
    (constantPrism A T x y)
  refine representIso (fun T => (e T).trans ((ihom.adjunction A).homEquiv T _)) ?_
  intro T U a p
  change curry (e U (a ≫ p)) = a ≫ curry (e T p)
  rw [← curry_natural_left]
  apply congrArg curry
  apply over_ext
  · exact SemiCartesianMonoidalCategory.toUnit_unique _ _
  · let r := p ≫ forgetEndpoints _ _
    change curry (swap A U ≫ uncurry (uncurry (a ≫ r))) =
      (A ◁ a) ≫ curry (swap A T ≫ uncurry (uncurry r))
    rw [uncurry_natural_left,uncurry_natural_left,← curry_natural_left]
    rfl

lemma weakPostIso {f : A ⟶ B} (h : Mot.WeakEquivalence f) (e : B ≅ C) :
    Mot.WeakEquivalence (f ≫ e.hom) := by
  obtain ⟨X,Y,i,j,g,hi,hj,w,h₀,hπ⟩ := h
  refine ⟨X,Y,i,e.inv ≫ j,g,hi,?_,by simp [w],h₀,hπ⟩
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) hj

lemma fiberProductSquare (f : A ⟶ C) (g : B ⟶ C) :
    IsPullback (first f g) (second f g) f g := by
  refine IsPullback.mk' ?_ (fun _ _ _ => over_ext) (fun _ a b h => ⟨pairOver a b h,rfl,rfl⟩)
  ext n z
  exact z.property

lemma endsFibration (C : SSet.{u}) [C.KanComplex] :
    Fibration (ends (evalAt C 1 0) (evalAt C 1 1)) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {p b} sq => ?_⟩
  have h := end_condition.mp (show (Λ[_,i].ι ≫ b) ≫ ends (fst C C) (snd C C) =
    p ≫ ends (evalAt C 1 0) (evalAt C 1 1) from sq.w.symm)
  obtain ⟨q,hq,h₀,h₁⟩ := pathExtension _ (anodyneExtensions.horn_ι i)
    (b ≫ fst C C) (b ≫ snd C C) p h.1 h.2
  exact ⟨⟨q,hq,((end_condition (a := b) (p := q) (f := fst C C) (g := snd C C)).mpr ⟨h₀,h₁⟩).symm⟩⟩

lemma endTrivial (C : SSet.{u}) [C.KanComplex] (i : Fin 2) :
    Mot.Kan.Trivial (evalAt C 1 i) := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {p b} sq => ?_⟩
  obtain ⟨H,l,r,_⟩ := MotKan.prism (SSet.boundary n) (terminal.from C) i b
    ((β_ _ _).hom ≫ uncurry p) (terminal.from _) (by simp) (by simp)
    ((end_uncurry p i).trans sq.w)
  refine ⟨⟨curry ((β_ _ _).hom ≫ H),?_,?_⟩⟩
  · apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry]
    exact congrArg ((β_ _ _).hom ≫ ·) r
  · rw [← end_uncurry,uncurry_curry]
    exact l

theorem pathFactorization (C : SSet.{u}) [C.KanComplex] :
    Mot.WeakEquivalence (diagonal Δ[1] C) ∧
    Fibration (ends (evalAt C 1 0) (evalAt C 1 1)) ∧
    diagonal Δ[1] C ≫ ends (evalAt C 1 0) (evalAt C 1 1) = ends (𝟙 C) (𝟙 C) := by
  have h (i : Fin 2) : diagonal Δ[1] C ≫ evalAt C 1 i = 𝟙 C := by
    rw [← end_uncurry,diagonal,uncurry_curry]
    rfl
  refine ⟨(MotKan.weakIso _).mpr (MotKan.sectionIso _ (endTrivial C 0) _ (h 0)),
    endsFibration C, CartesianMonoidalCategory.hom_ext _ _ (h 0) (h 1)⟩

/- The missing long hom in an inner horn of the coherent nerve.
   A flag on which one intermediate vertex is always present factors
   into shorter homs. A flag missing a vertex other than the horn
   index lies in a supplied face. -/
namespace LongHom
variable {n : SimplexCategory} (a b i : Index n)

def cube : SSet.{u} where
  obj m := ULift.{u} {s : Flag n m.unop // Admissible a b s}
  map f := ↾fun s => ⟨⟨s.down.val ∘ f.unop.toOrderHom,
    s.down.property.1.comp f.unop.toOrderHom.monotone,fun t => s.down.property.2 _⟩⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl

def Known {m : SimplexCategory} (s : Flag n m) : Prop :=
  ∃ j, a < j ∧ j < b ∧ ((∀ t, j ∈ s t) ∨ (j ≠ i ∧ ∀ t, j ∉ s t))

def box : (cube.{u} a b).Subcomplex where
  obj _ := {x | Known a b i x.down.val}
  map f := by
    rintro s ⟨j,h,k,hs⟩
    refine ⟨j,h,k,?_⟩
    rcases hs with e|⟨e,d⟩
    · exact Or.inl (fun _ => e _)
    · exact Or.inr ⟨e,fun _ => d _⟩

variable {a b i} (ha : a < i) (hb : i < b)
include ha hb in
def insertAt : cube.{u} a b ⊗ Δ[1] ⟶ cube.{u} a b where
  app m := ↾fun z => ⟨⟨fun t => {j | j ∈ z.1.down.val t ∨
      j = i ∧ stdSimplex.asOrderHom z.2 t = 1}, by
    constructor
    · intro t r h j hj
      rcases hj with e|⟨e,d⟩
      · exact Or.inl (z.1.down.property.1 h e)
      · have l := (stdSimplex.asOrderHom z.2).monotone h
        exact Or.inr ⟨e,le_antisymm (Fin.le_last _) (d ▸ l)⟩
    · intro t
      obtain ⟨u,v,w⟩ := z.1.down.property.2 t
      refine ⟨Or.inl u,Or.inl v,?_⟩
      rintro j (e|⟨rfl,_⟩)
      · exact w e
      · exact ⟨ha.le,hb.le⟩⟩⟩
  naturality := by intros; rfl

include ha hb in
def insertBox : (box.{u} a b i : SSet) ⊗ Δ[1] ⟶ (box.{u} a b i : SSet) :=
  Subcomplex.lift (((box a b i).ι ▷ _) ≫ insertAt ha hb) (by
    intro m _ h
    obtain ⟨z,rfl⟩ := h
    obtain ⟨j,l,r,e⟩ := z.1.property
    refine ⟨j,l,r,?_⟩
    rcases e with d|⟨d,w⟩
    · exact Or.inl (fun t => Or.inl (d t))
    · exact Or.inr ⟨d,fun t h => h.elim (w t) (fun u => d u.1)⟩)

include ha hb in
def insertAll : cube.{u} a b ⟶ (box.{u} a b i : SSet) :=
  Subcomplex.lift (MotKan.endpoint _ 1 ≫ insertAt ha hb) (by
    intro m _ h
    obtain ⟨z,rfl⟩ := h
    exact ⟨i,ha,hb,Or.inl (fun t => Or.inr ⟨rfl,rfl⟩)⟩)

include ha hb in
lemma insertBox_zero :
    MotKan.endpoint _ 0 ≫ insertBox.{u} ha hb = 𝟙 _ := by
  ext m z
  apply Subtype.ext
  apply ULift.ext
  apply Subtype.ext
  funext t
  apply Set.ext
  intro j
  change (j ∈ z.val.down.val t ∨ j = i ∧ (0 : Fin 2) = 1) ↔ j ∈ z.val.down.val t
  simp

include ha hb in
lemma extension [C.KanComplex] (p : (box a b i : SSet) ⟶ C) :
    ∃ q : cube a b ⟶ C, (box a b i).ι ≫ q = p := by
  obtain ⟨H,_,r,_⟩ := MotKan.prism (box a b i) (terminal.from C) 1
    (insertAll ha hb ≫ p) (insertBox ha hb ≫ p) (terminal.from _) (by simp) (by simp) rfl
  refine ⟨MotKan.endpoint _ 0 ≫ H,?_⟩
  calc
    _ = MotKan.endpoint _ 0 ≫ ((box a b i).ι ▷ Δ[1]) ≫ H := rfl
    _ = p := by rw [r,← Category.assoc,insertBox_zero ha hb,Category.id_comp]

include ha hb in
lemma extendAction [B.KanComplex] (p : (box a b i : SSet) ⊗ A ⟶ B) :
    ∃ q : cube a b ⊗ A ⟶ B, ((box a b i).ι ▷ A) ≫ q = p := by
  obtain ⟨q,hq⟩ := extension ha hb (curry ((β_ _ _).hom ≫ p))
  refine ⟨(β_ _ _).hom ≫ uncurry q,?_⟩
  have h := congrArg uncurry hq
  rw [uncurry_natural_left,uncurry_curry] at h
  exact congrArg ((β_ _ _).hom ≫ ·) h

/- The required input can be supplied directly in terms of evaluation on
each flag, avoiding choices of a simplex representing a face. -/
include ha hb in
lemma fillFamilies [B.KanComplex]
    (act : ∀ (m : SimplexCategory) (s : Flag n m), Admissible a b s →
      Known a b i s → A.obj (Opposite.op m) → B.obj (Opposite.op m))
    (nat : ∀ m s h k (l : SimplexCategory) (f : l ⟶ m)
      (h' : Admissible a b (s ∘ f.toOrderHom)) (k' : Known a b i (s ∘ f.toOrderHom)) x,
      act l _ h' k' (A.map f.op x) = B.map f.op (act m s h k x)) :
    ∃ action : ∀ (m : SimplexCategory) (s : Flag n m), Admissible a b s → Family m A B,
      (∀ m s h (l : SimplexCategory) (f : l ⟶ m) (h' : Admissible a b (s ∘ f.toOrderHom)),
        action l _ h' = (stdSimplex.map f ▷ A) ≫ action m s h) ∧
      ∀ m s h k x, run (action m s h) x = act m s h k x := by
  let p : (box a b i : SSet) ⊗ A ⟶ B :=
    { app := fun m => ↾fun z =>
        act m.unop z.1.val.down.val z.1.val.down.property z.1.property z.2
      naturality := by
        intro m l f
        ext z
        exact nat _ _ z.1.val.down.property z.1.property _ f.unop
          ((cube a b).map f z.1.val).down.property
          (((box a b i : SSet.{u}).map f z.1).property) z.2 }
  obtain ⟨q,hq⟩ := extendAction ha hb p
  let flag := fun (m : SimplexCategory) (s : Flag n m) (h : Admissible a b s) =>
    SSet.yonedaEquiv.symm (show (cube.{u} a b).obj (Opposite.op m) from ⟨⟨s,h⟩⟩)
  refine ⟨fun m s h => (flag m s h ▷ A) ≫ q,?_,?_⟩
  · intro m s h l f h'
    rfl
  · intro m s h k x
    let z : (box.{u} a b i : SSet).obj (Opposite.op m) := ⟨⟨⟨s,h⟩⟩,k⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hq (Opposite.op m))
      (show ((box a b i : SSet) ⊗ A).obj (Opposite.op m) from (z,x))

def Supplied {m : SimplexCategory} (i a b : Index n) (s : Flag n m) : Prop :=
  a ≠ 0 ∨ b ≠ Fin.last n.len ∨ Known a b i s

structure Partial (i : Index n) where
  ob : Index n → Space.{u}
  act : ∀ a b m (s : Flag n m), Admissible a b s → Supplied i a b s →
    (ob a).val.obj (Opposite.op m) → (ob b).val.obj (Opposite.op m)
  nat : ∀ a b m s h k (l : SimplexCategory) (f : l ⟶ m)
    (h' : Admissible a b (s ∘ f.toOrderHom)) (k' : Supplied i a b (s ∘ f.toOrderHom)) x,
    act a b l _ h' k' ((ob a).val.map f.op x) = (ob b).val.map f.op (act a b m s h k x)
  unit : ∀ a m s h k x, act a a m s h k x = x
  comp : ∀ a b c m s t r h g d u v w, (∀ j, r j = s j ∪ t j) →
    ∀ x, act a c m r d w x = act b c m t g v (act a b m s h u x)

variable (hi : 0 < i) (hl : i < Fin.last n.len) (P : Partial.{u} i)

include hi hl in
lemma fillPair (a b : Index n) :
    ∃ action : ∀ m (s : Flag n m), Admissible a b s → Family m (P.ob a).val (P.ob b).val,
      (∀ m s h (l : SimplexCategory) (f : l ⟶ m) (h' : Admissible a b (s ∘ f.toOrderHom)),
        action l _ h' = (stdSimplex.map f ▷ _) ≫ action m s h) ∧
      ∀ m s h k x, run (action m s h) x = P.act a b m s h k x := by
  have : (P.ob b).val.KanComplex := (P.ob b).property
  by_cases e : a ≠ 0 ∨ b ≠ Fin.last n.len
  · have k {m} (s : Flag n m) : Supplied i a b s :=
      e.elim Or.inl (fun h => Or.inr (Or.inl h))
    let p : cube a b ⊗ (P.ob a).val ⟶ (P.ob b).val :=
      { app := fun m => ↾fun z =>
          P.act a b m.unop z.1.down.val z.1.down.property (k _) z.2
        naturality := by
          intro m l f
          ext z
          exact P.nat _ _ _ _ z.1.down.property (k _) _ f.unop
            ((cube.{u} a b).map f z.1).down.property (k _) z.2 }
    let flag := fun (m : SimplexCategory) (s : Flag n m) (h : Admissible a b s) =>
      SSet.yonedaEquiv.symm (show (cube.{u} a b).obj (Opposite.op m) from ⟨⟨s,h⟩⟩)
    exact ⟨fun m s h => (flag m s h ▷ _) ≫ p, fun _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl⟩
  push Not at e
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨q,nat,runq⟩ := fillFamilies (A := (P.ob 0).val) (B := (P.ob (Fin.last n.len)).val)
    hi hl (fun m s h k => P.act _ _ m s h (.inr (.inr k)))
    (fun _ _ _ _ _ _ _ _ _ => P.nat _ _ _ _ _ _ _ _ _ _ _)
  refine ⟨q,nat,fun m s h k x => runq m s h ?_ x⟩
  exact k.resolve_left (not_not.mpr rfl) |>.resolve_left (not_not.mpr rfl)

lemma singletonFlag {m} {s : Flag n m} (h : Admissible a a s) (t : Index m) : s t = {a} := by
  ext j
  exact ⟨fun hj => le_antisymm ((h.2 t).2.2 hj).2 ((h.2 t).2.2 hj).1,
    fun e => (show j = a from e).symm ▸ (h.2 t).1⟩

include hi hl in
lemma completePartial :
    ∃ q : ∀ a b m (s : Flag n m), Admissible a b s → Family m (P.ob a).val (P.ob b).val,
      (∀ a b m s h k x, run (q a b m s h) x = P.act a b m s h k x) ∧
      ∃ X : CoherentSimplex KanComplex.{u} false n, X.ob = P.ob ∧ HEq X.act q := by
  choose q hn hr using fillPair hi hl P
  have unit (a : Index n) m s h x : run (q a a m s h) x = x := by
    have k : Supplied i a a s := by
      by_cases e : a = 0
      · exact Or.inr (Or.inl (e ▸ (hi.trans hl).ne))
      exact Or.inl e
    rw [hr _ _ _ _ _ k,P.unit]
  refine ⟨q,hr,⟨P.ob,q,fun _ _ _ _ _ e => by contradiction,hn,
    fun a m s h _ => unit a m s h,?_⟩,rfl,HEq.rfl⟩
  intro a b c m s t r h g d e x
  by_cases u : a = b
  · subst b
    have er : r = t := by
      funext j
      rw [e j,singletonFlag h j,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr (g.2 j).1)]
    subst r
    rw [unit]
  by_cases v : b = c
  · subst c
    have er : r = s := by
      funext j
      rw [e j,singletonFlag g j,Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (h.2 j).2.1)]
    subst r
    rw [unit]
  have l := lt_of_le_of_ne (((h.2 0).2.2 (h.2 0).1).2) u
  have w := lt_of_le_of_ne (((g.2 0).2.2 (g.2 0).1).2) v
  have ks : Supplied i a b s := .inr (.inl (w.trans_le (Fin.le_last _)).ne)
  have kt : Supplied i b c t := .inl (lt_of_le_of_lt (Fin.zero_le _) l).ne'
  have kr : Supplied i a c r := .inr (.inr ⟨b,l,w,.inl (fun j => by
    rw [e j]; exact Or.inl (h.2 j).2.1)⟩)
  rw [hr _ _ _ _ _ kr,hr _ _ _ _ _ ks,hr _ _ _ _ _ kt]
  exact P.comp _ _ _ _ _ _ _ _ _ _ _ _ _ e x

/-- Data supplied on the actual faces of the horn, before closure under composition. -/
def Visible (i : Index n) {m} (s : Flag n m) : Prop :=
  ∃ j, j ≠ i ∧ ∀ t, j ∉ s t

structure Faces (i : Index n) where
  ob : Index n → Space.{u}
  act : ∀ a b m (s : Flag n m), Admissible a b s → Visible i s →
    (ob a).val.obj (Opposite.op m) → (ob b).val.obj (Opposite.op m)
  nat : ∀ a b m s h k (l : SimplexCategory) (f : l ⟶ m)
    (h' : Admissible a b (s ∘ f.toOrderHom)) (k' : Visible i (s ∘ f.toOrderHom)) x,
    act a b l _ h' k' ((ob a).val.map f.op x) = (ob b).val.map f.op (act a b m s h k x)
  unit : ∀ a m s h k x, act a a m s h k x = x
  comp : ∀ a b c m s t r h g d u v w, (∀ j, r j = s j ∪ t j) →
    ∀ x, act a c m r d w x = act b c m t g v (act a b m s h u x)

variable {m : SimplexCategory} {s : Flag n m} {c : Index n}
include hi hl in
lemma shortVisible (h : Admissible a b s) (e : a ≠ 0 ∨ b ≠ Fin.last n.len) : Visible i s := by
  rcases e with d|d
  · exact ⟨0,hi.ne,fun t ht => d (le_antisymm ((h.2 t).2.2 ht).1 (Fin.zero_le _))⟩
  · exact ⟨_,hl.ne',fun t ht => d (le_antisymm (Fin.le_last _) ((h.2 t).2.2 ht).2)⟩

def part (s : Flag n m) (a b : Index n) : Flag n m := fun t => s t ∩ Set.Icc a b

lemma part_ok (h : Monotone s) (l : ∀ t, a ∈ s t) (r : ∀ t, b ∈ s t)
    (e : a ≤ b) : Admissible a b (part s a b) :=
  ⟨fun _ _ u => fun _ z => ⟨h u z.1,z.2⟩,
    fun t => ⟨⟨l t,le_rfl,e⟩,⟨r t,e,le_rfl⟩,fun _ w => w.2⟩⟩

lemma part_join (s : Flag n m) (l : a ≤ b) (r : b ≤ c) (t : Index m) :
    part s a c t = part s a b t ∪ part s b c t := by
  ext j
  simp only [part,Set.mem_inter_iff,Set.mem_Icc,Set.mem_union]
  grind

structure Cut (i a b : Index n) (s : Flag n m) where
  j : Index n
  mem : ∀ t, j ∈ s t
  left : Visible i (part s a j)
  right : Visible i (part s j b)

lemma partVisible (h : Visible i s) (a b : Index n) : Visible i (part s a b) := by
  obtain ⟨j,e,d⟩ := h
  exact ⟨j,e,fun t z => d t z.1⟩

def atStart (h : Admissible a b s) (v : Visible i s) : Cut i a b s :=
  ⟨a,fun t => (h.2 t).1,partVisible v _ _,partVisible v _ _⟩

include hi hl in
lemma hasCut (h : Admissible a b s) (k : Supplied i a b s) : Nonempty (Cut i a b s) := by
  rcases k with e|e|⟨j,l,r,w|⟨e,w⟩⟩
  · exact ⟨atStart h (shortVisible hi hl h (.inl e))⟩
  · exact ⟨atStart h (shortVisible hi hl h (.inr e))⟩
  · exact ⟨⟨j,w,
      shortVisible hi hl (part_ok h.1 (fun t => (h.2 t).1) w l.le)
        (.inr (r.trans_le (Fin.le_last _)).ne),
      shortVisible hi hl (part_ok h.1 w (fun t => (h.2 t).2.1) r.le)
        (.inl (lt_of_le_of_lt (Fin.zero_le _) l).ne')⟩⟩
  · exact ⟨atStart h ⟨j,e,w⟩⟩

variable (F : Faces.{u} i)

lemma Cut.lhs (d : Cut i a b s) (h : Admissible a b s) : Admissible a d.j (part s a d.j) :=
  part_ok h.1 (fun t => (h.2 t).1) d.mem ((h.2 0).2.2 (d.mem 0)).1

lemma Cut.rhs (d : Cut i a b s) (h : Admissible a b s) : Admissible d.j b (part s d.j b) :=
  part_ok h.1 d.mem (fun t => (h.2 t).2.1) ((h.2 0).2.2 (d.mem 0)).2

def via (h : Admissible a b s) (d : Cut i a b s) (x : (F.ob a).val.obj (Opposite.op m)) :=
  F.act d.j b _ _ (d.rhs h) d.right (F.act a d.j _ _ (d.lhs h) d.left x)

lemma via_le (h : Admissible a b s) (d e : Cut i a b s) (l : d.j ≤ e.j) x :
    via F h d x = via F h e x := by
  have w : Visible i (part s d.j e.j) := by
    obtain ⟨j,u,v⟩ := e.left
    exact ⟨j,u,fun t z => v t ⟨z.1,((h.2 0).2.2 (d.mem 0)).1.trans z.2.1,z.2.2⟩⟩
  have mid := part_ok h.1 d.mem e.mem l
  unfold via
  rw [F.comp _ _ _ _ _ _ _ mid (e.rhs h) (d.rhs h) w e.right d.right
        (part_join s l ((h.2 0).2.2 (e.mem 0)).2),
      F.comp _ _ _ _ _ _ _ (d.lhs h) mid (e.lhs h) d.left w e.left
        (part_join s ((h.2 0).2.2 (d.mem 0)).1 l)]

lemma via_eq (h : Admissible a b s) (d e : Cut i a b s) x : via F h d x = via F h e x :=
  (le_total d.j e.j).elim (fun l => via_le F h d e l x) (fun l => (via_le F h e d l x).symm)

lemma via_visible (h : Admissible a b s) (v : Visible i s) (d : Cut i a b s) x :
    via F h d x = F.act a b m s h v x := by
  apply Eq.symm
  apply F.comp
  intro t
  rw [← part_join s ((h.2 0).2.2 (d.mem 0)).1 ((h.2 0).2.2 (d.mem 0)).2]
  exact (Set.inter_eq_self_of_subset_left (h.2 t).2.2).symm

lemma visible_restrict (v : Visible i s) {l : SimplexCategory} (f : l ⟶ m) :
    Visible i (s ∘ f.toOrderHom) := by
  obtain ⟨j,e,d⟩ := v
  exact ⟨j,e,fun _ => d _⟩

def Cut.restrict (d : Cut i a b s) {l : SimplexCategory} (f : l ⟶ m) :
    Cut i a b (s ∘ f.toOrderHom) :=
  ⟨d.j,fun _ => d.mem _,visible_restrict d.left f,visible_restrict d.right f⟩

lemma via_nat (h : Admissible a b s) (d : Cut i a b s) {l : SimplexCategory} (f : l ⟶ m)
    (h' : Admissible a b (s ∘ f.toOrderHom)) (e : Cut i a b (s ∘ f.toOrderHom)) x :
    via F h' e ((F.ob a).val.map f.op x) = (F.ob b).val.map f.op (via F h d x) := by
  rw [via_eq F h' e (d.restrict f)]
  unfold via
  rw [← F.nat _ _ _ _ (d.rhs h) d.right _ f ((d.restrict f).rhs h') (d.restrict f).right,
      ← F.nat _ _ _ _ (d.lhs h) d.left _ f ((d.restrict f).lhs h') (d.restrict f).left]
  rfl

lemma parts_of_union {t r : Flag n m} (h : Admissible a b s) (g : Admissible b c t)
    (e : ∀ j, r j = s j ∪ t j) : part r a b = s ∧ part r b c = t := by
  constructor
  · funext j
    ext z
    change (z ∈ r j ∧ z ∈ Set.Icc a b) ↔ _
    rw [e,Set.mem_union]
    refine ⟨?_,fun u => ⟨Or.inl u,(h.2 j).2.2 u⟩⟩
    rintro ⟨u|u,v⟩
    · exact u
    · rw [le_antisymm v.2 ((g.2 j).2.2 u).1]; exact (h.2 j).2.1
  · funext j
    ext z
    change (z ∈ r j ∧ z ∈ Set.Icc b c) ↔ _
    rw [e,Set.mem_union]
    refine ⟨?_,fun u => ⟨Or.inr u,(g.2 j).2.2 u⟩⟩
    rintro ⟨u|u,v⟩
    · rw [le_antisymm ((h.2 j).2.2 u).2 v.1]; exact (g.2 j).1
    · exact u

include hi hl in
lemma via_unit (h : Admissible a a s) (d : Cut i a a s) x : via F h d x = x := by
  have v := shortVisible hi hl h (or_iff_not_imp_left.mpr (by
    intro e
    rw [not_not.mp e]
    exact (hi.trans hl).ne))
  rw [via_visible F h v,F.unit]

include hi hl in
lemma via_comp {t r : Flag n m} (h : Admissible a b s) (g : Admissible b c t)
    (d : Admissible a c r) (u : Cut i a b s) (v : Cut i b c t) (w : Cut i a c r)
    (e : ∀ j, r j = s j ∪ t j) x :
    via F d w x = via F g v (via F h u x) := by
  by_cases l : a = b
  · subst b
    have er : r = t := by
      funext j
      rw [e j,singletonFlag h j,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr (g.2 j).1)]
    subst r
    rw [via_unit hi hl F h,via_eq F d w v]
  by_cases z : b = c
  · subst c
    have er : r = s := by
      funext j
      rw [e j,singletonFlag g j,Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (h.2 j).2.1)]
    subst r
    rw [via_unit hi hl F g,via_eq F d w u]
  have lab := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 l
  have lbc := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 z
  obtain ⟨ls,rt⟩ := parts_of_union h g e
  subst s t
  have vs := shortVisible hi hl h (.inr (lbc.trans_le (Fin.le_last _)).ne)
  have vt := shortVisible hi hl g (.inl (lt_of_le_of_lt (Fin.zero_le _) lab).ne')
  let cut : Cut i a c r := ⟨b,fun j => ((h.2 j).2.1).1,vs,vt⟩
  rw [via_eq F d w cut,via_visible F h vs,via_visible F g vt]
  rfl

include hi hl in
def closeFaces : Partial i where
  ob := F.ob
  act _ _ _ _ h k := via F h (hasCut hi hl h k).some
  nat _ _ _ _ _ _ _ _ _ _ _ := via_nat F _ _ _ _ _ _
  unit _ _ _ _ _ _ := via_unit hi hl F _ _ _
  comp _ _ _ _ _ _ _ _ _ _ _ _ _ e x := via_comp hi hl F _ _ _ _ _ _ e x

def Fixes (r : n ⟶ n) (s : Flag n m) : Prop := ∀ t, ∀ j ∈ s t, r.toOrderHom j = j

lemma retractFlag (h : Admissible a b s) :
    ∃ r : n ⟶ n, Fixes r s ∧ ∀ j, ∃ t, r.toOrderHom j ∈ s t := by
  classical
  let S : Finset (Index n) := Finset.univ.filter (fun j => ∃ t, j ∈ s t)
  let L (x : Index n) := insert a (S.filter (· ≤ x))
  have ne (x : Index n) : (L x).Nonempty := ⟨a,Finset.mem_insert_self _ _⟩
  let f (x : Index n) := (L x).max' (ne x)
  have fm (x) : f x ∈ L x := Finset.max'_mem _ _
  have mono : Monotone f := by
    intro x y e
    apply Finset.le_max'
    have w := fm x
    simp only [L,Finset.mem_insert,Finset.mem_filter] at w ⊢
    exact w.imp_right (fun l => ⟨l.1,l.2.trans e⟩)
  refine ⟨SimplexCategory.Hom.mk ⟨f,mono⟩,?_,?_⟩
  · intro t x hx
    apply le_antisymm
    · have w := fm x
      simp only [L,Finset.mem_insert,Finset.mem_filter] at w
      exact w.elim (fun e => e.trans_le ((h.2 t).2.2 hx).1) And.right
    · change x ≤ f x
      apply Finset.le_max'
      simp only [L,S,Finset.mem_insert,Finset.mem_filter]
      exact Or.inr ⟨⟨Finset.mem_univ _,t,hx⟩,le_rfl⟩
  · intro j
    change ∃ t, f j ∈ s t
    have w := fm j
    simp only [L,S,Finset.mem_insert,Finset.mem_filter] at w
    exact w.elim (fun e => ⟨0,e.symm ▸ (h.2 0).1⟩) (fun e => e.1.2)

def Missing (i : Index n) (r : n ⟶ n) := ∃ j, j ≠ i ∧ ∀ x, r.toOrderHom x ≠ j

def inHorn (r : n ⟶ n) (d : Missing i r) :
    (horn.{u+1} n.len i : SSet).obj (Opposite.op n) :=
  ⟨stdSimplex.objEquiv.symm r,by
    obtain ⟨j,e,h⟩ := d
    rw [mem_horn_iff,ne_eq,Set.eq_univ_iff_forall]
    intro w
    rcases w j with ⟨x,hx⟩|hx
    · exact h x hx
    · exact e hx⟩

abbrev HornMap (i : Index n) := (horn n.len i : SSet) ⟶ Spaces.{u}
variable (H : HornMap.{u} i)

def simplex (r : n ⟶ n) (d : Missing i r) : CoherentSimplex KanComplex.{u} false n :=
  H.app _ (inHorn r d)

lemma simplex_comp (r p : n ⟶ n) (d : Missing i r) (e : Missing i (p ≫ r)) :
    simplex H (p ≫ r) e = (simplex H r d).restrict p :=
  NatTrans.naturality_apply H p.op (inHorn r d)

include hi hl in
lemma missConst (a : Index n) : Missing i (n.const n a) := by
  by_cases e : a = 0
  · exact ⟨Fin.last _,hl.ne',fun _ => e ▸ (hi.trans hl).ne⟩
  exact ⟨0,hi.ne,fun _ => e⟩

include hi hl in
def objects (a : Index n) : Space.{u} := (simplex H _ (missConst hi hl a)).ob a

include hi hl in
lemma object_eq (r : n ⟶ n) (d : Missing i r) (a : Index n) (e : r.toOrderHom a = a) :
    objects hi hl H a = (simplex H r d).ob a := by
  have w : n.const n a ≫ r = n.const n a := by
    ext : 2; funext j
    exact e
  have u := simplex_comp H r (n.const n a) d (w.symm ▸ missConst hi hl a)
  have eq : simplex H _ (missConst hi hl a) = (simplex H r d).restrict (n.const n a) := by
    refine Eq.trans ?_ u
    congr 1
    exact w.symm
  clear u
  exact congrArg (fun X => X.ob a) eq

abbrev Row (X Y : Space.{u}) (m : SimplexCategory) :=
  X.val.obj (Opposite.op m) → Y.val.obj (Opposite.op m)

def row (X : CoherentSimplex KanComplex.{u} false n) (h : Admissible a b s) :
    Row (X.ob a) (X.ob b) m := run (X.act _ _ _ _ h)

lemma row_congr {X Y : CoherentSimplex KanComplex.{u} false n}
    {a' b' : Index n} {s' : Flag n m} (h : Admissible a b s) (k : Admissible a' b' s')
    (e : X = Y) (ea : a = a') (eb : b = b') (es : s = s') :
    HEq (row X h) (row Y k) := by subst_vars; rfl

lemma fix_image {r : n ⟶ n} (f : Fixes r s) : imageFlag r s = s := by
  funext t
  ext j
  exact ⟨by rintro ⟨l,h,rfl⟩; rwa [f t _ h],fun h => ⟨j,h,f t _ h⟩⟩

lemma compareRows (h : Admissible a b s) {r p : n ⟶ n} (d : Missing i r)
    (e : Missing i p) (f : Fixes p s) (w : p ≫ r = p) :
    HEq (row (simplex H p e) h) (row (simplex H r d) h) := by
  have eq : simplex H p e = (simplex H r d).restrict p := by
    refine Eq.trans ?_ (simplex_comp H r p d (w.symm ▸ e))
    congr 1
    exact w.symm
  rw [eq]
  exact row_congr (admissible_image p h) h rfl (f 0 _ (h.2 0).1) (f 0 _ (h.2 0).2.1)
    (fix_image f)

lemma adapted (h : Admissible a b s) (v : Visible i s) :
    ∃ p : n ⟶ n, Missing i p ∧ Fixes p s ∧ ∀ r : n ⟶ n, Fixes r s → p ≫ r = p := by
  obtain ⟨p,f,k⟩ := retractFlag h
  obtain ⟨j,e,l⟩ := v
  refine ⟨p,⟨j,e,?_⟩,f,?_⟩
  · intro x hx
    obtain ⟨t,ht⟩ := k x
    exact l t (hx ▸ ht)
  · intro r g
    ext : 2
    funext x
    obtain ⟨t,ht⟩ := k x
    exact g t _ ht

lemma moveRow {X Y X' Y' : Space.{u}} (l : X = X') (r : Y = Y') (f : Row X' Y' m) :
    ∃ g : Row X Y m, HEq g f := by subst_vars; exact ⟨_,HEq.rfl⟩

include hi hl in
lemma existsRow (h : Admissible a b s) (v : Visible i s) :
    ∃ g : Row (objects hi hl H a) (objects hi hl H b) m,
      ∀ (r : n ⟶ n) (d : Missing i r), Fixes r s → HEq g (row (simplex H r d) h) := by
  obtain ⟨p,e,f,w⟩ := adapted h v
  obtain ⟨g,l⟩ := moveRow (object_eq hi hl H p e a (f 0 _ (h.2 0).1))
    (object_eq hi hl H p e b (f 0 _ (h.2 0).2.1)) (row (simplex H p e) h)
  exact ⟨g,fun r d k => l.trans (compareRows H h d e f (w r k))⟩

lemma row_nat (X : CoherentSimplex KanComplex.{u} false n) (h : Admissible a b s)
    {l : SimplexCategory} (f : l ⟶ m) (g : Admissible a b (s ∘ f.toOrderHom)) x :
    row X g ((X.ob a).val.map f.op x) = (X.ob b).val.map f.op (row X h x) := by
  unfold row
  rw [X.natural _ _ _ _ h _ f g]
  exact NatTrans.naturality_apply (X.act _ _ _ _ h) f.op
    (show (stdSimplex.obj m ⊗ (X.ob a).val).obj (Opposite.op m) from (stdSimplex.objEquiv.symm (𝟙 m),x))

section
variable {X Y Z X' Y' Z' : Space.{u}}

lemma moveNat {l : SimplexCategory} (α : l ⟶ m)
    {f : Row X Y m} {g : Row X Y l} {f' : Row X' Y' m} {g' : Row X' Y' l}
    (e : X = X') (d : Y = Y') (ef : HEq f f') (eg : HEq g g')
    (h : ∀ x, g' (X'.val.map α.op x) = Y'.val.map α.op (f' x)) :
    ∀ x, g (X.val.map α.op x) = Y.val.map α.op (f x) := by
  cases e; cases d; cases ef; cases eg; exact h

lemma moveUnit {f : Row X X m} {f' : Row X' X' m}
    (e : X = X') (ef : HEq f f') (h : ∀ x, f' x = x) : ∀ x, f x = x := by
  cases e; cases ef; exact h

lemma moveComp {f : Row X Y m} {g : Row Y Z m} {k : Row X Z m}
    {f' : Row X' Y' m} {g' : Row Y' Z' m} {k' : Row X' Z' m}
    (e : X = X') (d : Y = Y') (c : Z = Z') (ef : HEq f f') (eg : HEq g g') (ek : HEq k k')
    (h : ∀ x, k' x = g' (f' x)) : ∀ x, k x = g (f x) := by
  cases e; cases d; cases c; cases ef; cases eg; cases ek; exact h
end

include hi hl in
lemma extractFaces :
    ∃ G : Faces.{u} i, G.ob = objects hi hl H ∧
      ∀ a b m s h k (r : n ⟶ n) (d : Missing i r), Fixes r s →
        HEq (G.act a b m s h k) (row (simplex H r d) h) := by
  let act := fun a b m (s : Flag n m) (h : Admissible a b s) (k : Visible i s) =>
    (existsRow hi hl H h k).choose
  refine ⟨⟨objects hi hl H,act,?_,?_,?_⟩,rfl,fun _ _ _ _ h k =>
    (existsRow hi hl H h k).choose_spec⟩
  · intro a b m s h k l f h' k'
    obtain ⟨r,d,w,_⟩ := adapted h k
    exact moveNat f (object_eq hi hl H r d a (w 0 _ (h.2 0).1))
      (object_eq hi hl H r d b (w 0 _ (h.2 0).2.1))
      ((existsRow hi hl H h k).choose_spec r d w)
      ((existsRow hi hl H h' k').choose_spec r d (fun _ => w _))
      (row_nat _ h f h')
  · intro a m s h k
    obtain ⟨r,d,w,_⟩ := adapted h k
    exact moveUnit (object_eq hi hl H r d a (w 0 _ (h.2 0).1))
      ((existsRow hi hl H h k).choose_spec r d w)
      ((simplex H r d).unit _ _ _ h (singletonFlag h))
  · intro a b c m s t z h g j u v w e
    obtain ⟨r,d,l,_⟩ := adapted j w
    have ls : Fixes r s := fun p x hx => l p x (by rw [e]; exact Or.inl hx)
    have lt : Fixes r t := fun p x hx => l p x (by rw [e]; exact Or.inr hx)
    exact moveComp (object_eq hi hl H r d a (ls 0 _ (h.2 0).1))
      (object_eq hi hl H r d b (lt 0 _ (g.2 0).1))
      (object_eq hi hl H r d c (lt 0 _ (g.2 0).2.1))
      ((existsRow hi hl H h u).choose_spec r d ls)
      ((existsRow hi hl H g v).choose_spec r d lt)
      ((existsRow hi hl H j w).choose_spec r d l)
      ((simplex H r d).comp _ _ _ _ _ _ _ h g j e)

lemma row_ext (X Y : CoherentSimplex KanComplex.{u} false n)
    (e : X.ob = Y.ob) (w : ∀ a b m (s : Flag n m) (h : Admissible a b s),
      HEq (row X h) (row Y h)) : X = Y := by
  cases X with
  | mk ob act inv nat unit comp =>
    cases Y with
    | mk ob' act' inv' nat' unit' comp' =>
      change ob = ob' at e
      subst ob'
      apply CoherentSimplex.ext_act
      · rfl
      apply heq_of_eq
      change act = act'
      funext a b m s h
      ext l z
      let f := stdSimplex.objEquiv z.1
      have k : Admissible a b (s ∘ f.toOrderHom) :=
        ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩
      have u : run (act a b l.unop _ k) = run (act' a b l.unop _ k) :=
        eq_of_heq (w _ _ _ _ k)
      rw [nat _ _ _ _ h _ f k,nat' _ _ _ _ h _ f k] at u
      have v := congrFun u z.2
      change (act a b m s h).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) =
        (act' a b m s h).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) at v
      rw [Category.id_comp,show stdSimplex.objEquiv.{u}.symm f = z.1 from stdSimplex.objEquiv.symm_apply_apply _] at v
      exact v

lemma row_of_act (X : CoherentSimplex KanComplex.{u} false n)
    (ob : Index n → Space.{u})
    (q : ∀ a b m (s : Flag n m), Admissible a b s → Family m (ob a).val (ob b).val)
    (e : X.ob = ob) (w : HEq X.act q) (h : Admissible a b s) :
    HEq (row X h) (run (q a b m s h)) := by
  subst ob
  cases w
  rfl

lemma supplied_visible (h : Admissible a b s) (v : Visible i s) : Supplied i a b s := by
  by_cases e : a = 0
  swap
  · exact Or.inl e
  by_cases l : b = Fin.last n.len
  swap
  · exact Or.inr (Or.inl l)
  obtain ⟨j,d,w⟩ := v
  have u : a ≠ j := fun t => w 0 (t ▸ (h.2 0).1)
  have t : b ≠ j := fun t => w 0 (t ▸ (h.2 0).2.1)
  exact Or.inr (Or.inr ⟨j,lt_of_le_of_ne (e ▸ Fin.zero_le j) u,
    lt_of_le_of_ne (l ▸ Fin.le_last j) t.symm, Or.inr ⟨d,w⟩⟩)

include hi hl in
lemma getSimplex : ∃ X : CoherentSimplex KanComplex.{u} false n,
    X.ob = objects hi hl H ∧ ∀ a b m (s : Flag n m) (h : Admissible a b s),
      Visible i s → ∀ r (d : Missing i r), Fixes r s → HEq (row X h) (row (simplex H r d) h) := by
  obtain ⟨G,e,w⟩ := extractFaces hi hl H
  obtain ⟨q,hq,X,ex,wx⟩ := completePartial hi hl (closeFaces hi hl G)
  refine ⟨X,ex.trans e,?_⟩
  intro a b m s h v r d f
  have k := supplied_visible h v
  have l : run (q a b m s h) = G.act a b m s h v := by
    funext x
    exact (hq a b m s h k x).trans (via_visible G h v _ x)
  exact (row_of_act X _ q ex wx h).trans ((heq_of_eq l).trans (w a b m s h v r d f))

lemma coverRange {l : SimplexCategory} (f : l ⟶ n) (v : ∃ j, j ≠ i ∧ ∀ x, f.toOrderHom x ≠ j) :
    ∃ p : n ⟶ n, Missing i p ∧ ∀ x, p.toOrderHom (f.toOrderHom x) = f.toOrderHom x := by
  let s : Flag n l := fun _ => Set.range f.toOrderHom
  have h : Admissible (f.toOrderHom 0) (f.toOrderHom (Fin.last l.len)) s := by
    refine ⟨monotone_const,fun _ => ⟨⟨_,rfl⟩,⟨_,rfl⟩,?_⟩⟩
    rintro _ ⟨x,rfl⟩
    exact ⟨f.toOrderHom.monotone (Fin.zero_le _),f.toOrderHom.monotone (Fin.le_last _)⟩
  obtain ⟨j,e,d⟩ := v
  have vis : Visible i s := ⟨j,e,by rintro _ ⟨x,hx⟩; exact d x hx⟩
  obtain ⟨p,u,k,_⟩ := adapted h vis
  exact ⟨p,u,fun x => k 0 _ ⟨x,rfl⟩⟩

include hi hl in
lemma fillHorn : ∃ σ : stdSimplex.obj n ⟶ Spaces.{u}, H = (horn n.len i).ι ≫ σ := by
  obtain ⟨X,e,w⟩ := getSimplex hi hl H
  refine ⟨SSet.yonedaEquiv.symm (show Spaces.obj (Opposite.op n) from X),?_⟩
  ext l z
  let f : l.unop ⟶ n := stdSimplex.objEquiv z.val
  have vis : ∃ j, j ≠ i ∧ ∀ x, f.toOrderHom x ≠ j := by
    have hz := z.property
    rw [mem_horn_iff,ne_eq,Set.eq_univ_iff_forall,not_forall] at hz
    obtain ⟨j,hj⟩ := hz
    exact ⟨j,fun h => hj (Or.inr h),fun x h => hj (Or.inl ⟨x,h⟩)⟩
  obtain ⟨p,d,k⟩ := coverRange f vis
  have ze : (horn n.len i : SSet.{u+1}).map f.op (inHorn p d) = z := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext : 2
    funext x
    exact k x
  have hz : H.app _ z = (simplex H p d).restrict f := by
    exact (congrArg (fun t => H.app l t) ze.symm).trans
      (NatTrans.naturality_apply H f.op (inHorn p d))
  change H.app l z = X.restrict f
  rw [hz]
  symm
  apply row_ext
  · funext a
    exact (congrFun e _).trans (object_eq hi hl H p d _ (k a))
  · intro a b m s h
    have v : Visible i (imageFlag f s) := by
      obtain ⟨j,hj,u⟩ := vis
      exact ⟨j,hj,by rintro _ ⟨x,_,hx⟩; exact u x hx⟩
    have fix : Fixes p (imageFlag f s) := by
      rintro _ _ ⟨x,_,rfl⟩
      exact k x
    exact w _ _ _ _ (admissible_image f h) v p d fix

end LongHom

theorem spaces : MappingCore.Expected.spaces.{u} := by
  refine ⟨⟨?_⟩,spaceObjects⟩
  intro n i H hi hl
  exact LongHom.fillHorn (n := ⦋n+2⦌) (i := i) hi hl H

namespace Pointwise
variable {C D J A B : SSet.{u}}
open SSet.HomotopyCategory

def Good (e : C _⦋1⦌) := IsIso (homMk (Edge.mk' e))

lemma good_iff {x y : Vertex C} (e : Edge x y) : Good e.edge ↔ IsIso (homMk e) := by
  obtain ⟨s,h,k⟩ := e
  subst x y
  rfl

lemma good_map (p : C ⟶ D) {e : C _⦋1⦌} (h : Good e) : Good (p.app _ e) := by
  rw [show p.app _ e = ((Edge.mk' e).map p).edge from rfl, good_iff,
    ← mapHomotopyCategory_map_homMk]
  unfold Good at h
  exact (mapHomotopyCategory p).map_isIso (homMk (Edge.mk' e))

lemma representative [C.Quasicategory] {x y : C.HomotopyCategory} (f : x ⟶ y) :
    ∃ e : Edge (objEquiv x) (objEquiv y), homMk e = f := by
  induction f using hom_rec with
  | homMk e => exact ⟨e,rfl⟩
  | comp f g h k =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := k
    obtain ⟨⟨c,w⟩⟩ := Truncated.Quasicategory₂.fill21 a.toTruncated b.toTruncated
    exact ⟨Edge.ofTruncated c,(homMk_comp_homMk (Edge.CompStruct.ofTruncated w)).symm⟩

def quotientFunctor (C : SSet.{u}) [C.Quasicategory] :
    C.HomotopyCategory ⥤ ((truncation 2).obj C).HomotopyCategory₂ :=
  Truncated.HomotopyCategory.lift Truncated.HomotopyCategory₂.mk
    (fun e => Truncated.HomotopyCategory₂.homMk e) (fun _ => rfl)
    (fun s => s.homotopyCategory₂_fac)

lemma triangle [C.Quasicategory] {x y z : Vertex C} (e : Edge x y) (f : Edge y z) (g : Edge x z)
    (h : homMk e ≫ homMk f = homMk g) : Nonempty (e.CompStruct f g) := by
  have t := congrArg (quotientFunctor C).map h
  unfold quotientFunctor homMk at t
  erw [Functor.map_comp,Truncated.HomotopyCategory.lift_map_homMk,
    Truncated.HomotopyCategory.lift_map_homMk,Truncated.HomotopyCategory.lift_map_homMk] at t
  exact ⟨Edge.CompStruct.ofTruncated (Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac t)⟩
  all_goals exact fun s => s.homotopyCategory₂_fac

lemma outerTwo [C.Quasicategory] {e g : C _⦋1⦌} (h : Good e) (d : C.δ 1 g = C.δ 1 e) :
    ∃ t : C _⦋2⦌, C.δ 2 t = e ∧ C.δ 1 t = g := by
  unfold Good at h
  let b := Edge.mk g d rfl
  obtain ⟨a,ha⟩ := representative (inv (homMk (Edge.mk' e)) ≫ homMk b)
  obtain ⟨t⟩ := triangle (Edge.mk' e) a b (by erw [ha,IsIso.hom_inv_id_assoc]; rfl)
  exact ⟨t.simplex,t.d₂,t.d₁⟩

lemma innerLift (p : C ⟶ D) [InnerFibration p] {n : ℕ} (i : Fin (n+3))
    (hi : 0 < i) (hl : i < Fin.last (n+2)) (x : Fin (n+3) → C _⦋n+1⦌)
    (y : D _⦋n+2⦌)
    (c : ∀ j k : Fin (n+3), j ≠ i → k ≠ i → ∀ h : j < k,
      C.δ (k.pred (Fin.ne_zero_of_lt h)) (x j) = C.δ (j.castPred (Fin.ne_last_of_lt h)) (x k))
    (s : ∀ j, j ≠ i → p.app _ (x j) = D.δ j y) :
    ∃ z : C _⦋n+2⦌, (∀ j, j ≠ i → C.δ j z = x j) ∧ p.app _ z = y := by
  have w : horn.IsCompatible (i := i) (fun j _ => SSet.yonedaEquiv.symm (x j)) := by
    intro j k hj hk h
    rw [stdSimplex.δ_comp_yonedaEquiv_symm,stdSimplex.δ_comp_yonedaEquiv_symm,c j k hj hk h]
  obtain ⟨a,ha⟩ := w.exists_desc
  have : HasLiftingProperty Λ[n+2,i].ι p := mem_innerFibrations p _ ⟨i,hi,hl⟩
  have sq : CommSq a Λ[n+2,i].ι p (SSet.yonedaEquiv.symm y) := by
    constructor
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc,ha,← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm,← s j hj]
    rw [SSet.yonedaEquiv_symm_comp]
  obtain ⟨z,hz⟩ := SSet.yonedaEquiv.symm.surjective sq.lift
  refine ⟨z,fun j hj => ?_,?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm,hz,← horn.ι_ι i j hj,Category.assoc,sq.fac_left,ha]
  · have k := sq.fac_right
    rw [← hz,SSet.yonedaEquiv_symm_comp] at k
    simpa using congrArg SSet.yonedaEquiv k
lemma lift21 (p : C ⟶ D) [InnerFibration p] (y : D _⦋2⦌)
    (a0 a2 : C _⦋1⦌)
    (h02 : C.δ 1 a0 = C.δ 0 a2)
    (e0 : p.app _ a0 = D.δ 0 y)
    (e2 : p.app _ a2 = D.δ 2 y)
    : ∃ z : C _⦋2⦌, C.δ 0 z = a0 ∧ C.δ 2 z = a2 ∧ p.app _ z = y := by
  let x : Fin 3 → C _⦋1⦌ := ![a0,a0,a2]
  obtain ⟨z,h,w⟩ := innerLift p 1 (by decide) (by decide) x y (by
    intro j k u v l
    fin_cases j <;> fin_cases k <;> first | contradiction | assumption
    ) (by intro j u; fin_cases j <;> first | contradiction | assumption)
  exact ⟨z,h 0 (by decide),h 2 (by decide),w⟩

lemma lift31 (p : C ⟶ D) [InnerFibration p] (y : D _⦋3⦌)
    (a0 a2 a3 : C _⦋2⦌)
    (h02 : C.δ 1 a0 = C.δ 0 a2)
    (h03 : C.δ 2 a0 = C.δ 0 a3)
    (h23 : C.δ 2 a2 = C.δ 2 a3)
    (e0 : p.app _ a0 = D.δ 0 y)
    (e2 : p.app _ a2 = D.δ 2 y)
    (e3 : p.app _ a3 = D.δ 3 y)
    : ∃ z : C _⦋3⦌, C.δ 0 z = a0 ∧ C.δ 2 z = a2 ∧ C.δ 3 z = a3 ∧ p.app _ z = y := by
  let x : Fin 4 → C _⦋2⦌ := ![a0,a0,a2,a3]
  obtain ⟨z,h,w⟩ := innerLift p 1 (by decide) (by decide) x y (by
    intro j k u v l
    fin_cases j <;> fin_cases k <;> first | contradiction | assumption
    ) (by intro j u; fin_cases j <;> first | contradiction | assumption)
  exact ⟨z,h 0 (by decide),h 2 (by decide),h 3 (by decide),w⟩

lemma lift32 (p : C ⟶ D) [InnerFibration p] (y : D _⦋3⦌)
    (a0 a1 a3 : C _⦋2⦌)
    (h01 : C.δ 0 a0 = C.δ 0 a1)
    (h03 : C.δ 2 a0 = C.δ 0 a3)
    (h13 : C.δ 2 a1 = C.δ 1 a3)
    (e0 : p.app _ a0 = D.δ 0 y)
    (e1 : p.app _ a1 = D.δ 1 y)
    (e3 : p.app _ a3 = D.δ 3 y)
    : ∃ z : C _⦋3⦌, C.δ 0 z = a0 ∧ C.δ 1 z = a1 ∧ C.δ 3 z = a3 ∧ p.app _ z = y := by
  let x : Fin 4 → C _⦋2⦌ := ![a0,a1,a0,a3]
  obtain ⟨z,h,w⟩ := innerLift p 2 (by decide) (by decide) x y (by
    intro j k u v l
    fin_cases j <;> fin_cases k <;> first | contradiction | assumption
    ) (by intro j u; fin_cases j <;> first | contradiction | assumption)
  exact ⟨z,h 0 (by decide),h 1 (by decide),h 3 (by decide),w⟩

lemma lift43 (p : C ⟶ D) [InnerFibration p] (y : D _⦋4⦌)
    (a0 a1 a2 a4 : C _⦋3⦌)
    (h01 : C.δ 0 a0 = C.δ 0 a1)
    (h02 : C.δ 1 a0 = C.δ 0 a2)
    (h04 : C.δ 3 a0 = C.δ 0 a4)
    (h12 : C.δ 1 a1 = C.δ 1 a2)
    (h14 : C.δ 3 a1 = C.δ 1 a4)
    (h24 : C.δ 3 a2 = C.δ 2 a4)
    (e0 : p.app _ a0 = D.δ 0 y)
    (e1 : p.app _ a1 = D.δ 1 y)
    (e2 : p.app _ a2 = D.δ 2 y)
    (e4 : p.app _ a4 = D.δ 4 y)
    : ∃ z : C _⦋4⦌, C.δ 0 z = a0 ∧ C.δ 1 z = a1 ∧ C.δ 2 z = a2 ∧ C.δ 4 z = a4 ∧ p.app _ z = y := by
  let x : Fin 5 → C _⦋3⦌ := ![a0,a1,a2,a0,a4]
  obtain ⟨z,h,w⟩ := innerLift p 3 (by decide) (by decide) x y (by
    intro j k u v l
    fin_cases j <;> fin_cases k <;> first | contradiction | assumption
    ) (by intro j u; fin_cases j <;> first | contradiction | assumption)
  exact ⟨z,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 4 (by decide),w⟩

lemma lift42 (p : C ⟶ D) [InnerFibration p] (y : D _⦋4⦌)
    (a0 a1 a3 a4 : C _⦋3⦌)
    (h01 : C.δ 0 a0 = C.δ 0 a1)
    (h03 : C.δ 2 a0 = C.δ 0 a3)
    (h04 : C.δ 3 a0 = C.δ 0 a4)
    (h13 : C.δ 2 a1 = C.δ 1 a3)
    (h14 : C.δ 3 a1 = C.δ 1 a4)
    (h34 : C.δ 3 a3 = C.δ 3 a4)
    (e0 : p.app _ a0 = D.δ 0 y)
    (e1 : p.app _ a1 = D.δ 1 y)
    (e3 : p.app _ a3 = D.δ 3 y)
    (e4 : p.app _ a4 = D.δ 4 y)
    : ∃ z : C _⦋4⦌, C.δ 0 z = a0 ∧ C.δ 1 z = a1 ∧ C.δ 3 z = a3 ∧ C.δ 4 z = a4 ∧ p.app _ z = y := by
  let x : Fin 5 → C _⦋3⦌ := ![a0,a1,a0,a3,a4]
  obtain ⟨z,h,w⟩ := innerLift p 2 (by decide) (by decide) x y (by
    intro j k u v l
    fin_cases j <;> fin_cases k <;> first | contradiction | assumption
    ) (by intro j u; fin_cases j <;> first | contradiction | assumption)
  exact ⟨z,h 0 (by decide),h 1 (by decide),h 3 (by decide),h 4 (by decide),w⟩

private lemma dd201 (x : C _⦋2⦌) : C.δ 0 (C.δ 1 x) = C.δ 0 (C.δ 0 x) :=
  δ_comp_δ_apply (i := 0) (j := 0) (by decide) x
private lemma dd202 (x : C _⦋2⦌) : C.δ 0 (C.δ 2 x) = C.δ 1 (C.δ 0 x) :=
  δ_comp_δ_apply (i := 0) (j := 1) (by decide) x
private lemma dd212 (x : C _⦋2⦌) : C.δ 1 (C.δ 2 x) = C.δ 1 (C.δ 1 x) :=
  δ_comp_δ_apply (i := 1) (j := 1) (by decide) x
private lemma dd301 (x : C _⦋3⦌) : C.δ 0 (C.δ 1 x) = C.δ 0 (C.δ 0 x) :=
  δ_comp_δ_apply (i := 0) (j := 0) (by decide) x
private lemma dd302 (x : C _⦋3⦌) : C.δ 0 (C.δ 2 x) = C.δ 1 (C.δ 0 x) :=
  δ_comp_δ_apply (i := 0) (j := 1) (by decide) x
private lemma dd312 (x : C _⦋3⦌) : C.δ 1 (C.δ 2 x) = C.δ 1 (C.δ 1 x) :=
  δ_comp_δ_apply (i := 1) (j := 1) (by decide) x
private lemma dd303 (x : C _⦋3⦌) : C.δ 0 (C.δ 3 x) = C.δ 2 (C.δ 0 x) :=
  δ_comp_δ_apply (i := 0) (j := 2) (by decide) x
private lemma dd313 (x : C _⦋3⦌) : C.δ 1 (C.δ 3 x) = C.δ 2 (C.δ 1 x) :=
  δ_comp_δ_apply (i := 1) (j := 2) (by decide) x
private lemma dd323 (x : C _⦋3⦌) : C.δ 2 (C.δ 3 x) = C.δ 2 (C.δ 2 x) :=
  δ_comp_δ_apply (i := 2) (j := 2) (by decide) x
private lemma dd412 (x : C _⦋4⦌) : C.δ 1 (C.δ 2 x) = C.δ 1 (C.δ 1 x) :=
  δ_comp_δ_apply (i := 1) (j := 1) (by decide) x
private lemma dd413 (x : C _⦋4⦌) : C.δ 1 (C.δ 3 x) = C.δ 2 (C.δ 1 x) :=
  δ_comp_δ_apply (i := 1) (j := 2) (by decide) x
private lemma dd423 (x : C _⦋4⦌) : C.δ 2 (C.δ 3 x) = C.δ 2 (C.δ 2 x) :=
  δ_comp_δ_apply (i := 2) (j := 2) (by decide) x
private lemma dd424 (x : C _⦋4⦌) : C.δ 2 (C.δ 4 x) = C.δ 3 (C.δ 2 x) :=
  δ_comp_δ_apply (i := 2) (j := 3) (by decide) x
private lemma dd434 (x : C _⦋4⦌) : C.δ 3 (C.δ 4 x) = C.δ 3 (C.δ 3 x) :=
  δ_comp_δ_apply (i := 3) (j := 3) (by decide) x
private lemma ds100 (x : C _⦋1⦌) : C.δ 0 (C.σ 0 x) = x :=
  δ_comp_σ_self_apply 0 x
private lemma ds110 (x : C _⦋1⦌) : C.δ 1 (C.σ 0 x) = x :=
  δ_comp_σ_succ_apply 0 x
private lemma ds120 (x : C _⦋1⦌) : C.δ 2 (C.σ 0 x) = C.σ 0 (C.δ 1 x) :=
  δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) x
private lemma ds200 (x : C _⦋2⦌) : C.δ 0 (C.σ 0 x) = x :=
  δ_comp_σ_self_apply 0 x
private lemma ds210 (x : C _⦋2⦌) : C.δ 1 (C.σ 0 x) = x :=
  δ_comp_σ_succ_apply 0 x
private lemma ds220 (x : C _⦋2⦌) : C.δ 2 (C.σ 0 x) = C.σ 0 (C.δ 1 x) :=
  δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) x
private lemma ds230 (x : C _⦋2⦌) : C.δ 3 (C.σ 0 x) = C.σ 0 (C.δ 2 x) :=
  δ_comp_σ_of_gt_apply (i := 2) (j := 0) (by decide) x

local instance (C : SSet.{u}) [C.Quasicategory] : InnerFibration (toUnit C) :=
  (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance

lemma makeInverse [C.Quasicategory] {e : C _⦋1⦌} (h : Good e) :
    ∃ T : C _⦋3⦌, C.δ 1 T = C.σ 0 e ∧ C.δ 0 (C.δ 0 T) = e ∧
      C.δ 1 (C.δ 0 T) = C.σ 0 (C.δ 0 e) ∧ C.δ 2 (C.δ 3 T) = e := by
  unfold Good at h
  obtain ⟨a,ha⟩ := representative (inv (homMk (Edge.mk' e)))
  obtain ⟨t⟩ := triangle a (Edge.mk' e) (.id _) (by erw [ha,IsIso.inv_hom_id,homMk_id])
  obtain ⟨s⟩ := triangle (Edge.mk' e) a (.id _) (by erw [ha,IsIso.hom_inv_id,homMk_id])
  obtain ⟨T,l,r,k,_⟩ := lift32 (toUnit C) PUnit.unit t.simplex (C.σ 0 e) s.simplex
    (by rw [t.d₀,ds100]; rfl) (by rw [t.d₂,s.d₀]; rfl) (by rw [ds120,s.d₁]; rfl) rfl rfl rfl
  exact ⟨T,r,by rw [l]; exact t.d₀,by rw [l]; exact t.d₁,by rw [k]; exact s.d₂⟩

/-- Extend the inverse data along an outgoing triangle. The faces of the
4-simplex are indexed by the string x,y,x,y,z. The two inner 3-horn
fillers allow the chosen inverse homotopy to vary coherently. -/
lemma extendInverse [C.Quasicategory] {e : C _⦋1⦌} (T : C _⦋3⦌)
    (r : C.δ 1 T = C.σ 0 e) (u : C.δ 0 (C.δ 0 T) = e)
    (v : C.δ 1 (C.δ 0 T) = C.σ 0 (C.δ 0 e)) (k : C.δ 2 (C.δ 3 T) = e)
    (a : C _⦋2⦌) (h : C.δ 2 a = e) :
    ∃ z : C _⦋3⦌, C.δ 1 z = C.σ 0 (C.δ 1 a) ∧ C.δ 2 z = a ∧ C.δ 3 z = C.δ 3 T := by
  obtain ⟨B,b0,b2,b3,_⟩ := lift31 (toUnit C) PUnit.unit (C.σ 0 (C.δ 0 a)) a (C.δ 2 T)
    (by rw [ds110]) (by rw [ds120,dd302,v,← h,dd202])
    (by rw [← dd323,k,h]) rfl rfl rfl
  let a' := C.δ 1 B
  have a'2 : C.δ 2 a' = e := by
    unfold a'
    rw [← dd313,b3,dd312,r,ds110]
  obtain ⟨A,a0,a1,a3,_⟩ := lift32 (toUnit C) PUnit.unit a' (C.σ 0 (C.δ 0 a)) (C.δ 0 T)
    (by unfold a'; rw [dd301,b0])
    (by rw [a'2,u]) (by rw [ds120,v,← h,dd202]) rfl rfl rfl
  obtain ⟨W,w0,w1,w2,w4,_⟩ := lift43 (toUnit C) PUnit.unit A (C.σ 0 a') B T
    (by rw [a0,ds200]) (by rw [a1,b0]) a3 (by rw [ds210])
    (by rw [ds230,a'2,r]) b3 rfl rfl rfl rfl
  refine ⟨C.δ 3 W,?_,?_,?_⟩
  · rw [dd413,w1,ds220]
    unfold a'
    rw [← dd312,b2]
  · rw [dd423,w2,b2]
  · rw [← dd434,w4]

lemma outerThree [C.Quasicategory] (a1 a2 a3 : C _⦋2⦌)
    (h12 : C.δ 1 a1 = C.δ 1 a2) (h13 : C.δ 2 a1 = C.δ 1 a3)
    (h23 : C.δ 2 a2 = C.δ 2 a3) (h : Good (C.δ 2 a3)) :
    ∃ z : C _⦋3⦌, C.δ 1 z = a1 ∧ C.δ 2 z = a2 ∧ C.δ 3 z = a3 := by
  obtain ⟨T,r,u,v,k⟩ := makeInverse h
  obtain ⟨b,b1,b2,b3⟩ := extendInverse T r u v k a2 h23
  obtain ⟨c,c1,c2,c3⟩ := extendInverse T r u v k a3 rfl
  obtain ⟨d,d0,d2,d3,_⟩ := lift31 (toUnit C) PUnit.unit a1 (C.δ 0 b) (C.δ 0 c)
    (by rw [← dd301,b1,ds100,h12]) (by rw [← dd301,c1,ds100,h13])
    (by rw [← dd303,← dd303,b3,c3]) rfl rfl rfl
  obtain ⟨W,w0,w1,w3,w4,_⟩ := lift42 (toUnit C) PUnit.unit d (C.σ 0 a1) b c
    (by rw [d0,ds200]) d2 d3 (by rw [ds220,h12,b1]) (by rw [ds230,h13,c1])
    (by rw [b3,c3]) rfl rfl rfl rfl
  exact ⟨C.δ 2 W, by rw [dd412,w1,ds210],by rw [← dd423,w3,b2],by rw [← dd424,w4,c2]⟩

lemma relativeTwo [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (e g : C _⦋1⦌) (h : Good e) (l : C.δ 1 g = C.δ 1 e)
    (y : D _⦋2⦌) (y2 : D.δ 2 y = p.app _ e) (y1 : D.δ 1 y = p.app _ g) :
    ∃ t : C _⦋2⦌, C.δ 2 t = e ∧ C.δ 1 t = g ∧ p.app _ t = y := by
  obtain ⟨T,r,_,_,k⟩ := makeInverse h
  let a := C.δ 3 T
  have a1 : C.δ 1 a = C.σ 0 (C.δ 1 e) := by unfold a; rw [dd313,r,ds120]
  obtain ⟨z,z1,z2,z3⟩ := outerThree (p.app _ (C.σ 0 g)) y (p.app _ a)
    (by rw [← δ_naturality_apply,ds110,y1])
    (by rw [← δ_naturality_apply,← δ_naturality_apply,ds120,l,a1])
    (by rw [← δ_naturality_apply,y2]; exact congrArg (p.app _ ·) k.symm)
    (by rw [← δ_naturality_apply,show C.δ 2 a = e from k]; exact good_map p h)
  obtain ⟨b,b0,b2,hb⟩ := lift21 p (D.δ 0 z) g (C.δ 0 a)
    (by rw [← dd201,a1,l]; exact (δ_comp_σ_self_apply 0 _).symm)
    (by rw [← dd301,z1,← δ_naturality_apply,ds100])
    (by rw [← dd303,z3,δ_naturality_apply])
  obtain ⟨w,_,w1,w3,hw⟩ := lift32 p z b (C.σ 0 g) a
    (by rw [b0,ds100]) b2 (by rw [ds120,l,a1]) hb z1.symm z3.symm
  exact ⟨C.δ 2 w,by rw [← dd323,w3];exact k,by rw [dd312,w1,ds110],
    by rw [δ_naturality_apply,hw,z2]⟩

open SSet.relativeCellComplexOfMono in
/-- Solve the section problem on successive skeleta. The hypothesis
is local to the nondegenerate simplices of this particular base. -/
lemma skeletalLift (p : A ⟶ B) (b₀ : J ⟶ B)
    (h : ∀ n (x : J.nonDegenerate n) (a : (∂Δ[n] : SSet) ⟶ A),
      a ≫ p = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x.val ≫ b₀ →
      ∃ d : Δ[n] ⟶ A, ∂Δ[n].ι ≫ d = a ∧ d ≫ p = SSet.yonedaEquiv.symm x.val ≫ b₀) :
    ∃ q : J ⟶ A, q ≫ p = b₀ := by
  let i : (⊥ : J.Subcomplex).toSSet ⟶ J := Subcomplex.ι _
  let K := skeletonOfMono i
  let L (n : ℕ) := { q : (K n : SSet) ⟶ A // q ≫ p = (K n).ι ≫ b₀ }
  have step (n : ℕ) (q : L n) : ∃ q' : L (n+1), r i n ≫ q'.val = q.val := by
    have fill (c : Cell i n) : ∃ d : Δ[n] ⟶ A,
        ∂Δ[n].ι ≫ d = c.ιSigmaBoundary ≫ t i n ≫ q.val ∧ d ≫ p = c.map ≫ b₀ := by
      apply h n ⟨c.simplex,c.nonDegenerate⟩
      rw [Category.assoc,Category.assoc,q.property,c.ι_t_ι_eq_ι_l_b_ι_assoc,c.ι_b_ι_assoc]
    choose d hd kd using fill
    let m := Sigma.desc d
    have w : l i n ≫ m = t i n ≫ q.val := by
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaBoundary ≫ _ = _
      rw [c.ι_l_assoc]
      simpa only [m, Cell.ιSigmaStdSimplex, Sigma.ι_comp_desc] using hd c
    let s := isPushout i n
    let z := s.desc _ _ w.symm
    have e : r i n ≫ z = q.val := s.inl_desc _ _ _
    refine ⟨⟨z,?_⟩,e⟩
    apply s.hom_ext
    · rw [← Category.assoc,e,q.property]
      rfl
    · rw [← Category.assoc,show b i n ≫ z = m from s.inr_desc _ _ _]
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaStdSimplex ≫ m ≫ p = c.ιSigmaStdSimplex ≫ b i n ≫ (K (n+1)).ι ≫ b₀
      rw [← Category.assoc,c.ι_b_ι_assoc]
      simpa only [m,Cell.ιSigmaStdSimplex,Sigma.ι_comp_desc] using kd c
  let R := relativeCellComplex J
  let a₀ := R.isoBot.hom ≫ Subcomplex.isInitialBot.to A
  have e₀ : a₀ ≫ p = (K 0).ι ≫ b₀ := by
    apply (cancel_epi R.isoBot.inv).mp
    exact Subcomplex.isInitialBot.hom_ext _ _
  let q : ∀ n, L n := Nat.rec ⟨a₀,e₀⟩ (fun n a => (step n a).choose)
  have compat (n m : ℕ) (e : n ≤ m) :
      R.F.map (homOfLE e) ≫ (q m).val = (q n).val := by
    induction e with
    | refl => rfl
    | @step m h ih =>
      exact (congrArg (Subcomplex.homOfLE (K.monotone h) ≫ ·) (step m (q m)).choose_spec).trans ih
  let s : Cocone R.F :=
    { pt := A
      ι := { app := fun n => (q n).val
             naturality := fun n m f => (compat n m (leOfHom f)).trans (Category.comp_id _).symm } }
  refine ⟨R.isColimit.desc s,?_⟩
  apply R.isColimit.hom_ext
  intro n
  rw [← Category.assoc,R.isColimit.fac]
  exact (q n).property

def flip (J C : SSet.{u}) (n : ℕ) : (Mapping J C) _⦋n⦌ ≃ (J ⟶ Mapping Δ[n] C) :=
  SSet.yonedaEquiv.symm.trans (((ihom.adjunction J).homEquiv _ _).symm.trans
    (((β_ J Δ[n]).homFromEquiv).trans ((ihom.adjunction Δ[n]).homEquiv J C)))


lemma flip_def {n} (x : (Mapping J C) _⦋n⦌) :
    flip J C n x = curry ((β_ Δ[n] J).hom ≫ uncurry (SSet.yonedaEquiv.symm x)) := rfl

lemma flip_pre {n} (f : A ⟶ J) (x : (Mapping J C) _⦋n⦌) :
    flip A C n (((pre f).app C).app _ x) = f ≫ flip J C n x := by
  rw [flip_def,flip_def,← SSet.yonedaEquiv_symm_comp,uncurry_pre_app,← curry_natural_left]
  rfl

lemma flip_face {n} (i : Fin (n+2)) (x : (Mapping J C) _⦋n+1⦌) :
    flip J C n ((Mapping J C).δ i x) = flip J C _ x ≫ (pre (stdSimplex.δ i)).app C := by
  rw [flip_def,flip_def,← stdSimplex.δ_comp_yonedaEquiv_symm,uncurry_natural_left,curry_pre_app]
  rfl

lemma eval_pre (f : A ⟶ J) (a : Vertex A) :
    (pre f).app C ≫ evaluate C a = evaluate C (f.app _ a) := by
  have h := uncurry_pre_app C (𝟙 (Mapping J C)) f
  rw [Category.id_comp] at h
  have k := uncurry_natural_left ((pre f).app C) (𝟙 (Mapping A C))
  rw [Category.comp_id] at k
  rw [k] at h
  unfold evaluate
  rw [← SSet.const_comp (X := 𝟙_ SSet) a f]
  exact congrArg (((λ_ _).inv ≫ (SSet.const a ▷ Mapping J C)) ≫ ·) h

def Point (x : (Mapping J C) _⦋1⦌) : Prop :=
  ∀ j : Vertex J, Good ((evaluate C j).app _ x)

lemma Point.precomp {x : (Mapping J C) _⦋1⦌} (h : Point x) (f : A ⟶ J) :
    Point (((pre f).app C).app _ x) := by
  intro a
  change Good (((pre f).app C ≫ evaluate C a).app _ x)
  rw [eval_pre]
  exact h _

lemma splitTriangle {x y : Vertex C} (e : Edge x y) (t : C _⦋2⦌)
    (w : C.δ 2 t = e.edge) (k : C.δ 1 t = C.σ 0 x) :
    ∃ d : Edge y x, homMk e ≫ homMk d = 𝟙 _ := by
  let d := Edge.mk (C.δ 0 t) (x₀ := y) (x₁ := x)
    (by rw [← dd202,w,e.tgt_eq])
    (by rw [← dd201,k]; exact δ_comp_σ_self_apply 0 _)
  refine ⟨d,?_⟩
  rw [← homMk_id]
  exact homMk_comp_homMk (Edge.CompStruct.mk t w rfl k)

lemma detectFromSplit
    (s : ∀ x : (Mapping J C) _⦋1⦌, Point x →
      ∃ t : (Mapping J C) _⦋2⦌, (Mapping J C).δ 2 t = x ∧
        (Mapping J C).δ 1 t = (Mapping J C).σ 0 ((Mapping J C).δ 1 x))
    (x : (Mapping J C) _⦋1⦌) (h : Point x) : Good x := by
  obtain ⟨t,w,k⟩ := s x h
  obtain ⟨d,hd⟩ := splitTriangle (Edge.mk' x) t w k
  have u : Point d.edge := by
    intro j
    rw [show (evaluate C j).app _ d.edge = (d.map (evaluate C j)).edge from rfl,good_iff,
      ← mapHomotopyCategory_map_homMk]
    let F := mapHomotopyCategory (evaluate C j)
    have : IsIso (F.map (homMk (Edge.mk' x))) :=
      (good_iff ((Edge.mk' x).map (evaluate C j))).mp (h j)
    have eq : F.map (homMk d) = inv (F.map (homMk (Edge.mk' x))) := by
      rw [← cancel_epi (F.map (homMk (Edge.mk' x))),← F.map_comp,hd,F.map_id,IsIso.hom_inv_id]
    change IsIso (F.map (homMk d))
    rw [eq]
    infer_instance
  obtain ⟨b,l,r⟩ := s _ u
  rw [d.src_eq] at r
  obtain ⟨a,ha⟩ := splitTriangle d b l r
  have ea : homMk (Edge.mk' x) = homMk a := by
    rw [← Category.comp_id (homMk (Edge.mk' x)),← ha,← Category.assoc,hd,Category.id_comp]
  exact ⟨homMk d,hd,by rw [ea,ha]⟩

def Detect (J C : SSet.{u}) : Prop :=
  ∀ e : (Mapping J C) _⦋1⦌, Point e → Good e

lemma detectCells [C.Quasicategory] (h : ∀ n, J.nonDegenerate n → Detect Δ[n] C) :
    Detect J C := by
  apply detectFromSplit
  intro x hx
  let Y := Mapping J C
  let g := Y.σ 0 (Y.δ 1 x)
  let p := ends (edgeRestriction C 2) (edgeRestriction C 1)
  let b := ends (flip J C 1 x) (flip J C 1 g)
  have cell (n : ℕ) (z : J.nonDegenerate n) (a : (∂Δ[n] : SSet) ⟶ Mapping Δ[2] C)
      (ha : a ≫ p = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm z.val ≫ b) :
      ∃ d : Δ[n] ⟶ Mapping Δ[2] C, ∂Δ[n].ι ≫ d = a ∧
        d ≫ p = SSet.yonedaEquiv.symm z.val ≫ b := by
    let f := SSet.yonedaEquiv.symm z.val
    let r := (pre f).app C
    let q := (pre ∂Δ[n].ι).app C
    obtain ⟨y,rfl⟩ := (flip _ C 2).surjective a
    have k (j : Fin 3) (u : Y _⦋1⦌)
        (w : flip _ C 2 y ≫ edgeRestriction C j = ∂Δ[n].ι ≫ f ≫ flip _ C 1 u) :
        (Mapping (∂Δ[n] : SSet) C).δ j y = q.app _ (r.app _ u) := by
      apply (flip _ C 1).injective
      rw [flip_face,flip_pre,flip_pre]
      exact w
    have e : Y.δ 1 g = Y.δ 1 x := δ_comp_σ_succ_apply 0 _
    obtain ⟨t,u,v,w⟩ := relativeTwo q (r.app _ x) (r.app _ g)
      (h n z _ (hx.precomp f)) (by rw [← δ_naturality_apply,← δ_naturality_apply,e])
      y (k 2 x (congrArg (· ≫ fst _ _) ha)) (k 1 g (congrArg (· ≫ snd _ _) ha))
    refine ⟨flip _ C 2 t,?_,?_⟩
    · rw [← w,flip_pre]
    · apply CartesianMonoidalCategory.hom_ext
      · change flip _ C 2 t ≫ (pre (stdSimplex.δ 2)).app C = f ≫ flip J C 1 x
        rw [← flip_face,u,flip_pre]
      · change flip _ C 2 t ≫ (pre (stdSimplex.δ 1)).app C = f ≫ flip J C 1 g
        rw [← flip_face,v,flip_pre]
  obtain ⟨d,hd⟩ := skeletalLift p b cell
  obtain ⟨t,rfl⟩ := (flip J C 2).surjective d
  refine ⟨t,(flip J C 1).injective ?_,(flip J C 1).injective ?_⟩
  · rw [flip_face]; exact congrArg (· ≫ fst _ _) hd
  · rw [flip_face]; exact congrArg (· ≫ snd _ _) hd

lemma trivialPre [C.Quasicategory] (i : A ⟶ B) (hi : innerAnodyneExtensions i) :
    Mot.Kan.Trivial ((pre i).app C) := by
  apply (MotKan.boundary _).mp
  intro n
  let q := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom i
    (terminal.from C) terminalIsTerminal
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i (SSet.boundary n).ι
  change HasLiftingProperty _ q.π
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff t]
  exact innerAnodyneExtensions_pushoutObjObjι' t hi _ (mem_innerFibrations _)

lemma trivialDetects [D.Quasicategory] (p : C ⟶ D) (hp : Mot.Kan.Trivial p)
    (e : C _⦋1⦌) (h : Good (p.app _ e)) :
    ∃ t : C _⦋2⦌, C.δ 2 t = e ∧ C.δ 1 t = C.σ 0 (C.δ 1 e) := by
  let g := C.σ 0 (C.δ 1 e)
  have l : C.δ 1 g = C.δ 1 e := δ_comp_σ_succ_apply 0 _
  obtain ⟨y,h2,h1⟩ := outerTwo (g := p.app _ g) h
    (by rw [← δ_naturality_apply,← δ_naturality_apply,l])
  obtain ⟨a,u,v⟩ := horn₂₀.isPushout.exists_desc (SSet.yonedaEquiv.symm e)
    (SSet.yonedaEquiv.symm g) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm,
      stdSimplex.δ_comp_yonedaEquiv_symm,l])
  have sq : CommSq a Λ[2,0].ι p (SSet.yonedaEquiv.symm y) := by
    constructor
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc,u,← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm,h2,
        SSet.yonedaEquiv_symm_comp]
    · rw [← Category.assoc,v,← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm,h1,
        SSet.yonedaEquiv_symm_comp]
  have : HasLiftingProperty Λ[2,0].ι p := hp _ (by infer_instance)
  obtain ⟨z,hz⟩ := SSet.yonedaEquiv.symm.surjective sq.lift
  refine ⟨z,SSet.yonedaEquiv.symm.injective ?_,SSet.yonedaEquiv.symm.injective ?_⟩
  · rw [← stdSimplex.δ_comp_yonedaEquiv_symm,hz,← horn.ι_ι 0 2 (by decide),Category.assoc,sq.fac_left]
    exact u
  · rw [← stdSimplex.δ_comp_yonedaEquiv_symm,hz,← horn.ι_ι 0 1 (by decide),Category.assoc,sq.fac_left]
    exact v

lemma reduceDetect [C.Quasicategory] (i : A ⟶ J) (hi : innerAnodyneExtensions i)
    (h : Detect A C) : Detect J C :=
  detectFromSplit (fun x hx => trivialDetects _ (trivialPre i hi) x (h _ (hx.precomp i)))

lemma detectZero [C.Quasicategory] : Detect Δ[0] C := by
  let j : Vertex (Δ[0] : SSet.{u}) := stdSimplex.obj₀Equiv.symm 0
  have e : evaluate C j ≫ diagonal Δ[0] C = 𝟙 _ := by
    unfold diagonal
    rw [← curry_natural_left,← curry_uncurry (𝟙 (Mapping Δ[0] C))]
    apply congrArg curry
    ext n z
    let a := (uncurry (𝟙 (Mapping Δ[0] C))).app n
    exact congrArg (fun t => a (t,z.2)) (show (SSet.const (X := 𝟙_ SSet) j).app n PUnit.unit = z.1 from by apply stdSimplex.ext; intro; omega)
  intro x h
  have w := good_map (diagonal Δ[0] C) (h j)
  change Good (((evaluate C j ≫ diagonal Δ[0] C)).app _ x) at w
  rw [e] at w
  exact w

namespace Prism
open SimplexCategory
variable {n : ℕ} {m : SimplexCategoryᵒᵖ}

def time (i : Fin (n+1)) : ⦋n+1⦌ ⟶ ⦋1⦌ :=
  Hom.mk ⟨fun j => if j.val ≤ i.val then 0 else 1,by
    intro j k h
    dsimp
    split_ifs <;> omega⟩

def piece (i : Fin (n+1)) : Δ[n+1] ⟶ (Δ[1] ⊗ Δ[n] : SSet.{u}) :=
  CartesianMonoidalCategory.lift (stdSimplex.map (time i)) (stdSimplex.σ i)

abbrev Chain (n : ℕ) (m : SimplexCategoryᵒᵖ) := (Δ[1] ⊗ Δ[n] : SSet.{u}).obj m

def Fits (z : Chain n m) (i : Fin (n+1)) : Prop :=
  ∀ t, (stdSimplex.asOrderHom z.1 t = 0 → stdSimplex.asOrderHom z.2 t ≤ i) ∧
    (stdSimplex.asOrderHom z.1 t = 1 → i ≤ stdSimplex.asOrderHom z.2 t)

def total (z : Chain n m) : m.unop ⟶ ⦋n+1⦌ :=
  Hom.mk ⟨fun j => ⟨(stdSimplex.asOrderHom z.1 j).val + (stdSimplex.asOrderHom z.2 j).val, by change _ < n+2; omega⟩,
    by
      intro j k h
      have u := (stdSimplex.asOrderHom z.1).monotone h
      have v := (stdSimplex.asOrderHom z.2).monotone h
      exact Fin.mk_le_mk.mpr (Nat.add_le_add u v)⟩

lemma fits_some (z : Chain n m) : ∃ i, Fits z i := by
  let S := Set.range (fun j : {t // stdSimplex.asOrderHom z.1 t = 0} => stdSimplex.asOrderHom z.2 j.val)
  refine ⟨sSup S,fun t => ⟨fun h => le_sSup (show stdSimplex.asOrderHom z.2 t ∈ S from ⟨⟨t,h⟩,rfl⟩),?_⟩⟩
  intro ht
  apply sSup_le
  rintro _ ⟨j,rfl⟩
  apply (stdSimplex.asOrderHom z.2).monotone
  by_contra! e
  have h := (stdSimplex.asOrderHom z.1).monotone e.le
  rw [j.property,ht] at h
  contradiction

lemma fits_piece (i : Fin 3) :
    Fits (SSet.yonedaEquiv (piece.{u} (n := 2) i)) i := by
  change ∀ j : Fin 4, ((time (n := 2) i).toOrderHom j = 0 → i.predAbove j ≤ i) ∧
    ((time (n := 2) i).toOrderHom j = 1 → i ≤ i.predAbove j)
  fin_cases i <;> decide

lemma total_piece (i : Fin 3) :
    total (SSet.yonedaEquiv (piece.{u} (n := 2) i)) = 𝟙 _ := by
  ext j
  change ((time (n := 2) i).toOrderHom j).val + (i.predAbove j).val = j.val
  revert j i
  decide

lemma square_ext {f g : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C}
    (h : piece 0 ≫ f = piece 0 ≫ g) (k : piece 1 ≫ f = piece 1 ≫ g) : f = g := by
  ext m z
  obtain ⟨i,w⟩ := fits_some z
  have a : (piece i).app m (stdSimplex.objEquiv.symm (total z)) = z := by
    have aux : ∀ (i b a : Fin 2) (t : Fin 3), t.val = a.val + b.val →
        (a = 0 → b ≤ i) ∧ (a = 1 → i ≤ b) →
        (time (n := 1) i).toOrderHom t = a ∧ i.predAbove t = b := by decide
    apply Prod.ext
    · apply stdSimplex.ext
      intro j
      exact (aux i _ _ ((total z).toOrderHom j) rfl (w j)).1
    · apply stdSimplex.ext
      intro j
      exact (aux i _ _ ((total z).toOrderHom j) rfl (w j)).2
  have d : piece i ≫ f = piece i ≫ g := by fin_cases i; exact h; exact k
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app d m) (stdSimplex.objEquiv.symm (total z))
  simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,a] at e
  exact e

variable (u : Fin 3 → C _⦋3⦌)
def Compatible : Prop := C.δ 1 (u 0) = C.δ 1 (u 1) ∧ C.δ 2 (u 1) = C.δ 2 (u 2)

lemma agreeStep (h : Compatible u) (z : Chain 2 m) (i : Fin 2) (l : Fits z i.castSucc)
    (r : Fits z i.succ) :
    C.map (total z).op (u i.castSucc) = C.map (total z).op (u i.succ) := by
  let j : Fin 4 := i.succ.castSucc
  have d : C.δ j (u i.castSucc) = C.δ j (u i.succ) := by
    fin_cases i
    · exact h.1
    · exact h.2
  have w : ∀ t, (total z).toOrderHom t ≠ j := by
    intro t
    have a := (l t).1
    have b := (r t).2
    intro e
    have f : (stdSimplex.asOrderHom z.1 t).val + (stdSimplex.asOrderHom z.2 t).val =
        i.val + 1 := congrArg Fin.val e
    exact (show ∀ (x : Fin 2) (y : Fin 3) (i : Fin 2), (x = 0 → y ≤ i.castSucc) →
      (x = 1 → i.succ ≤ y) → x.val + y.val ≠ i.val+1 from by decide) _ _ i a b f
  have e : factor_δ (total z) j ≫ δ j = total z := factor_δ_spec _ _ w
  rw [← e,op_comp,Functor.map_comp]
  exact congrArg (C.map (factor_δ (total z) j).op ·) d

lemma agree (h : Compatible u) (z : Chain 2 m) {i j : Fin 3} (l : Fits z i) (r : Fits z j) :
    C.map (total z).op (u i) = C.map (total z).op (u j) := by
  have mid (a : Fits z 0) (b : Fits z 2) : Fits z 1 :=
    fun t => ⟨fun e => ((a t).1 e).trans (by decide),fun e => le_trans (by decide) ((b t).2 e)⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact agreeStep u h z 0 l r
  · exact (agreeStep u h z 0 l (mid l r)).trans (agreeStep u h z 1 (mid l r) r)
  · exact (agreeStep u h z 0 r l).symm
  · rfl
  · exact agreeStep u h z 1 l r
  · exact ((agreeStep u h z 0 r (mid r l)).trans (agreeStep u h z 1 (mid r l) l)).symm
  · exact (agreeStep u h z 1 r l).symm
  · rfl

def glue (h : Compatible u) : Δ[1] ⊗ Δ[2] ⟶ C where
  app m := ↾fun z => C.map (total z).op (u (fits_some z).choose)
  naturality := by
    intro m l f
    ext z
    let y := (Δ[1] ⊗ Δ[2] : SSet.{u}).map f z
    have w : Fits y (fits_some z).choose :=
      fun t => (fits_some z).choose_spec (f.unop.toOrderHom t)
    have e : (total y).op = (total z).op ≫ f := rfl
    change C.map (total y).op (u (fits_some y).choose) =
      C.map f (C.map (total z).op (u (fits_some z).choose))
    rw [agree u h y (fits_some y).choose_spec w,e,Functor.map_comp]
    rfl

lemma glue_piece (h : Compatible u) (i : Fin 3) :
    piece i ≫ glue u h = SSet.yonedaEquiv.symm (u i) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  let z := SSet.yonedaEquiv (piece.{u} (n := 2) i)
  change C.map (total z).op (u (fits_some z).choose) = u i
  rw [agree u h z (fits_some z).choose_spec (fits_piece i),total_piece,op_id,C.map_id]
  rfl

def un {n} (x : (Mapping J C) _⦋n⦌) : J ⊗ Δ[n] ⟶ C :=
  uncurry (SSet.yonedaEquiv.symm x)

lemma un_inj {n} : Function.Injective (un (J := J) (C := C) (n := n)) :=
  fun _ _ e => SSet.yonedaEquiv.symm.injective (uncurry_injective e)

lemma un_face {n} (x : (Mapping J C) _⦋n+1⦌) (i : Fin (n+2)) :
    un ((Mapping J C).δ i x) = J ◁ stdSimplex.δ i ≫ un x := by
  unfold un
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,uncurry_natural_left]

lemma evaluate_un {n} (x : (Mapping J C) _⦋n⦌) (j : Vertex J) :
    SSet.yonedaEquiv.symm ((evaluate C j).app _ x) =
      CartesianMonoidalCategory.lift (SSet.const j) (𝟙 Δ[n]) ≫ un x := by
  rw [← SSet.yonedaEquiv_symm_comp,un]
  have w := uncurry_natural_left (SSet.yonedaEquiv.symm x) (𝟙 (Mapping J C))
  rw [Category.comp_id] at w
  rw [w]
  rfl

def side (e : (Mapping Δ[1] C) _⦋1⦌) (i : Fin 2) : C _⦋2⦌ :=
  SSet.yonedaEquiv (piece i ≫ un e)

lemma side_face (e : (Mapping Δ[1] C) _⦋1⦌) (i : Fin 2) (j : Fin 3) :
    SSet.yonedaEquiv.symm (C.δ j (side e i)) = (stdSimplex.δ j ≫ piece i) ≫ un e := by
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,side,Equiv.symm_apply_apply,Category.assoc]

lemma diag (e : (Mapping Δ[1] C) _⦋1⦌) : C.δ 1 (side e 0) = C.δ 1 (side e 1) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [side_face,side_face]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide

lemma eval0 (e : (Mapping Δ[1] C) _⦋1⦌) :
    C.δ 2 (side e 1) = (evaluate C (stdSimplex.obj₀Equiv.symm 0)).app _ e := by
  apply SSet.yonedaEquiv.symm.injective
  rw [side_face,evaluate_un]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide

lemma eval1 (e : (Mapping Δ[1] C) _⦋1⦌) :
    C.δ 0 (side e 0) = (evaluate C (stdSimplex.obj₀Equiv.symm 1)).app _ e := by
  apply SSet.yonedaEquiv.symm.injective
  rw [side_face,evaluate_un]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide

lemma leftEdge (e : (Mapping Δ[1] C) _⦋1⦌) :
    SSet.yonedaEquiv.symm (C.δ 2 (side e 0)) =
      (ρ_ Δ[1]).inv ≫ (Δ[1] ◁ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
        un ((Mapping Δ[1] C).δ 1 e) := by
  rw [side_face,un_face,← Category.assoc,← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide

/-- In the interval case the three maximal tetrahedra of the prism
are filled successively by one inner and two special outer horns. -/
lemma prismFills [C.Quasicategory] (e g : (Mapping Δ[1] C) _⦋1⦌) (h : Point e)
    (w : (Mapping Δ[1] C).δ 1 g = (Mapping Δ[1] C).δ 1 e) :
    ∃ u : Fin 3 → C _⦋3⦌, Compatible u ∧ C.δ 3 (u 0) = side e 0 ∧ C.δ 3 (u 1) = side e 1 ∧
      C.δ 2 (u 0) = side g 0 ∧ C.δ 1 (u 2) = side g 1 := by
  have a : C.δ 2 (side g 0) = C.δ 2 (side e 0) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [leftEdge,leftEdge,w]
  have h₁ : Good (C.δ 0 (side e 0)) := by rw [eval1]; exact h _
  have h₀ : Good (C.δ 2 (side e 1)) := by rw [eval0]; exact h _
  obtain ⟨b,b2,b1⟩ := outerTwo (g := C.δ 0 (side g 0)) h₁ (by rw [← dd202,a,dd202])
  obtain ⟨u₀,_,r₀,s₀,_⟩ := lift31 (toUnit C) PUnit.unit b (side g 0) (side e 0)
    b1 b2 a rfl rfl rfl
  obtain ⟨t,t2,t1⟩ := outerTwo (g := C.δ 1 (side g 1)) h₀ (by
    rw [dd212,← diag g,← diag e,← dd212,← dd212 (side e 0),a])
  obtain ⟨u₁,q₁,r₁,s₁⟩ := outerThree (C.δ 1 u₀) t (side e 1)
    (by rw [← dd312,r₀,diag,t1]) (by rw [← dd313,s₀,diag]) t2 h₀
  obtain ⟨c,c2,c1⟩ := outerTwo (g := C.δ 2 (side g 1)) h₀
    (by rw [dd212,dd212,← t1,← dd212,t2,dd212])
  obtain ⟨u₂,q₂,r₂,_⟩ := outerThree (side g 1) t c t1.symm c1.symm
    (t2.trans c2.symm) (by rw [c2]; exact h₀)
  exact ⟨![u₀,u₁,u₂],⟨q₁.symm,r₁.trans r₂.symm⟩,s₀,s₁,r₀,q₂⟩

lemma glue_restrict (h : Compatible u) (i : Fin 2) (j : Fin 3) (a : Fin 3) (b : Fin 4)
    (eq : piece.{u} i ≫ (Δ[1] ◁ stdSimplex.δ j) = stdSimplex.δ b ≫ piece a) :
    piece i ≫ Δ[1] ◁ stdSimplex.δ j ≫ glue u h = SSet.yonedaEquiv.symm (C.δ b (u a)) := by
  rw [← Category.assoc,eq,Category.assoc,glue_piece,stdSimplex.δ_comp_yonedaEquiv_symm]

lemma detectOne [C.Quasicategory] : Detect Δ[1] C := by
  apply detectFromSplit
  intro e h
  let K := Mapping Δ[1] C
  let g := K.σ 0 (K.δ 1 e)
  obtain ⟨v,w,k,l,r,s⟩ := prismFills e g h (δ_comp_σ_succ_apply 0 _)
  let t := SSet.yonedaEquiv (curry (glue v w))
  have he : un t = glue v w := by rw [un]; unfold t; rw [Equiv.symm_apply_apply,uncurry_curry]
  refine ⟨t,un_inj ?_,un_inj ?_⟩
  · rw [un_face,he]
    apply square_ext
    · rw [glue_restrict v w 0 2 0 3, k,side,Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
    · rw [glue_restrict v w 1 2 1 3, l,side,Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
  · rw [un_face,he]
    apply square_ext
    · rw [glue_restrict v w 0 1 0 2, r,side,Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
    · rw [glue_restrict v w 1 1 2 1, s,side,Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
end Prism

lemma detectSimplex [C.Quasicategory] (n : ℕ) : Detect Δ[n] C := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact detectZero
    | 1 => exact Prism.detectOne
    | n+2 =>
      refine reduceDetect Λ[n+2,1].ι (innerAnodyneExtensions.horn_ι (by simp) (by simp [Fin.lt_def])) ?_
      exact detectCells fun m x => ih m (dim_lt_of_nonDegenerate _ x (n+2))

lemma detect [C.Quasicategory] : Detect J C :=
  detectCells (fun n _ => detectSimplex n)
end Pointwise

theorem pointwiseIso : MappingCore.Expected.pointwiseIso.{u} := by
  intro J C _ x y f
  refine ⟨fun _ => isoEvaluates f,?_⟩
  obtain ⟨e,rfl⟩ := Pointwise.representative f
  intro h
  apply (Pointwise.good_iff e).mp
  apply Pointwise.detect
  intro j
  exact (Pointwise.good_iff (e.map (evaluate C j))).mpr (h j)

open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.MappingCore SSet
namespace Pointwise
variable {C D J A B : SSet.{u}}
open SSet.HomotopyCategory

/- Upper décalage keeps the last vertex fixed. Forgetting that vertex
turns an outer lifting problem into one of lower dimension. -/
namespace Dec
open SimplexCategory

def append {a b : SimplexCategory} (f : a ⟶ b) : ⦋a.len+1⦌ ⟶ ⦋b.len+1⦌ :=
  Hom.mk ⟨Fin.lastCases (Fin.last (b.len+1)) (fun i => (f.toOrderHom i).castSucc), by
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact fun _ => le_rfl
    · intro e; exact False.elim ((Fin.castSucc_lt_last _).not_ge e)
    · intro; simp; exact Fin.le_last _
    · simp only [Fin.lastCases_castSucc, Fin.castSucc_le_castSucc_iff]; exact f.toOrderHom.monotone (a := _) (b := _)⟩

lemma append_last {a b : SimplexCategory} (f : a ⟶ b) :
    (append f).toOrderHom (Fin.last _) = Fin.last _ := by
  change Fin.lastCases (motive := fun _ : Fin (a.len+2) => Fin (b.len+2))
    (Fin.last _) (fun j => (f.toOrderHom j).castSucc) (Fin.last (a.len+1)) = _
  simp

lemma append_cast {a b : SimplexCategory} (f : a ⟶ b) (i : Index a) :
    (append f).toOrderHom i.castSucc = (f.toOrderHom i).castSucc := by
  change Fin.lastCases (motive := fun _ : Fin (a.len+2) => Fin (b.len+2))
    (Fin.last _) (fun j => (f.toOrderHom j).castSucc) (i.castSucc) = _
  simp

lemma append_id (a : SimplexCategory) : append (𝟙 a) = 𝟙 _ := by
  ext : 2
  funext i
  induction i using Fin.lastCases
  · exact append_last _
  · exact append_cast _ _

lemma append_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    append (f ≫ g) = append f ≫ append g := by
  ext : 2
  funext i
  change _ = (append g).toOrderHom ((append f).toOrderHom i)
  induction i using Fin.lastCases
  · rw [append_last,append_last,append_last]
  · rw [append_cast,append_cast,append_cast]; rfl

lemma append_face {n : ℕ} (i : Fin (n+2)) : append (δ i) = δ i.castSucc := by
  ext : 2
  funext j
  change (append (δ i)).toOrderHom j = i.castSucc.succAbove j
  induction j using Fin.lastCases with
  | last =>
    rw [append_last,Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))]
    rfl
  | cast j =>
    rw [append_cast]
    change (i.succAbove j).castSucc = _
    by_cases h : j.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ h,
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)]
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (le_of_not_gt h))]
      rfl

lemma append_naturality {a b : SimplexCategory} (f : a ⟶ b) :
    δ (Fin.last (a.len+1)) ≫ append f = f ≫ δ (Fin.last (b.len+1)) := by
  ext : 2
  funext i
  change (append f).toOrderHom ((Fin.last _).succAbove i) =
    (Fin.last _).succAbove (f.toOrderHom i)
  rw [Fin.succAbove_last,Fin.succAbove_last,append_cast]

def dec (C : SSet.{u}) : SSet.{u} where
  obj m := C _⦋m.unop.len+1⦌
  map f := C.map (append f.unop).op
  map_id := by intro; rw [unop_id,append_id,op_id,C.map_id]
  map_comp := by intros; rw [unop_comp,append_comp,op_comp,C.map_comp]

def drop (C : SSet.{u}) : dec C ⟶ C where
  app m := C.δ (Fin.last (m.unop.len+1))
  naturality := by
    intro m l f
    change C.map (append f.unop).op ≫ C.map (δ (Fin.last _)).op =
      C.map (δ (Fin.last _)).op ≫ C.map f
    rw [← C.map_comp,← C.map_comp,← op_comp,append_naturality]
    rfl

def map (p : C ⟶ D) : dec C ⟶ dec D where
  app _ := p.app _
  naturality _ _ f := p.naturality (append f.unop).op

lemma face (C : SSet.{u}) {n} (i : Fin (n+2)) (z : (dec C) _⦋n+1⦌) :
    (dec C).δ i z = C.δ i.castSucc z := by
  change C.map (append (δ i)).op z = _
  rw [append_face]
  rfl

def Compat {n : ℕ} (i : Fin (n+3)) (x : Fin (n+3) → C _⦋n+1⦌) : Prop :=
  ∀ j k : Fin (n+3), j ≠ i → k ≠ i → ∀ h : j < k,
    C.δ (k.pred (Fin.ne_zero_of_lt h)) (x j) = C.δ (j.castPred (Fin.ne_last_of_lt h)) (x k)

def Over (p : C ⟶ D) {n : ℕ} (i : Fin (n+3)) : Prop :=
  ∀ (x : Fin (n+3) → C _⦋n+1⦌) (y : D _⦋n+2⦌), Compat i x →
    (∀ j, j ≠ i → p.app _ (x j) = D.δ j y) →
    ∃ z : C _⦋n+2⦌, (∀ j, j ≠ i → C.δ j z = x j) ∧ p.app _ z = y

lemma hlp {p : C ⟶ D} {n} {i : Fin (n+3)} (h : Over p i) :
    HasLiftingProperty Λ[n+2,i].ι p := by
  classical
  refine ⟨fun {a b} sq => ?_⟩
  let f := fun j (hj : j ≠ i) => horn.ι i j hj ≫ a
  let x := fun j => if hj : j ≠ i then SSet.yonedaEquiv (f j hj)
    else SSet.yonedaEquiv (f (if i = 0 then Fin.last _ else 0) (by split <;> simp_all [ne_comm]))
  have u (j) (hj : j ≠ i) : x j = SSet.yonedaEquiv (f j hj) := dite_eq_left hj
  have w : Compat i x := by
    intro j k hj hk l
    rw [u j hj,u k hk,← stdSimplex.yonedaEquiv_δ_comp,← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg SSet.yonedaEquiv ((horn.IsCompatible.of_hom a).δ_pred_comp j k hj hk l)
  obtain ⟨z,hz,e⟩ := h x (SSet.yonedaEquiv b) w (by
    intro j hj
    rw [u j hj,← SSet.yonedaEquiv_comp,← stdSimplex.yonedaEquiv_δ_comp]
    unfold f
    rw [Category.assoc,sq.w,← Category.assoc,horn.ι_ι])
  refine ⟨⟨SSet.yonedaEquiv.symm z,?_,?_⟩⟩
  · apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm,hz _ hj,u _ hj,
      Equiv.symm_apply_apply]
  · rw [SSet.yonedaEquiv_symm_comp,e,Equiv.symm_apply_apply]

def addLast {n} (x : Fin (n+3) → (dec C) _⦋n+1⦌) (y : C _⦋n+2⦌) : Fin (n+4) → C _⦋n+2⦌ :=
  Fin.lastCases y x

lemma last_add {n} (x : Fin (n+3) → (dec C) _⦋n+1⦌) (y : C _⦋n+2⦌) :
    addLast x y (Fin.last _) = y := by exact Fin.lastCases_last (motive := fun _ => C _⦋n+2⦌) (last := y) (cast := x)

lemma cast_add {n} (x : Fin (n+3) → (dec C) _⦋n+1⦌) (y : C _⦋n+2⦌) (j) :
    addLast x y j.castSucc = x j := by exact Fin.lastCases_castSucc (motive := fun _ => C _⦋n+2⦌) (last := y) (cast := x) j

lemma compatUp {n} {i : Fin (n+3)} {x : Fin (n+3) → (dec C) _⦋n+1⦌}
    (h : Compat i x) (y : C _⦋n+2⦌)
    (w : ∀ j, j ≠ i → (drop C).app _ (x j) = C.δ j y) :
    Compat i.castSucc (C := C) (addLast x y) := by
  intro j k hj hk lt
  induction k using Fin.lastCases with
  | last =>
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt lt)
    rw [last_add,cast_add]
    exact w j (by simpa using hj)
  | cast k =>
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt lt)
    rw [cast_add,cast_add]
    have e := h j k (by simpa using hj) (by simpa using hk) (by simpa using lt)
    rw [face,face] at e
    exact e

lemma dropOver [C.Quasicategory] {n} {i : Fin (n+3)} (hi : 0 < i) : Over (drop C) i := by
  intro x y h w
  have : InnerFibration (toUnit C) := (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  obtain ⟨z,e,_⟩ := innerLift (toUnit C) i.castSucc (by simpa) (Fin.castSucc_lt_last _)
    (addLast x y) PUnit.unit (compatUp h y w) (fun _ _ => rfl)
  refine ⟨z,fun j hj => ?_,?_⟩
  · refine (face C j _).trans ?_
    exact (e j.castSucc (by simpa)).trans (cast_add x y j)
  · exact (e (Fin.last _) (Fin.castSucc_lt_last i).ne').trans (last_add x y)

instance [C.Quasicategory] : InnerFibration (drop C) := by
  constructor
  rintro _ _ _ ⟨i,h,_⟩
  exact hlp (dropOver h)

instance [C.Quasicategory] : (dec C).Quasicategory := quasicategory_of_innerFibration (drop C)

def relative (p : C ⟶ D) : dec C ⟶ fiberProduct p (drop D) :=
  pairOver (drop C) (map p) (by
    ext n z
    exact δ_naturality_apply p _ z)

lemma relativeOver (p : C ⟶ D) [InnerFibration p] {n} {i : Fin (n+3)} (hi : 0 < i) :
    Over (relative p) i := by
  intro x y h w
  have c := compatUp h y.val.1 (fun j hj => congrArg (fun t => t.val.1) (w j hj))
  obtain ⟨z,e,u⟩ := innerLift p i.castSucc (by simpa) (Fin.castSucc_lt_last _)
    (addLast x y.val.1) y.val.2 c (by
      intro j hj
      induction j using Fin.lastCases with
      | last => rw [last_add]; exact y.property
      | cast j =>
        rw [cast_add]
        have r := congrArg (fun t => t.val.2) (w j (by simpa using hj))
        exact r.trans (face D j y.val.2))
  refine ⟨z,fun j hj => ?_,Subtype.ext (Prod.ext ?_ u)⟩
  · refine (face C j _).trans ?_
    exact (e j.castSucc (by simpa)).trans (cast_add x _ j)
  · exact (e (Fin.last _) (Fin.castSucc_lt_last i).ne').trans (last_add x _)

instance (p : C ⟶ D) [InnerFibration p] : InnerFibration (relative p) := by
  constructor
  rintro _ _ _ ⟨i,h,_⟩
  exact hlp (relativeOver p h)

lemma baseInner (f : C ⟶ B) (g : A ⟶ B) [InnerFibration g] :
    InnerFibration (first f g) := by
  constructor
  exact MorphismProperty.of_isPullback (fiberProductSquare f g).flip (mem_innerFibrations g)

instance [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) :
    (fiberProduct p (drop D)).Quasicategory := by
  have := baseInner p (drop D)
  exact quasicategory_of_innerFibration (first p (drop D))

end Dec

def AllGood (C : SSet.{u}) := ∀ e : C _⦋1⦌, Good e

lemma all_of_split (h : ∀ x : C _⦋1⦌, ∃ z : C _⦋2⦌,
    C.δ 2 z = x ∧ C.δ 1 z = C.σ 0 (C.δ 1 x)) : AllGood C := by
  intro e
  obtain ⟨t,u,v⟩ := h e
  obtain ⟨d,l⟩ := splitTriangle (Edge.mk' e) t u v
  obtain ⟨t',u',v'⟩ := h d.edge
  rw [d.src_eq] at v'
  obtain ⟨a,k⟩ := splitTriangle d t' u' v'
  have w : homMk (Edge.mk' e) = homMk a := by
    rw [← Category.comp_id (homMk (Edge.mk' e)),← k,← Category.assoc,l,Category.id_comp]
  exact ⟨homMk d,l,by rw [w,k]⟩

lemma op_all [C.Quasicategory] (h : AllGood C) : AllGood C.op := by
  apply all_of_split
  intro x
  obtain ⟨T,_,u,v,_⟩ := makeInverse (h (opObjEquiv x))
  refine ⟨opObjEquiv.symm (C.δ 0 T),?_,?_⟩
  · rw [op_δ,Equiv.apply_symm_apply]
    exact (congrArg opObjEquiv.symm u).trans (opObjEquiv.symm_apply_apply _)
  · rw [op_δ,Equiv.apply_symm_apply,op_σ,op_δ,Equiv.apply_symm_apply]
    exact congrArg opObjEquiv.symm v

open Dec

lemma rightLiftGood [D.Quasicategory] (p : C ⟶ D) (l : Over p (n := 0) 2)
    (h : AllGood D) : AllGood C := by
  have r (e : C _⦋1⦌) : ∃ z : C _⦋2⦌,
      C.δ 0 z = e ∧ C.δ 1 z = C.σ 0 (C.δ 0 e) := by
    obtain ⟨T,_,u,v,_⟩ := makeInverse (h (p.app _ e))
    let g := C.σ 0 (C.δ 0 e)
    let x : Fin 3 → C _⦋1⦌ := ![e,g,e]
    obtain ⟨z,w,_⟩ := l x (D.δ 0 T) (by
      intro j k hj hk t
      fin_cases j <;> fin_cases k <;> first | contradiction | exact (δ_comp_σ_self_apply 0 _).symm)
      (by
        intro j hj
        fin_cases j
        · exact u.symm
        · change p.app _ (C.σ 0 (C.δ 0 e)) = D.δ 1 (D.δ 0 T)
          rw [σ_naturality_apply,δ_naturality_apply,v]
        · contradiction)
    exact ⟨z,w 0 (by decide),w 1 (by decide)⟩
  have split {x y : Vertex C} (e : Edge x y) : ∃ d : Edge y x, homMk d ≫ homMk e = 𝟙 _ := by
    obtain ⟨t,u,v⟩ := r e.edge
    rw [e.tgt_eq] at v
    let d := Edge.mk (C.δ 2 t) (x₀ := y) (x₁ := x)
      ((δ_comp_δ_apply (i := 1) (j := 1) (by decide) t).trans (by change C.δ 1 (C.δ 1 t) = y; rw [v]; exact δ_comp_σ_succ_apply 0 _))
      ((δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).trans (by change C.δ 1 (C.δ 0 t) = x; rw [u,e.src_eq]))
    refine ⟨d,?_⟩
    rw [← homMk_id]
    exact homMk_comp_homMk (Edge.CompStruct.mk t rfl u v)
  intro e
  obtain ⟨d,l⟩ := split (Edge.mk' e)
  obtain ⟨a,k⟩ := split d
  have w : homMk a = homMk (Edge.mk' e) := by
    rw [← Category.comp_id (homMk a),← l,← Category.assoc,k,Category.id_comp]
  exact ⟨homMk d,by rw [← w,k],l⟩

lemma dec_all [C.Quasicategory] (h : AllGood C) : AllGood (dec C) :=
  rightLiftGood (drop C) (dropOver (by decide)) h

/-- A relative first horn in dimension n+3 is a first horn for the
relative décalage map in dimension n+2, with the last face in its base.
All edges upstairs remain invertible because drop lifts last 2-horns. -/
lemma overZero (n : ℕ) [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D)
    [InnerFibration p] (h : AllGood C) : Dec.Over p (n := n) 0 := by
  induction n generalizing C D with
  | zero =>
    intro x y k w
    obtain ⟨z,u,v,l⟩ := relativeTwo p (x 2) (x 1) (h _)
      (k 1 2 (by decide) (by decide) (by decide)) y (w 2 (by decide)).symm (w 1 (by decide)).symm
    refine ⟨z,?_,l⟩
    intro j hj
    fin_cases j
    · contradiction
    · exact v
    · exact u
  | succ n ih =>
    intro x y k w
    let a : Fin (n+3) → (dec C) _⦋n+1⦌ := fun j => x j.castSucc
    let b : (fiberProduct p (drop D)) _⦋n+2⦌ :=
      ⟨(x (Fin.last _),y),w (Fin.last _) (by simp)⟩
    have c : Compat (C := dec C) 0 a := by
      intro j l hj hl e
      rw [face,face]
      exact k j.castSucc l.castSucc (by simpa) (by simpa) (Fin.castSucc_lt_castSucc_iff.mpr e)
    obtain ⟨z,u,v⟩ := ih (relative p) (dec_all h) a b c (by
      intro j hj
      apply Subtype.ext
      apply Prod.ext
      · exact k j.castSucc (Fin.last _) (by simpa) (by simp) (Fin.castSucc_lt_last _)
      · exact (w j.castSucc (by simpa)).trans (face D j y).symm)
    refine ⟨z,?_,congrArg (fun t => t.val.2) v⟩
    intro j hj
    induction j using Fin.lastCases with
    | last => exact congrArg (fun t => t.val.1) v
    | cast j => exact (face C j z).symm.trans (u j (by simpa using hj))


lemma compatOp {n} {i : Fin (n+3)} {x : Fin (n+3) → C _⦋n+1⦌} (h : Compat i x) :
    Compat (C := C.op) i.rev (fun j => opObjEquiv.symm (x j.rev)) := by
  intro j k hj hk l
  rw [op_δ,op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  apply congrArg
  convert (h k.rev j.rev (by grind) (by grind) (by grind)).symm using 2 <;>
    grind [Fin.castPred]

lemma compatUnop {n} {i : Fin (n+3)} {x : Fin (n+3) → C.op _⦋n+1⦌} (h : Compat i x) :
    Compat (C := C) i.rev (fun j => opObjEquiv (x j.rev)) := by
  intro j k hj hk l
  rw [δ_opObjEquiv,δ_opObjEquiv]
  apply congrArg
  convert (h k.rev j.rev (by grind) (by grind) (by grind)).symm using 2 <;>
    grind [Fin.castPred]

lemma overOp {p : C ⟶ D} {n} {i : Fin (n+3)} (h : Dec.Over p i.rev) :
    Dec.Over (SSet.opFunctor.map p) i := by
  intro x y k w
  obtain ⟨z,u,v⟩ := h _ (opObjEquiv y) (compatUnop k) (by
    intro j hj
    rw [δ_opObjEquiv,← w _ (by grind)]
    rfl)
  refine ⟨opObjEquiv.symm z,?_,?_⟩
  · intro j hj
    rw [op_δ,Equiv.apply_symm_apply,u _ (by grind),Fin.rev_rev,Equiv.symm_apply_apply]
  · rw [opFunctor_map,Equiv.apply_symm_apply,v,Equiv.symm_apply_apply]

lemma overUnop {p : C ⟶ D} {n} {i : Fin (n+3)} (h : Dec.Over (SSet.opFunctor.map p) i.rev) :
    Dec.Over p i := by
  intro x y k w
  obtain ⟨z,u,v⟩ := h _ (opObjEquiv.symm y) (compatOp k) (by
    intro j hj
    rw [opFunctor_map,op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply,w _ (by grind)])
  refine ⟨opObjEquiv z,?_,congrArg opObjEquiv v⟩
  intro j hj
  rw [δ_opObjEquiv,u _ (by grind),Fin.rev_rev,Equiv.apply_symm_apply]

lemma innerOp (p : C ⟶ D) [InnerFibration p] : InnerFibration (opFunctor.map p) := by
  constructor
  rintro _ _ _ ⟨i,l,r⟩
  apply hlp
  exact overOp (fun x y => innerLift p i.rev (by grind) (by grind) x y)

lemma quasiOp (C : SSet.{u}) [C.Quasicategory] : C.op.Quasicategory := by
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  have := innerOp (toUnit C)
  have : (𝟙_ SSet.{u}).KanComplex := by
    apply kanOfExtensions
    intro T U i h p
    exact ⟨toUnit _,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  exact quasicategory_of_innerFibration (opFunctor.map (toUnit C))

lemma allHorns [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (h : AllGood C) {n} (i : Fin (n+3)) : Dec.Over p i := by
  by_cases e : i = 0
  · subst i; exact overZero n p h
  by_cases l : i = Fin.last _
  · apply overUnop
    rw [l,Fin.rev_last]
    have := quasiOp C
    have := quasiOp D
    have := innerOp p
    exact overZero n _ (op_all h)
  exact fun x y => innerLift p i (Fin.pos_of_ne_zero e) (Fin.lt_last_iff_ne_last.mpr l) x y

lemma unitKan : (𝟙_ SSet.{u}).KanComplex := by
  apply kanOfExtensions
  intro T U i h p
  exact ⟨toUnit _,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩

lemma kanOfGood [C.Quasicategory] (h : AllGood C) : C.KanComplex := by
  have := unitKan.{u}
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  rw [KanComplex.iff]
  intro n i f hf
  cases n with
  | zero =>
    refine ⟨stdSimplex.σ 0 ≫ f (1-i) (by fin_cases i <;> decide),?_⟩
    intro j hj
    have e : j = 1-i := by fin_cases i <;> fin_cases j <;> first | contradiction | decide
    subst j
    rw [← Category.assoc]
    have u : stdSimplex.δ (1-i) ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{u}) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective
      fin_cases i <;> decide
    rw [u,Category.id_comp]
  | succ n =>
    have := hlp (allHorns (toUnit C) h i)
    obtain ⟨a,w⟩ := hf.exists_desc
    have sq : CommSq a Λ[n+2,i].ι (toUnit C) (toUnit _) :=
      ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
    refine ⟨sq.lift,fun j hj => ?_⟩
    rw [← horn.ι_ι i j hj,Category.assoc,sq.fac_left,w]

lemma productQuasi [C.Quasicategory] [D.Quasicategory] : (C ⊗ D).Quasicategory where
  hornFilling' n i a l r := by
    obtain ⟨x,u⟩ := Quasicategory.hornFilling l r (a ≫ fst C D)
    obtain ⟨y,v⟩ := Quasicategory.hornFilling l r (a ≫ snd C D)
    exact ⟨CartesianMonoidalCategory.lift x y, CartesianMonoidalCategory.hom_ext _ _ u v⟩

open GeoVolumeTwo.MotKan in
lemma endsInner (C : SSet.{u}) [C.Quasicategory] :
    InnerFibration (ends (evalAt C 1 0) (evalAt C 1 1)) := by
  constructor
  rintro _ _ _ ⟨i,l,r⟩
  refine ⟨fun {p b} sq => ?_⟩
  let d := (β_ _ _).hom ≫ both (b ≫ fst _ _) (b ≫ snd _ _)
  let q := (pre ∂Δ[1].ι).app C
  have h := end_condition.mp (show (Λ[_,i].ι ≫ b) ≫ ends (fst C C) (snd C C) =
    p ≫ ends (evalAt C 1 0) (evalAt C 1 1) from sq.w.symm)
  have w : Λ[_,i].ι ≫ curry d = p ≫ q := by
    apply uncurry_injective
    unfold q
    rw [uncurry_natural_left,uncurry_curry,uncurry_pre_app]
    apply (cancel_epi (β_ _ (∂Δ[1] : SSet)).hom).mp
    apply both_ext
    · exact h.1.symm
    · exact h.2.symm
  have : HasLiftingProperty Λ[_,i].ι q := mem_innerFibrations q _ ⟨i,l,r⟩
  have s : CommSq p Λ[_,i].ι q (curry d) := ⟨w.symm⟩
  have e := congrArg uncurry s.fac_right
  unfold q at e
  rw [uncurry_pre_app,uncurry_curry] at e
  refine ⟨⟨s.lift,s.fac_left,?_⟩⟩
  apply Eq.symm
  exact (end_condition (a := b) (p := s.lift) (f := fst C C) (g := snd C C)).mpr
    ⟨congrArg ((ins _ 0 ≫ (β_ _ _).hom) ≫ ·) e,congrArg ((ins _ 1 ≫ (β_ _ _).hom) ≫ ·) e⟩

lemma pathsQuasi {A C : SSet.{u}} [A.Quasicategory] [C.Quasicategory] (f g : A ⟶ C) :
    (paths f g).Quasicategory := by
  unfold paths
  have := endsInner C
  have := baseInner (ends f g) (ends (evalAt C 1 0) (evalAt C 1 1))
  exact quasicategory_of_innerFibration (first (ends f g) (ends (evalAt C 1 0) (evalAt C 1 1)))

lemma goodConstant (C : SSet.{u}) (x : Vertex C) : Good (C.σ 0 x) := by
  apply (good_iff (Edge.id x)).mpr
  rw [homMk_id]
  infer_instance

lemma goodInFiber [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) [InnerFibration p]
    (b : Vertex B) (h : ∀ z : (fiberProduct p (SSet.const (X := 𝟙_ SSet) b)) _⦋1⦌,
      Good z.val.1) : AllGood (fiberProduct p (SSet.const (X := 𝟙_ SSet) b)) := by
  apply all_of_split
  intro e
  let X := fiberProduct p (SSet.const (X := 𝟙_ SSet) b)
  let g := X.σ 0 (X.δ 1 e)
  let c := SSet.const (X := 𝟙_ SSet) b
  have d : A.δ 1 g.val.1 = A.δ 1 e.val.1 :=
    congrArg (fun t => t.val.1) (δ_comp_σ_succ_apply (S := X) 0 (X.δ 1 e))
  obtain ⟨t,l,r,w⟩ := relativeTwo p e.val.1 g.val.1 (h e) d (c.app _ PUnit.unit)
    (by rw [← δ_naturality_apply]; exact e.property.symm)
    (by rw [← δ_naturality_apply]; exact g.property.symm)
  exact ⟨⟨(t,PUnit.unit),w⟩,Subtype.ext (Prod.ext l rfl),Subtype.ext (Prod.ext r rfl)⟩

lemma map_good [C.Quasicategory] (x y : Vertex C) : AllGood (mappingSpace x y) := by
  apply all_of_split
  intro e
  let X := mappingSpace x y
  let g := X.σ 0 (X.δ 1 e)
  let p := ends (evalAt C 1 0) (evalAt C 1 1)
  let c := ends (SSet.const (X := 𝟙_ SSet) x) (SSet.const y)
  have hp : InnerFibration p := endsInner _
  have : (C ⊗ C).Quasicategory := productQuasi
  have h : Good e.val.2 := by
    apply detect
    intro j
    have v : j = stdSimplex.obj₀Equiv.symm 0 ∨ j = stdSimplex.obj₀Equiv.symm 1 := by
      obtain ⟨k,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
      fin_cases k <;> simp
    rcases v with rfl|rfl
    · have q : (evalAt C 1 0).app _ e.val.2 = C.σ 0 x := by
        have w := congrArg Prod.fst e.property.symm
        exact w.trans (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op x) (by exact Subsingleton.elim _ _))
      change Good ((evalAt C 1 0).app _ e.val.2)
      rw [q]; exact goodConstant _ _
    · have q : (evalAt C 1 1).app _ e.val.2 = C.σ 0 y := by
        have w := congrArg Prod.snd e.property.symm
        exact w.trans (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op y) (by exact Subsingleton.elim _ _))
      change Good ((evalAt C 1 1).app _ e.val.2)
      rw [q]; exact goodConstant _ _
  have d : (Mapping Δ[1] C).δ 1 g.val.2 = (Mapping Δ[1] C).δ 1 e.val.2 :=
    congrArg (fun t => t.val.2) (δ_comp_σ_succ_apply (S := X) 0 (X.δ 1 e))
  obtain ⟨t,l,r,w⟩ := relativeTwo p _ _ h d (c.app _ PUnit.unit)
    (by rw [← δ_naturality_apply]; exact e.property)
    (by rw [← δ_naturality_apply]; exact g.property)
  exact ⟨⟨(PUnit.unit,t),w.symm⟩,Subtype.ext (Prod.ext rfl l),Subtype.ext (Prod.ext rfl r)⟩

theorem mappingKan [C.Quasicategory] (x y : Vertex C) : (mappingSpace x y).KanComplex := by
  have := unitKan.{u}
  have : (mappingSpace x y).Quasicategory := pathsQuasi _ _
  exact kanOfGood (map_good x y)

lemma op_good [C.Quasicategory] {e : C _⦋1⦌} (h : Good e) :
    Good (opObjEquiv.symm e) := by
  unfold Good at h
  obtain ⟨a,ha⟩ := representative (inv (homMk (Edge.mk' e)))
  obtain ⟨t⟩ := triangle a (Edge.mk' e) (.id _) (by erw [ha,IsIso.inv_hom_id,homMk_id])
  obtain ⟨s⟩ := triangle (Edge.mk' e) a (.id _) (by erw [ha,IsIso.hom_inv_id,homMk_id])
  let b := Edge.mk' (X := C.op) (opObjEquiv.symm e)
  obtain ⟨d,l⟩ := splitTriangle b (opObjEquiv.symm t.simplex)
    (by rw [op_δ,Equiv.apply_symm_apply]; exact congrArg opObjEquiv.symm t.d₀)
    (by rw [op_δ,op_σ,op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
        exact congrArg opObjEquiv.symm t.d₁)
  -- The second triangle supplies a left inverse.
  let f := Edge.mk (X := C.op) (opObjEquiv.symm a.edge)
    (x₀ := C.op.δ 0 b.edge) (x₁ := C.op.δ 1 b.edge)
    (by unfold b; rw [Edge.mk'_edge,op_δ,op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
        exact congrArg opObjEquiv.symm a.tgt_eq)
    (by unfold b; rw [Edge.mk'_edge,op_δ,op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
        exact congrArg opObjEquiv.symm a.src_eq)
  have r : homMk f ≫ homMk b = 𝟙 _ := by
    rw [← homMk_id]
    apply homMk_comp_homMk
    exact Edge.CompStruct.mk (opObjEquiv.symm s.simplex)
      (by rw [op_δ,Equiv.apply_symm_apply]; exact congrArg opObjEquiv.symm s.d₀)
      (by rw [op_δ,Equiv.apply_symm_apply]; exact congrArg opObjEquiv.symm s.d₂)
      (by change _ = C.op.σ 0 (C.op.δ 0 (opObjEquiv.symm e))
          rw [op_δ,op_σ,op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
          exact congrArg opObjEquiv.symm s.d₁)
  have w : homMk f = homMk d := by
    erw [← Category.comp_id (homMk f),← l,← Category.assoc,r,Category.id_comp]
  exact ⟨homMk d,l,by erw [← w,r]; rfl⟩

lemma relativeRight [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (e g : C _⦋1⦌) (h : Good e) (l : C.δ 0 g = C.δ 0 e)
    (y : D _⦋2⦌) (y0 : D.δ 0 y = p.app _ e) (y1 : D.δ 1 y = p.app _ g) :
    ∃ t : C _⦋2⦌, C.δ 0 t = e ∧ C.δ 1 t = g ∧ p.app _ t = y := by
  have := quasiOp C
  have := quasiOp D
  have := innerOp p
  obtain ⟨t,u,v,w⟩ := relativeTwo (opFunctor.map p) (opObjEquiv.symm e)
    (opObjEquiv.symm g) (op_good h)
    (by rw [op_δ,op_δ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]; exact congrArg opObjEquiv.symm l)
    (opObjEquiv.symm y)
    (by rw [op_δ,Equiv.apply_symm_apply]; exact congrArg opObjEquiv.symm y0)
    (by rw [op_δ,Equiv.apply_symm_apply]; exact congrArg opObjEquiv.symm y1)
  refine ⟨opObjEquiv t,?_,?_,congrArg opObjEquiv w⟩
  · rw [δ_opObjEquiv]; exact congrArg opObjEquiv u
  · rw [δ_opObjEquiv]; exact congrArg opObjEquiv v

end Pointwise
namespace Pointwise
namespace Comparison
open Pointwise
variable {C D J A B T U Q : SSet.{u}}

abbrev Arr (C : SSet.{u}) := Mapping Δ[1] C
abbrev Tri (C : SSet.{u}) := Mapping Δ[2] C
abbrev src (C : SSet.{u}) := evalAt C 1 0
abbrev tgt (C : SSet.{u}) := evalAt C 1 1

lemma face_flip (t : T ⟶ Tri C) (i : Fin 3) :
    (Mapping T C).δ i ((flip T C 2).symm t) = (flip T C 1).symm (t ≫ edgeRestriction C i) := by
  apply (flip T C 1).injective
  rw [flip_face,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

lemma pre_flip (f : U ⟶ T) {n} (t : T ⟶ Mapping Δ[n] C) :
    ((pre f).app C).app _ ((flip T C n).symm t) = (flip U C n).symm (f ≫ t) := by
  apply (flip U C n).injective
  rw [flip_pre,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

lemma eval_flip (e : T ⟶ Arr C) (j : Vertex T) :
    (evaluate C j).app _ ((flip T C 1).symm e) =
      SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) (e.app _ j))) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Prism.evaluate_un,Equiv.symm_apply_apply,← SSet.const_comp,uncurry_natural_left]
  obtain ⟨x,rfl⟩ := (flip T C 1).surjective e
  rw [Equiv.symm_apply_apply,flip_def,uncurry_curry]
  rfl

lemma flip_ends (e : T ⟶ Arr C) (j : Fin 2) :
    (flip T C 0) ((Mapping T C).δ j ((flip T C 1).symm e)) =
      e ≫ evalAt C 1 j.rev ≫ diagonal Δ[0] C := by
  rw [flip_face,Equiv.apply_symm_apply]
  apply uncurry_injective
  rw [← Category.assoc,diagonal,uncurry_pre_app,uncurry_natural_left,uncurry_curry]
  rw [← end_uncurry]
  change _ = (snd Δ[0] T ≫ atEnd j.rev T) ≫ uncurry e
  congr 1
  ext m z
  · apply stdSimplex.ext
    intro k
    change j.succAbove (stdSimplex.asOrderHom z.1 k) = j.rev
    have h : stdSimplex.asOrderHom z.1 k = 0 := by omega
    rw [h]; fin_cases j <;> decide
  · rfl

lemma diagZeroMono (C : SSet.{u}) : Mono (diagonal Δ[0] C) := by
  have k : diagonal Δ[0] C ≫ evaluate C (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = 𝟙 _ := by
    let j : Vertex (Δ[0] : SSet.{u}) := stdSimplex.obj₀Equiv.symm 0
    let f := diagonal Δ[0] C
    have h := uncurry_natural_left f (𝟙 (Mapping Δ[0] C))
    rw [Category.comp_id] at h
    change f ≫ evaluate C j = _
    have l : f ≫ evaluate C j =
        CartesianMonoidalCategory.lift (SSet.const j) (𝟙 C) ≫ uncurry f := by rw [h]; rfl
    rw [l]
    unfold f diagonal
    rw [uncurry_curry]
    rfl
  exact mono_of_mono_fac k

lemma endpoint_iff (e g : T ⟶ Arr C) (i j : Fin 2) :
    (Mapping T C).δ i ((flip T C 1).symm e) = (Mapping T C).δ j ((flip T C 1).symm g) ↔
    e ≫ evalAt C 1 i.rev = g ≫ evalAt C 1 j.rev := by
  have := diagZeroMono C
  rw [← (flip T C 0).injective.eq_iff,flip_ends,flip_ends,← Category.assoc,← Category.assoc,cancel_mono]

lemma kanGood (C : SSet.{u}) [C.KanComplex] : AllGood C := by
  apply all_of_split
  intro x
  let g := C.σ 0 (C.δ 1 x)
  have h : C.δ 1 g = C.δ 1 x := δ_comp_σ_succ_apply 0 _
  obtain ⟨a,u,v⟩ := horn₂₀.isPushout.exists_desc (SSet.yonedaEquiv.symm x)
    (SSet.yonedaEquiv.symm g) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm,
      stdSimplex.δ_comp_yonedaEquiv_symm,h])
  obtain ⟨b,e⟩ := KanComplex.hornFilling a
  obtain ⟨z,rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  refine ⟨z,SSet.yonedaEquiv.symm.injective ?_,SSet.yonedaEquiv.symm.injective ?_⟩
  · rw [← stdSimplex.δ_comp_yonedaEquiv_symm,← horn.ι_ι 0 2 (by decide),Category.assoc,← e]
    exact u
  · rw [← stdSimplex.δ_comp_yonedaEquiv_symm,← horn.ι_ι 0 1 (by decide),Category.assoc,← e]
    exact v

lemma flip_map {n} (e : T ⟶ Mapping Δ[n] C) (q : C ⟶ D) :
    (flip T D n).symm (e ≫ (ihom Δ[n]).map q) =
    ((ihom T).map q).app _ ((flip T C n).symm e) := by
  obtain ⟨x,rfl⟩ := (flip T C n).surjective e
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_eq,flip_def,flip_def,← SSet.yonedaEquiv_symm_comp,
    ← curry_natural_right,Category.assoc,uncurry_natural_right]

lemma composite [C.Quasicategory] {a b : C _⦋1⦌} (e : C.δ 0 a = C.δ 1 b) :
    ∃ t : C _⦋2⦌, C.δ 2 t = a ∧ C.δ 0 t = b := by
  have : InnerFibration (toUnit C) := (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  obtain ⟨t,u,v,_⟩ := lift21 (toUnit C) PUnit.unit b a e.symm rfl rfl
  exact ⟨t,v,u⟩

lemma faceEnds (t : T ⟶ Tri C) :
    ((t ≫ edgeRestriction C 1) ≫ src C = (t ≫ edgeRestriction C 2) ≫ src C) ∧
    ((t ≫ edgeRestriction C 1) ≫ tgt C = (t ≫ edgeRestriction C 0) ≫ tgt C) ∧
    ((t ≫ edgeRestriction C 2) ≫ tgt C = (t ≫ edgeRestriction C 0) ≫ src C) := by
  have h (i j : Fin 3) (k l : Fin 2)
      (w : (Mapping T C).δ k ((Mapping T C).δ i ((flip T C 2).symm t)) =
        (Mapping T C).δ l ((Mapping T C).δ j ((flip T C 2).symm t))) :
      (t ≫ edgeRestriction C i) ≫ evalAt C 1 k.rev = (t ≫ edgeRestriction C j) ≫ evalAt C 1 l.rev := by
    rw [face_flip,face_flip] at w
    exact (endpoint_iff _ _ _ _).mp w
  exact ⟨h 1 2 1 1 (δ_comp_δ_apply (i := 1) (j := 1) (by decide) _).symm,
    h 1 0 0 0 (δ_comp_δ_apply (i := 0) (j := 0) (by decide) _),
    h 2 0 0 1 (δ_comp_δ_apply (i := 0) (j := 1) (by decide) _)⟩

lemma compose [C.Quasicategory] (e g : T ⟶ Arr C) (h : e ≫ tgt C = g ≫ src C) :
    ∃ t : T ⟶ Tri C, t ≫ edgeRestriction C 2 = e ∧ t ≫ edgeRestriction C 0 = g := by
  obtain ⟨t,w,k⟩ := composite ((endpoint_iff e g 0 1).mpr h)
  refine ⟨flip T C 2 t,?_,?_⟩
  · apply (flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,w]
  · apply (flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,k]

lemma liftSpine [C.Quasicategory] (i : U ⟶ T) [Mono i] (a b : T ⟶ Arr C)
    (t : U ⟶ Tri C) (h : a ≫ tgt C = b ≫ src C)
    (w : t ≫ edgeRestriction C 2 = i ≫ a) (k : t ≫ edgeRestriction C 0 = i ≫ b) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C 2 = a ∧ z ≫ edgeRestriction C 0 = b ∧ i ≫ z = t := by
  obtain ⟨z,l,r,s⟩ := lift21 ((pre i).app C) ((flip U C 2).symm t)
    ((flip T C 1).symm b) ((flip T C 1).symm a) ((endpoint_iff a b 0 1).mpr h).symm
    (by rw [pre_flip,face_flip,k]) (by rw [pre_flip,face_flip,w])
  refine ⟨flip T C 2 z,?_,?_,?_⟩
  · apply (flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,r]
  · apply (flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,l]
  · rw [← flip_pre,s,Equiv.apply_symm_apply]

lemma liftLeft [C.Quasicategory] (i : U ⟶ T) [Mono i] (a b : T ⟶ Arr C)
    (t : U ⟶ Tri C) (h : a ≫ src C = b ≫ src C) (ha : Good ((flip T C 1).symm a))
    (w : t ≫ edgeRestriction C 2 = i ≫ a) (k : t ≫ edgeRestriction C 1 = i ≫ b) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C 2 = a ∧ z ≫ edgeRestriction C 1 = b ∧ i ≫ z = t := by
  obtain ⟨z,l,r,s⟩ := relativeTwo ((pre i).app C) _ ((flip T C 1).symm b)
    ha ((endpoint_iff b a 1 1).mpr h.symm) ((flip U C 2).symm t)
    (by rw [pre_flip,face_flip,w]) (by rw [pre_flip,face_flip,k])
  refine ⟨flip T C 2 z,?_,?_,?_⟩
  · apply (flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,l]
  · apply (flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,r]
  · rw [← flip_pre,s,Equiv.apply_symm_apply]

lemma liftRight [C.Quasicategory] (i : U ⟶ T) [Mono i] (a b : T ⟶ Arr C)
    (t : U ⟶ Tri C) (h : a ≫ tgt C = b ≫ tgt C) (ha : Good ((flip T C 1).symm a))
    (w : t ≫ edgeRestriction C 0 = i ≫ a) (k : t ≫ edgeRestriction C 1 = i ≫ b) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C 0 = a ∧ z ≫ edgeRestriction C 1 = b ∧ i ≫ z = t := by
  obtain ⟨z,l,r,s⟩ := relativeRight ((pre i).app C) _ ((flip T C 1).symm b)
    ha ((endpoint_iff b a 0 0).mpr h.symm) ((flip U C 2).symm t)
    (by rw [pre_flip,face_flip,w]) (by rw [pre_flip,face_flip,k])
  refine ⟨flip T C 2 z,?_,?_,?_⟩
  · apply (flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,l]
  · apply (flip _ _ 1).symm.injective; rw [← face_flip,Equiv.symm_apply_apply,r]
  · rw [← flip_pre,s,Equiv.apply_symm_apply]

end Comparison
end Pointwise
end GeoVolumeTwo.MotMappingCore
