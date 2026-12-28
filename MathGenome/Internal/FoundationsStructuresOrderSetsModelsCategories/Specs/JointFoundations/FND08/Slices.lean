import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Simplicial

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08
universe u
open SSet

namespace Blocks
variable {p q r s t v : SimplexCategory}

abbrev cat (p q : SimplexCategory) := ⦋p.len + 1 + q.len⦌

def left (p q : SimplexCategory) : p ⟶ cat p q :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i.val, by dsimp [cat]; omega⟩, fun _ _ h => h⟩

def right (p q : SimplexCategory) : q ⟶ cat p q :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨p.len + 1 + i.val, by dsimp [cat]; omega⟩,
    fun _ _ h => Nat.add_le_add_left h _⟩

def block (f : p ⟶ r) (g : q ⟶ s) : cat p q ⟶ cat r s :=
  SimplexCategory.Hom.mk
    ⟨fun i => if h : i.val < p.len + 1 then
      (left r s).toOrderHom (f.toOrderHom ⟨i.val, h⟩)
    else (right r s).toOrderHom (g.toOrderHom ⟨i.val - (p.len+1), by have hi : i.val < p.len+1+q.len+1 := i.isLt; omega⟩),
    by
      intro i j hij
      change i.val ≤ j.val at hij
      dsimp only
      split <;> split
      · exact (left r s).toOrderHom.monotone (f.toOrderHom.monotone hij)
      · change (f.toOrderHom _).val ≤ r.len + 1 + (g.toOrderHom _).val
        omega
      · omega
      · exact (right r s).toOrderHom.monotone (g.toOrderHom.monotone (Nat.sub_le_sub_right hij _))⟩

@[simp, reassoc] lemma left_block (f : p ⟶ r) (g : q ⟶ s) :
    left p q ≫ block f g = f ≫ left r s := by
  ext i : 3
  change (if h : i.val < p.len + 1 then _ else _) = _
  rw [dite_eq_left i.isLt]
  rfl

@[simp, reassoc] lemma right_block (f : p ⟶ r) (g : q ⟶ s) :
    right p q ≫ block f g = g ≫ right r s := by
  ext i : 3
  change (if h : p.len + 1 + i.val < p.len + 1 then _ else _) = _
  rw [dite_eq_right (by omega)]
  change (right r s).toOrderHom (g.toOrderHom _) = (right r s).toOrderHom (g.toOrderHom i)
  exact congrArg _ (congrArg g.toOrderHom (Fin.ext (Nat.add_sub_cancel_left _ _)))

lemma both {a b : cat p q ⟶ t} (l : left p q ≫ a = left p q ≫ b)
    (h : right p q ≫ a = right p q ≫ b) : a = b := by
  ext i : 3
  by_cases e : i.val < p.len + 1
  · exact congrArg (fun f => SimplexCategory.Hom.toOrderHom f ⟨i.val,e⟩) l
  · let j : Fin (q.len+1) := ⟨i.val - (p.len+1), by have hi : i.val < p.len+1+q.len+1 := i.isLt; omega⟩
    have E : i = (right p q).toOrderHom j := Fin.ext (by change i.val = p.len+1+(i.val-(p.len+1)); omega)
    rw [E]
    exact congrArg (fun f => SimplexCategory.Hom.toOrderHom f j) h

@[simp] lemma block_id (p q : SimplexCategory) :
    block (𝟙 p) (𝟙 q) = 𝟙 _ := by apply both <;> simp

@[simp] lemma block_comp (f : p ⟶ r) (g : q ⟶ s) (a : r ⟶ t) (b : s ⟶ v) :
    block f g ≫ block a b = block (f ≫ a) (g ≫ b) := by
  apply both <;> rw [← Category.assoc] <;> simp only [left_block, right_block] <;> simp
end Blocks

open Blocks
namespace Gluing
variable {A B C D E F : SSet.{u}} {i j k : SimplexCategoryᵒᵖ}

/-- Each pair of simplices contributes the representable on the ordinal sum.
The pure summands also occur independently of any pair. -/
inductive Piece (A B : SSet.{u}) (i : SimplexCategoryᵒᵖ) : Type u
| front (x : A.obj i)
| back (y : B.obj i)
| pair {p q : SimplexCategory} (x : A.obj (op p)) (y : B.obj (op q))
    (a : i.unop ⟶ cat p q)

open Piece
inductive Glue (A B : SSet.{u}) (i : SimplexCategoryᵒᵖ) : Piece A B i → Piece A B i → Prop
| frontFace {p q} (x : A.obj (op p)) (y : B.obj (op q)) (a : i.unop ⟶ p) :
    Glue A B i (pair x y (a ≫ left p q)) (front (A.map a.op x))
| backFace {p q} (x : A.obj (op p)) (y : B.obj (op q)) (a : i.unop ⟶ q) :
    Glue A B i (pair x y (a ≫ right p q)) (back (B.map a.op y))
| reindex {p q r s} (x : A.obj (op r)) (y : B.obj (op s))
    (f : p ⟶ r) (g : q ⟶ s) (a : i.unop ⟶ cat p q) :
    Glue A B i (pair x y (a ≫ block f g)) (pair (A.map f.op x) (B.map g.op y) a)

abbrev Cell (A B : SSet.{u}) (i : SimplexCategoryᵒᵖ) := Quot (Glue A B i)

def pull (h : i ⟶ j) : Cell A B i → Cell A B j :=
  Quot.lift (fun z => Quot.mk _ (match z with
    | front x => front (A.map h x)
    | back y => back (B.map h y)
    | pair x y a => pair x y (h.unop ≫ a))) (by
      intro a b e
      cases e with
      | frontFace x y a =>
        simpa [← Category.assoc] using
          (Quot.sound (Glue.frontFace (i := j) x y (h.unop ≫ a)))
      | backFace x y a =>
        simpa [← Category.assoc] using
          (Quot.sound (Glue.backFace (i := j) x y (h.unop ≫ a)))
      | reindex x y f g a =>
        simpa [← Category.assoc] using
          (Quot.sound (Glue.reindex (i := j) x y f g (h.unop ≫ a))))

def push (f : A ⟶ C) (g : B ⟶ D) : Cell A B i → Cell C D i :=
  Quot.lift (fun z => Quot.mk _ (match z with
    | front x => front (f.app _ x)
    | back y => back (g.app _ y)
    | pair x y a => pair (f.app _ x) (g.app _ y) a)) (by
      intro a b e
      cases e with
      | frontFace x y a =>
        simpa [NatTrans.naturality_apply] using
          (Quot.sound (Glue.frontFace (i := i) (f.app _ x) (g.app _ y) a))
      | backFace x y a =>
        simpa [NatTrans.naturality_apply] using
          (Quot.sound (Glue.backFace (i := i) (f.app _ x) (g.app _ y) a))
      | reindex x y l r a =>
        simpa [NatTrans.naturality_apply] using
          (Quot.sound (Glue.reindex (i := i) (f.app _ x) (g.app _ y) l r a)))
end Gluing
open Gluing Gluing.Piece

variable {A B C D E F X Y : SSet.{u}}

def Join (A B : SSet.{u}) : SSet.{u} where
  obj := Cell A B
  map h := TypeCat.ofHom (pull h)
  map_id i := by
    apply ConcreteCategory.hom_ext; intro z
    refine Quot.inductionOn z ?_
    intro w; cases w <;> simp [pull]
  map_comp h l := by
    apply ConcreteCategory.hom_ext; intro z
    refine Quot.inductionOn z ?_
    intro w; cases w <;> simp [pull]

def JoinMap (f : A ⟶ C) (g : B ⟶ D) : Join A B ⟶ Join C D where
  app _ := TypeCat.ofHom (push f g)
  naturality i j h := by
    apply ConcreteCategory.hom_ext; intro z
    change push f g (pull h z) = pull h (push f g z)
    refine Quot.inductionOn z ?_
    intro w; cases w <;> simp [push, pull, NatTrans.naturality_apply]

@[simp] lemma join_id : JoinMap (𝟙 A) (𝟙 B) = 𝟙 _ := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  refine Quot.inductionOn z ?_
  intro w; cases w <;> rfl

@[simp] lemma join_comp (f : A ⟶ C) (g : B ⟶ D) (h : C ⟶ E) (l : D ⟶ F) :
    JoinMap f g ≫ JoinMap h l = JoinMap (f ≫ h) (g ≫ l) := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  refine Quot.inductionOn z ?_
  intro w; cases w <;> rfl

def JoinLeft (A B : SSet.{u}) : A ⟶ Join A B where
  app _ := TypeCat.ofHom fun x => Quot.mk _ (front x)
  naturality _ _ _ := rfl

def JoinRight (A B : SSet.{u}) : B ⟶ Join A B where
  app _ := TypeCat.ofHom fun x => Quot.mk _ (back x)
  naturality _ _ _ := rfl

@[reassoc (attr := simp),simp] lemma left_map (f : A ⟶ C) (g : B ⟶ D) :
    JoinLeft A B ≫ JoinMap f g = f ≫ JoinLeft C D := rfl

@[reassoc (attr := simp),simp] lemma right_map (f : A ⟶ C) (g : B ⟶ D) :
    JoinRight A B ≫ JoinMap f g = g ≫ JoinRight C D := rfl

abbrev Std := stdSimplex.{u}.obj
open stdSimplex (objEquiv)

def flatten (p q : SimplexCategory) (i : SimplexCategoryᵒᵖ) :
    Cell (Std p) (Std q) i → (i.unop ⟶ cat p q) :=
  Quot.lift (fun z => match z with
    | front x => objEquiv x ≫ left p q
    | back y => objEquiv y ≫ right p q
    | pair x y a => a ≫ block (objEquiv x) (objEquiv y)) (by
      intro a b e
      cases e with
      | frontFace x y a =>
        change (a ≫ _) ≫ _ = (a ≫ objEquiv x) ≫ _
        simp
      | backFace x y a =>
        change (a ≫ _) ≫ _ = (a ≫ objEquiv y) ≫ _
        simp
      | reindex x y f g a =>
        change (a ≫ _) ≫ _ = a ≫ block (f ≫ objEquiv x) (g ≫ objEquiv y)
        simp)

def unitCell (p : SimplexCategory) : (Std p).obj (op p) := objEquiv.symm (𝟙 p)

@[simp] lemma unit_pull {p : SimplexCategory} {i : SimplexCategoryᵒᵖ} (x : (Std p).obj i) :
    (Std p).map (objEquiv x).op (unitCell p) = x := by
  change objEquiv.symm (objEquiv x ≫ 𝟙 p) = x
  simp

def JoinSimplexIso (p q : SimplexCategory) :
    Join (Std p) (Std q) ≅ Std (cat p q) where
  hom := {
    app i := TypeCat.ofHom fun z => objEquiv.symm (flatten p q i z)
    naturality i j h := by
      apply ConcreteCategory.hom_ext; intro z
      change objEquiv.symm (flatten p q j (pull h z)) =
        objEquiv.symm (h.unop ≫ flatten p q i z)
      refine Quot.inductionOn z ?_
      intro w; cases w <;> rfl }
  inv := {
    app i := TypeCat.ofHom fun a => Quot.mk _ (pair (unitCell p) (unitCell q) (objEquiv a))
    naturality _ _ _ := rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
    change Quot.mk _ (pair (unitCell p) (unitCell q) (flatten p q i z)) = z
    refine Quot.inductionOn z ?_
    intro w
    cases w with
    | front x => have e := Quot.sound (Glue.frontFace (i := i) (unitCell p) (unitCell q) (objEquiv x))
                 rw [unit_pull x] at e; exact e
    | back y => have e := Quot.sound (Glue.backFace (i := i) (unitCell p) (unitCell q) (objEquiv y))
                rw [unit_pull y] at e; exact e
    | pair x y a => have e := Quot.sound (Glue.reindex (i := i) (unitCell p) (unitCell q)
        (objEquiv x) (objEquiv y) a)
                    rw [unit_pull x, unit_pull y] at e; exact e
  inv_hom_id := by
    apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
    change objEquiv.symm (objEquiv z ≫ block (𝟙 p) (𝟙 q)) = z
    simp

/-- A subpresheaf of maps out of a cosimplicial test object. -/
structure Tests (X : SSet.{u}) where
  shape : SimplexCategory ⥤ SSet.{u}
  holds : ∀ i, (shape.obj i ⟶ X) → Prop
  stable : ∀ {i j} (h : i ⟶ j) (a : shape.obj j ⟶ X),
    holds j a → holds i (shape.map h ≫ a)

def Tests.space (T : Tests X) : SSet.{u} where
  obj i := {a : T.shape.obj i.unop ⟶ X // T.holds _ a}
  map h := TypeCat.ofHom fun a => ⟨_, T.stable h.unop a.val a.property⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro a; apply Subtype.ext
    change T.shape.map (𝟙 _) ≫ a.val = a.val
    simp
  map_comp h l := by
    apply ConcreteCategory.hom_ext; intro a; apply Subtype.ext
    change T.shape.map (l.unop ≫ h.unop) ≫ a.val = _ ≫ _ ≫ a.val
    simp

def Tests.change (T : Tests X) (U : Tests Y) (d : U.shape ⟶ T.shape) (p : X ⟶ Y)
    (ok : ∀ i a, T.holds i a → U.holds i (d.app i ≫ a ≫ p)) :
    T.space ⟶ U.space where
  app i := TypeCat.ofHom fun z => ⟨_, ok _ z.val z.property⟩
  naturality i j h := by
    apply ConcreteCategory.hom_ext; intro z; apply Subtype.ext
    change d.app _ ≫ (T.shape.map h.unop ≫ z.val) ≫ p =
      U.shape.map h.unop ≫ d.app _ ≫ z.val ≫ p
    rw [Category.assoc, d.naturality_assoc]

def Tests.post (T : Tests X) (U : Tests Y) (p : X ⟶ Y)
    (eq : U.shape = T.shape) (ok : ∀ i a, T.holds i a →
      U.holds i ((eqToHom eq).app i ≫ a ≫ p)) : T.space ⟶ U.space :=
  T.change U (eqToHom eq) p ok


def sliceTests (f : A ⟶ X) : Tests X where
  shape := {
    obj i := Join (Std i) A
    map h := JoinMap (stdSimplex.map h) (𝟙 A)
    map_id _ := by simp
    map_comp _ _ := by simp }
  holds i a := JoinRight (Std i) A ≫ a = f
  stable h a e := by
    change JoinRight _ A ≫ JoinMap (stdSimplex.map h) (𝟙 A) ≫ a = f
    simpa using (show JoinRight _ A ≫ a = f from e)

def Slice (f : A ⟶ X) : SSet.{u} := (sliceTests f).space

def SliceProjection (f : A ⟶ X) : Slice f ⟶ X where
  app i := TypeCat.ofHom fun z => SSet.yonedaEquiv (JoinLeft (Std i.unop) A ≫ z.val)
  naturality i j h := by
    apply ConcreteCategory.hom_ext; intro z
    change SSet.yonedaEquiv (JoinLeft _ A ≫ JoinMap (stdSimplex.map h.unop) (𝟙 A) ≫ z.val) =
      X.map h.unop.op (SSet.yonedaEquiv (JoinLeft _ A ≫ z.val))
    erw [SSet.yonedaEquiv_naturality, left_map_assoc]

def SliceRestrict (f : A ⟶ X) (g : B ⟶ A) : Slice f ⟶ Slice (g ≫ f) :=
  Tests.change (sliceTests f) (sliceTests (g ≫ f))
    { app i := JoinMap (𝟙 (Std i)) g
      naturality i j h := by
        change JoinMap (stdSimplex.map h) (𝟙 B) ≫ JoinMap (𝟙 (Std j)) g =
          JoinMap (𝟙 (Std i)) g ≫ JoinMap (stdSimplex.map h) (𝟙 A)
        simp } (𝟙 X) (by
          intro i a e
          change JoinRight _ A ≫ a = f at e
          change JoinRight _ B ≫ JoinMap (𝟙 (Std i)) g ≫ a ≫ 𝟙 X = g ≫ f
          erw [Category.comp_id, right_map_assoc, e])

def SlicePost (f : A ⟶ X) (p : X ⟶ Y) : Slice f ⟶ Slice (f ≫ p) :=
  Tests.post (sliceTests f) (sliceTests (f ≫ p)) p rfl (by
    intro i a e
    change JoinRight _ A ≫ a = f at e
    change JoinRight _ A ≫ 𝟙 _ ≫ a ≫ p = f ≫ p
    erw [Category.id_comp, ← Category.assoc, e])

def dualSliceTests (f : A ⟶ X) : Tests X where
  shape := {
    obj i := Join A (Std i)
    map h := JoinMap (𝟙 A) (stdSimplex.map h)
    map_id _ := by simp
    map_comp _ _ := by simp }
  holds i a := JoinLeft A (Std i) ≫ a = f
  stable h a e := by
    change JoinLeft A _ ≫ JoinMap (𝟙 A) (stdSimplex.map h) ≫ a = f
    simpa using (show JoinLeft A _ ≫ a = f from e)

def DualSlice (f : A ⟶ X) : SSet.{u} := (dualSliceTests f).space

def DualSliceProjection (f : A ⟶ X) : DualSlice f ⟶ X where
  app i := TypeCat.ofHom fun z => SSet.yonedaEquiv (JoinRight A (Std i.unop) ≫ z.val)
  naturality i j h := by
    apply ConcreteCategory.hom_ext; intro z
    change SSet.yonedaEquiv (JoinRight A _ ≫ JoinMap (𝟙 A) (stdSimplex.map h.unop) ≫ z.val) =
      X.map h.unop.op (SSet.yonedaEquiv (JoinRight A _ ≫ z.val))
    erw [SSet.yonedaEquiv_naturality, right_map_assoc]

def DualSliceRestrict (f : A ⟶ X) (g : B ⟶ A) : DualSlice f ⟶ DualSlice (g ≫ f) :=
  Tests.change (dualSliceTests f) (dualSliceTests (g ≫ f))
    { app i := JoinMap g (𝟙 (Std i))
      naturality i j h := by
        change JoinMap (𝟙 B) (stdSimplex.map h) ≫ JoinMap g (𝟙 (Std j)) =
          JoinMap g (𝟙 (Std i)) ≫ JoinMap (𝟙 A) (stdSimplex.map h)
        simp } (𝟙 X) (by
          intro i a e
          change JoinLeft A _ ≫ a = f at e
          change JoinLeft B _ ≫ JoinMap g (𝟙 (Std i)) ≫ a ≫ 𝟙 X = g ≫ f
          erw [Category.comp_id, left_map_assoc, e])

def DualSlicePost (f : A ⟶ X) (p : X ⟶ Y) : DualSlice f ⟶ DualSlice (f ≫ p) :=
  Tests.post (dualSliceTests f) (dualSliceTests (f ≫ p)) p rfl (by
    intro i a e
    change JoinLeft A _ ≫ a = f at e
    change JoinLeft A _ ≫ 𝟙 _ ≫ a ≫ p = f ≫ p
    erw [Category.id_comp, ← Category.assoc, e])

def rightTests (x y : X _⦋0⦌) : Tests X where
  shape := {
    obj i := Std (cat i ⦋0⦌)
    map h := stdSimplex.map (block h (𝟙 ⦋0⦌))
    map_id _ := by simp
    map_comp _ _ := by simp [← Functor.map_comp] }
  holds i a := stdSimplex.map (left i ⦋0⦌) ≫ a = SSet.const x ∧
    stdSimplex.map (right i ⦋0⦌) ≫ a = SSet.const y
  stable := by
    intro i j h a e
    obtain ⟨l,r⟩ := e
    constructor
    · rw [← Category.assoc, ← Functor.map_comp, left_block, Functor.map_comp,
        Category.assoc, l, comp_const]
    · rw [← Category.assoc, ← Functor.map_comp, right_block]
      exact r

def MapR (x y : X _⦋0⦌) : SSet.{u} := (rightTests x y).space

def wideTests (x y : X _⦋0⦌) : Tests X where
  shape := {
    obj i := Std i ⊗ Δ[1]
    map h := stdSimplex.map h ▷ Δ[1]
    map_id _ := by simp
    map_comp _ _ := by simp }
  holds _ a := SSet.ι₀ ≫ a = SSet.const x ∧ SSet.ι₁ ≫ a = SSet.const y
  stable := by
    intro i j h a e
    obtain ⟨l,r⟩ := e
    constructor
    · rw [← Category.assoc, ι₀_comp, Category.assoc, l, comp_const]
    · rw [← Category.assoc, ι₁_comp, Category.assoc, r, comp_const]

def WideMap (x y : X _⦋0⦌) : SSet.{u} := (wideTests x y).space

def MapRPost (x y : X _⦋0⦌) (p : X ⟶ Y) :
    MapR x y ⟶ MapR (p.app _ x) (p.app _ y) :=
  Tests.post (rightTests x y) (rightTests (p.app _ x) (p.app _ y)) p rfl (by
    intro i a e
    obtain ⟨l,r⟩ := e
    constructor
    · erw [eqToHom_refl, NatTrans.id_app, Category.id_comp, ← Category.assoc, l, const_comp]
    · erw [eqToHom_refl, NatTrans.id_app, Category.id_comp, ← Category.assoc, r, const_comp])

def WideMapPost (x y : X _⦋0⦌) (p : X ⟶ Y) :
    WideMap x y ⟶ WideMap (p.app _ x) (p.app _ y) :=
  Tests.post (wideTests x y) (wideTests (p.app _ x) (p.app _ y)) p rfl (by
    intro i a e
    obtain ⟨l,r⟩ := e
    constructor
    · erw [eqToHom_refl, NatTrans.id_app, Category.id_comp, ← Category.assoc, l, const_comp]
    · erw [eqToHom_refl, NatTrans.id_app, Category.id_comp, ← Category.assoc, r, const_comp])

def pinchOrder (i : SimplexCategory) (a : Fin (i.len+1)) (b : Fin 2) :
    Fin ((cat i ⦋0⦌).len+1) :=
  if b = 0 then (left i ⦋0⦌).toOrderHom a else (right i ⦋0⦌).toOrderHom 0

lemma pinch_mono {i : SimplexCategory} {a a' : Fin (i.len+1)} {b b' : Fin 2}
    (ha : a ≤ a') (hb : b ≤ b') : pinchOrder i a b ≤ pinchOrder i a' b' := by
  unfold pinchOrder
  split <;> split
  · exact ha
  · change a.val ≤ i.len + 1 + 0; omega
  · omega
  · exact le_rfl

def Pinch (i : SimplexCategory) : Std.{u} i ⊗ Δ[1] ⟶ Std (cat i ⦋0⦌) where
  app _ := TypeCat.ofHom fun z => stdSimplex.objMk
    ⟨fun k => pinchOrder i ((objEquiv z.1).toOrderHom k) ((objEquiv z.2).toOrderHom k),
      fun _ _ h => pinch_mono ((objEquiv z.1).toOrderHom.monotone h)
        ((objEquiv z.2).toOrderHom.monotone h)⟩
  naturality _ _ _ := rfl

lemma pinch_block {i j : SimplexCategory} (f : i ⟶ j) (a : Fin (i.len+1)) (b : Fin 2) :
    pinchOrder j (f.toOrderHom a) b =
      (block f (𝟙 ⦋0⦌)).toOrderHom (pinchOrder i a b) := by
  unfold pinchOrder
  split
  · exact congrArg (fun h => SimplexCategory.Hom.toOrderHom h a)
      (left_block f (𝟙 ⦋0⦌)).symm
  · exact congrArg (fun h => SimplexCategory.Hom.toOrderHom h 0)
      (right_block f (𝟙 ⦋0⦌)).symm

lemma pinch_natural {i j : SimplexCategory} (f : i ⟶ j) :
    (stdSimplex.map f ▷ Δ[1]) ≫ Pinch.{u} j =
      Pinch i ≫ stdSimplex.map (block f (𝟙 ⦋0⦌)) := by
  apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro z
  apply objEquiv.injective
  ext t : 3
  exact pinch_block f ((objEquiv z.1).toOrderHom t) ((objEquiv z.2).toOrderHom t)

lemma pinch_bottom (i : SimplexCategory) :
    SSet.ι₀ ≫ Pinch.{u} i = stdSimplex.map (left i ⦋0⦌) := rfl

def toPoint (i : SimplexCategory) : i ⟶ ⦋0⦌ :=
  SimplexCategory.Hom.mk (OrderHom.const _ 0)

lemma pinch_top (i : SimplexCategory) :
    SSet.ι₁ ≫ Pinch.{u} i = stdSimplex.map (toPoint i) ≫ stdSimplex.map (right i ⦋0⦌) := rfl

def RightPinch (x y : X _⦋0⦌) : MapR x y ⟶ WideMap x y :=
  Tests.change (rightTests x y) (wideTests x y)
    { app := Pinch
      naturality _ _ f := pinch_natural f } (𝟙 X) (by
        intro i a e
        obtain ⟨l,r⟩ := e
        constructor
        · change SSet.ι₀ ≫ Pinch i ≫ a ≫ 𝟙 X = SSet.const x
          erw [Category.comp_id, ← Category.assoc, pinch_bottom, l]
        · change SSet.ι₁ ≫ Pinch i ≫ a ≫ 𝟙 X = SSet.const y
          erw [Category.comp_id, ← Category.assoc, pinch_top, Category.assoc, r, comp_const])
-- Public types
def JoinType := SSet.{u} → SSet.{u} → SSet.{u}

def JoinMapType := ∀ {A B C D : SSet.{u}}, (A ⟶ C) → (B ⟶ D) → (Join A B ⟶ Join C D)

def JoinLeftType := ∀ A B : SSet.{u}, A ⟶ Join A B

def JoinRightType := ∀ A B : SSet.{u}, B ⟶ Join A B

def JoinSimplexIsoType := ∀ p q : SimplexCategory, Join (Std.{u} p) (Std q) ≅ Std (cat p q)

def SliceType := ∀ {A X : SSet.{u}}, (A ⟶ X) → SSet.{u}

def SliceProjectionType := ∀ {A X : SSet.{u}} (f : A ⟶ X), Slice f ⟶ X

def SliceRestrictType := ∀ {A B X : SSet.{u}} (f : A ⟶ X) (g : B ⟶ A), Slice f ⟶ Slice (g ≫ f)

def SlicePostType := ∀ {A X Y : SSet.{u}} (f : A ⟶ X) (p : X ⟶ Y), Slice f ⟶ Slice (f ≫ p)

def DualSliceType := ∀ {A X : SSet.{u}}, (A ⟶ X) → SSet.{u}

def DualSliceProjectionType := ∀ {A X : SSet.{u}} (f : A ⟶ X), DualSlice f ⟶ X

def DualSliceRestrictType := ∀ {A B X : SSet.{u}} (f : A ⟶ X) (g : B ⟶ A), DualSlice f ⟶ DualSlice (g ≫ f)

def DualSlicePostType := ∀ {A X Y : SSet.{u}} (f : A ⟶ X) (p : X ⟶ Y), DualSlice f ⟶ DualSlice (f ≫ p)

def MapRType := ∀ {X : SSet.{u}}, X _⦋0⦌ → X _⦋0⦌ → SSet.{u}

def MapRPostType := ∀ {X Y : SSet.{u}} (x y : X _⦋0⦌) (p : X ⟶ Y), MapR x y ⟶ MapR (p.app _ x) (p.app _ y)

def WideMapType := ∀ {X : SSet.{u}}, X _⦋0⦌ → X _⦋0⦌ → SSet.{u}

def WideMapPostType := ∀ {X Y : SSet.{u}} (x y : X _⦋0⦌) (p : X ⟶ Y), WideMap x y ⟶ WideMap (p.app _ x) (p.app _ y)

def PinchType := ∀ i : SimplexCategory, Std.{u} i ⊗ Δ[1] ⟶ Std (cat i ⦋0⦌)

def RightPinchType := ∀ {X : SSet.{u}} (x y : X _⦋0⦌), MapR x y ⟶ WideMap x y

end Specs.JointFoundations.FND08
