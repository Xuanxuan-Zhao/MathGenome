import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Types.Basic

/-! The Set-valued presheaf monad of an ordinary functor. -/

open CategoryTheory CategoryTheory.Limits Opposite

namespace TopicsUA.OrdinaryPresheaf

universe u a b c v w i k

variable {A : Type u} [Category.{a} A]
variable {B : Type b} [Category.{v} B]
variable {C : Type c} [Category.{v} C]

-- The value universe contains the indexing objects of A and the homs of B.
/-- Restriction of presheaves along the opposite of the given functor. -/
abbrev restriction (j : A ⥤ B) : (Bᵒᵖ ⥤ Type w) ⥤ (Aᵒᵖ ⥤ Type w) :=
  (Functor.whiskeringLeft _ _ _).obj j.op

/-- A representative of the value of the left extension at `x`. -/
abbrev Representative (j : A ⥤ B) (W : (Aᵒᵖ ⥤ Type w)) (x : B) :=
  Σ t : A, W.obj (op t) × (x ⟶ j.obj t)

/-- The elementary balancing relations. The quotient imposes their equivalence closure. -/
inductive Balance (j : A ⥤ B) (W : (Aᵒᵖ ⥤ Type w)) (x : B) :
    Representative j W x → Representative j W x → Prop
  | arrow {s t : A} (f : s ⟶ t) (z : W.obj (op t)) (h : x ⟶ j.obj s) :
      Balance j W x ⟨s, W.map f.op z, h⟩ ⟨t, z, h ≫ j.map f⟩

/-- The balanced quotient computing the value of the left extension. -/
abbrev Value (j : A ⥤ B) (W : (Aᵒᵖ ⥤ Type w)) (x : B) :=
  Quot (Balance j W x)

/-- The map from one summand to the balanced quotient. -/
def ofPair (j : A ⥤ B) {W : (Aᵒᵖ ⥤ Type w)} {x : B} {t : A}
    (z : W.obj (op t)) (h : x ⟶ j.obj t) : Value j W x :=
  Quot.mk _ ⟨t, z, h⟩

/-- Descend a family of maps on the summands when it respects balancing. -/
def desc (j : A ⥤ B) {W : (Aᵒᵖ ⥤ Type w)} {x : B} {Y : Type i}
    (f : ∀ t : A, W.obj (op t) → (x ⟶ j.obj t) → Y)
    (balance : ∀ {s t : A} (g : s ⟶ t) (z : W.obj (op t)) (h : x ⟶ j.obj s),
      f s (W.map g.op z) h = f t z (h ≫ j.map g)) :
    Value j W x → Y :=
  Quot.lift (fun p => f p.1 p.2.1 p.2.2) (by
    intro p q e
    cases e with
    | arrow g z h => exact balance g z h)

@[simp]
theorem desc_ofPair (j : A ⥤ B) {W : (Aᵒᵖ ⥤ Type w)} {x : B} {Y : Type i}
    (f : ∀ t : A, W.obj (op t) → (x ⟶ j.obj t) → Y) (balance)
    {t : A} (z : W.obj (op t)) (h : x ⟶ j.obj t) :
    desc j f balance (ofPair j z h) = f t z h := rfl

theorem ofPair_balance (j : A ⥤ B) {W : (Aᵒᵖ ⥤ Type w)} {x : B}
    {s t : A} (g : s ⟶ t) (z : W.obj (op t)) (h : x ⟶ j.obj s) :
    ofPair j (W.map g.op z) h = ofPair j z (h ≫ j.map g) :=
  Quot.sound (Balance.arrow g z h)

@[elab_as_elim]
theorem value_induction {j : A ⥤ B} {W : (Aᵒᵖ ⥤ Type w)} {x : B} {p : Value j W x → Prop}
    (h : ∀ (t : A) (z : W.obj (op t)) (f : x ⟶ j.obj t), p (ofPair j z f))
    (q : Value j W x) : p q :=
  Quot.inductionOn q fun ⟨t, z, f⟩ => h t z f

private def precompose (j : A ⥤ B) (W : (Aᵒᵖ ⥤ Type w)) {x y : B} (f : y ⟶ x) :
    Value j W x → Value j W y :=
  desc j (fun _ z h => ofPair j z (f ≫ h)) (by
    intro s t g z h
    rw [ofPair_balance, Category.assoc])

private def mapValue (j : A ⥤ B) {W W' : (Aᵒᵖ ⥤ Type w)} (α : W ⟶ W') (x : B) :
    Value j W x → Value j W' x :=
  desc j (fun t z h => ofPair j (α.app (op t) z) h) (by
    intro s t g z h
    have e : α.app (op s) (W.map g.op z) = W'.map g.op (α.app (op t) z) :=
      ConcreteCategory.congr_hom (α.naturality g.op) z
    rw [e, ofPair_balance])

/-- The extended presheaf, acting on the arrow factor by precomposition. -/
def extendObject (j : A ⥤ B) (W : (Aᵒᵖ ⥤ Type (max u v w))) : (Bᵒᵖ ⥤ Type (max u v w)) where
  obj x := Value j W x.unop
  map f := ↾(precompose j W f.unop)
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h t z f =>
      change ofPair j z (𝟙 x.unop ≫ f) = ofPair j z f
      rw [Category.id_comp]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h t z h =>
      change ofPair j z ((g.unop ≫ f.unop) ≫ h) = ofPair j z (g.unop ≫ f.unop ≫ h)
      rw [Category.assoc]

/-- Left extension of presheaves, acting on transformations in the element factor. -/
def extension (j : A ⥤ B) : (Aᵒᵖ ⥤ Type (max u v w)) ⥤ (Bᵒᵖ ⥤ Type (max u v w)) where
  obj := extendObject j
  map α :=
    { app := fun x => ↾(mapValue j α x.unop)
      naturality := by
        intro x y f
        apply ConcreteCategory.hom_ext
        intro q
        induction q using value_induction with
        | h t z h => rfl }
  map_id W := by
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h t z h => rfl
  map_comp α β := by
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h t z h => rfl

/-- The unit inserts the identity arrow. -/
def unit (j : A ⥤ B) : 𝟭 (Aᵒᵖ ⥤ Type (max u v w)) ⟶ extension j ⋙ restriction j where
  app W :=
    { app := fun s => ↾fun z => ofPair j z (𝟙 (j.obj s.unop))
      naturality := by
        intro s t f
        apply ConcreteCategory.hom_ext
        intro z
        change ofPair j (W.map f z) (𝟙 (j.obj t.unop)) =
          ofPair j z (j.map f.unop ≫ 𝟙 (j.obj s.unop))
        simpa only [Category.id_comp, Category.comp_id, Quiver.Hom.op_unop] using
          (ofPair_balance j (W := W) f.unop z (𝟙 (j.obj t.unop))) }
  naturality := by
    intro W W' α
    ext s z
    rfl

/-- The counit applies the B-presheaf action to each representative. -/
def counit (j : A ⥤ B) : restriction j ⋙ extension j ⟶ 𝟭 (Bᵒᵖ ⥤ Type (max u v w)) where
  app M :=
    { app := fun x => ↾(desc j (W := (restriction j).obj M) (x := x.unop)
        (fun _ z h => M.map h.op z) (by
          intro s t f z h
          exact (ConcreteCategory.congr_hom (M.map_comp (j.map f).op h.op) z).symm))
      naturality := by
        intro x y f
        apply ConcreteCategory.hom_ext
        intro q
        induction q using value_induction with
        | h t z h =>
          change M.map (f.unop ≫ h).op z = M.map f (M.map h.op z)
          exact ConcreteCategory.congr_hom (M.map_comp h.op f) z }
  naturality := by
    intro M M' α
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h t z h => exact (ConcreteCategory.congr_hom (α.naturality h.op) z).symm

/-- Left extension is left adjoint to restriction. -/
def adjunction (j : A ⥤ B) : extension j ⊣ restriction j where
  unit := unit j
  counit := counit j
  left_triangle_components W := by
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h t z h =>
      change ofPair j z (h ≫ 𝟙 (j.obj t)) = ofPair j z h
      rw [Category.comp_id]
  right_triangle_components M := by
    apply NatTrans.ext
    funext s
    apply ConcreteCategory.hom_ext
    intro z
    change M.map (𝟙 (op (j.obj s.unop))) z = z
    rw [M.map_id]
    rfl

/-- The presheaf monad on the domain of the change of index. -/
def presheafMonad (j : A ⥤ B) : Monad (Aᵒᵖ ⥤ Type (max u v w)) :=
  (adjunction j).toMonad

/-- The canonical comparison from B-presheaves to algebras. -/
abbrev comparison (j : A ⥤ B) : (Bᵒᵖ ⥤ Type (max u v w)) ⥤ (presheafMonad j).Algebra :=
  Monad.comparison (adjunction j)

/-- A functor out of B induces a map on the B-arrow factor of each summand. -/
def triangleNatTrans (j : A ⥤ B) (l : B ⥤ C) :
    (presheafMonad j).toFunctor ⟶ (presheafMonad (j ⋙ l)).toFunctor where
  app W :=
    { app := fun s => ↾(desc j (W := W) (x := j.obj s.unop)
        (fun _ z h => ofPair (j ⋙ l) z (l.map h)) (by
          intro t t' f z h
          rw [ofPair_balance, l.map_comp]
          rfl))
      naturality := by
        intro s t f
        apply ConcreteCategory.hom_ext
        intro q
        induction q using value_induction with
        | h t' z h =>
          change ofPair (j ⋙ l) z (l.map (j.map f.unop ≫ h)) =
            ofPair (j ⋙ l) z (l.map (j.map f.unop) ≫ l.map h)
          rw [l.map_comp] }
  naturality := by
    intro W W' α
    apply NatTrans.ext
    funext s
    apply ConcreteCategory.hom_ext
    intro q
    induction q using value_induction with
    | h t z h => rfl

namespace Spec

section

-- These definitions name full types for the value comparisons.
set_option linter.checkUnivs false

/-- The type of presheaf restriction. -/
def RestrictionType :=
  ∀ {A : Type u} [Category.{a} A] {B : Type b} [Category.{v} B],
  (A ⥤ B) → (Bᵒᵖ ⥤ Type w) ⥤ (Aᵒᵖ ⥤ Type w)

/-- The type of left extension by the balanced quotient. -/
def ExtensionType :=
  ∀ {A : Type u} [Category.{a} A] {B : Type b} [Category.{v} B],
  (A ⥤ B) → (Aᵒᵖ ⥤ Type (max u v w)) ⥤ (Bᵒᵖ ⥤ Type (max u v w))

/-- The type of the adjunction for this left extension. -/
def AdjunctionType :=
  ∀ {A : Type u} [Category.{a} A] {B : Type b} [Category.{v} B],
  ∀ j : A ⥤ B, extension.{u, a, b, v, w} j ⊣ restriction j

/-- The type of the induced monad. -/
def MonadType :=
  ∀ {A : Type u} [Category.{a} A] {B : Type b} [Category.{v} B],
  (A ⥤ B) → Monad (Aᵒᵖ ⥤ Type (max u v w))

end

/-- The value maps of left extension have the indicated actions in both variables. -/
def ExtensionFormulas : Prop :=
  ∀ {A : Type u} [Category.{a} A] {B : Type b} [Category.{v} B],
  ∀ (j : A ⥤ B) (W W' : (Aᵒᵖ ⥤ Type (max u v w))) (α : W ⟶ W') (x y : B) (f : y ⟶ x)
    (t : A) (z : W.obj (op t)) (h : x ⟶ j.obj t),
    ((extension j).obj W).map f.op (ofPair j z h) = ofPair j z (f ≫ h) ∧
    ((extension j).map α).app (op x) (ofPair j z h) = ofPair j (α.app (op t) z) h

/-- The adjunction unit and counit have the indicated actions on elements. -/
def AdjunctionFormulas : Prop :=
  ∀ {A : Type u} [Category.{a} A] {B : Type b} [Category.{v} B],
  ∀ (j : A ⥤ B),
    (∀ (W : (Aᵒᵖ ⥤ Type (max u v w))) (s : A) (z : W.obj (op s)),
      ((adjunction j).unit.app W).app (op s) z = ofPair j z (𝟙 (j.obj s))) ∧
    (∀ (M : (Bᵒᵖ ⥤ Type (max u v w))) (x : B) (t : A) (z : M.obj (op (j.obj t))) (h : x ⟶ j.obj t),
      ((adjunction j).counit.app M).app (op x) (ofPair j z h) = M.map h.op z)

/-- The monad unit inserts identities and its multiplication composes arrows. -/
def MonadFormulas : Prop :=
  ∀ {A : Type u} [Category.{a} A] {B : Type b} [Category.{v} B],
  ∀ (j : A ⥤ B),
    (∀ (W : (Aᵒᵖ ⥤ Type (max u v w))) (s : A) (z : W.obj (op s)),
      ((presheafMonad j).η.app W).app (op s) z = ofPair j z (𝟙 (j.obj s))) ∧
    (∀ (W : (Aᵒᵖ ⥤ Type (max u v w))) (s t r : A) (z : W.obj (op r))
      (h : j.obj s ⟶ j.obj t) (g : j.obj t ⟶ j.obj r),
      ((presheafMonad j).μ.app W).app (op s) (ofPair j (ofPair j z g) h) =
        ofPair j z (h ≫ g))

/-- Pointwise restriction preserves colimits. -/
def RestrictionPreservesColimits : Prop :=
  ∀ {A : Type u} [Category.{a} A] {B : Type b} [Category.{v} B],
  ∀ (j : A ⥤ B), PreservesColimitsOfSize.{k, i} (restriction.{u, a, b, v, max u v w} j)

/-- The canonical comparison (whose forgetful composite is restriction) is an equivalence. -/
def ComparisonIsEquivalence : Prop :=
  ∀ {A : Type u} [Category.{a} A] {B : Type b} [Category.{v} B],
  ∀ (j : A ⥤ B), Function.Bijective j.obj → (comparison.{u, a, b, v, w} j).IsEquivalence

/-- The comparison is over the original presheaf restriction. -/
def ComparisonOverRestriction : Prop :=
  ∀ {A : Type u} [Category.{a} A] {B : Type b} [Category.{v} B],
  ∀ (j : A ⥤ B), comparison.{u, a, b, v, w} j ⋙ (presheafMonad j).forget = restriction j

/-- A triangle gives a monad morphism with the prescribed map on representatives. -/
def TriangleMonadMorphism : Prop :=
  ∀ {A : Type u} [Category.{a} A] {B : Type b} [Category.{v} B] {C : Type c} [Category.{v} C],
  ∀ (j : A ⥤ B) (l : B ⥤ C),
    ∃ m : presheafMonad j ⟶ presheafMonad (j ⋙ l),
      m.toNatTrans = triangleNatTrans j l ∧
      (∀ (W : Aᵒᵖ ⥤ Type (max u v w)) (s t : A) (z : W.obj (op t)) (h : j.obj s ⟶ j.obj t),
        (m.app W).app (op s) (ofPair j z h) = ofPair (j ⋙ l) z (l.map h)) ∧
      Nonempty (comparison (j ⋙ l) ⋙ Monad.algebraFunctorOfMonadHom m ≅
        restriction l ⋙ comparison j)

/-- The map on representatives is induced by transposing the unit for the composite. -/
def TriangleIsMate : Prop :=
  ∀ {A : Type u} [Category.{a} A] {B : Type b} [Category.{v} B] {C : Type c} [Category.{v} C],
  ∀ (j : A ⥤ B) (l : B ⥤ C) (W : Aᵒᵖ ⥤ Type (max u v w)),
    (triangleNatTrans j l).app W =
      (restriction j).map (((adjunction j).homEquiv W
        ((restriction l).obj ((extension (j ⋙ l)).obj W))).symm
          ((adjunction (j ⋙ l)).unit.app W))

end Spec

end TopicsUA.OrdinaryPresheaf
