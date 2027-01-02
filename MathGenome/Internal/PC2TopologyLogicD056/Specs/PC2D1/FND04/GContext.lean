import Mathlib.CategoryTheory.Grothendieck
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.CategoryTheory.Groupoid.Discrete

open CategoryTheory
universe u
namespace PC2D1.FND04.GContext
noncomputable section

abbrev Context := Grpd.{u,u}
abbrev Family (G : Context.{u}) := G ⥤ Grpd.{u,u}
variable {G H K : Context.{u}}
abbrev cats (A : Family G) := A ⋙ Grpd.forgetToCat
abbrev Ext (A : Family G) := Grothendieck (cats A)
abbrev proj (A : Family G) := Grothendieck.forget (cats A)
abbrev reindex (A : Family G) (r : H ⥤ G) : Family H := r ⋙ A
abbrev lift (A : Family G) (r : H ⥤ G) : Ext (reindex A r) ⥤ Ext A :=
  Grothendieck.pre (cats A) r

def empty : Context.{u} := Grpd.of (Discrete PUnit.{u+1})

set_option backward.isDefEq.respectTransparency.types false
def arrowIso (A : Family G) {X Y : Ext A} (f : X ⟶ Y) : X ≅ Y :=
  Grothendieck.isoMk (asIso f.base) (asIso (C := (A.obj Y.base : Type u)) f.fiber)

abbrev extensionGroupoid (A : Family G) : Groupoid.{u} (Ext A) where
  inv f := (arrowIso A f).inv
  inv_comp f := (arrowIso A f).inv_hom_id
  comp_inv f := (arrowIso A f).hom_inv_id

def extend (A : Family G) : Context.{u} := ⟨Ext A, extensionGroupoid A⟩

/-- The equality transports account for strict functor laws on objects. -/
structure Section (A : Family G) where
  obj : ∀ x : G, (cats A).obj x
  map : ∀ {x y : G} (f : x ⟶ y), ((cats A).map f).toFunctor.obj (obj x) ⟶ obj y
  map_id : ∀ x, map (𝟙 x) = eqToHom (by simp)
  map_comp : ∀ {x y z : G} (f : x ⟶ y) (g : y ⟶ z),
    map (f ≫ g) = eqToHom (by simp) ≫ ((cats A).map g).toFunctor.map (map f) ≫ map g

theorem Section.congr {A : Family G} (a : Section A) {x y : G} {f g : x ⟶ y} (h : f = g) :
    a.map f = eqToHom (by subst h; rfl) ≫ a.map g := by subst h; simp

def restrict {A : Family G} (a : Section A) (r : H ⥤ G) : Section (reindex A r) where
  obj x := a.obj (r.obj x)
  map f := a.map (r.map f)
  map_id x := by
    dsimp only [cats, reindex, Functor.comp_map, Functor.comp_obj]
    rw [a.congr (r.map_id x), a.map_id]
    simp
  map_comp f g := by
    dsimp only [cats, reindex, Functor.comp_map, Functor.comp_obj]
    rw [a.congr (r.map_comp f g), a.map_comp]
    simp

abbrev Data (H : Context.{u}) (A : Family G) := Σ r : H ⥤ G, Section (reindex A r)

def pair (A : Family G) (p : Data H A) : H ⥤ Ext A where
  obj x := ⟨p.1.obj x, p.2.obj x⟩
  map f := ⟨p.1.map f, p.2.map f⟩
  map_id x := by
    apply Grothendieck.ext _ _ (p.1.map_id x)
    dsimp only [Grothendieck.id_fiber]
    rw [p.2.map_id]
    simp
  map_comp f g := by
    apply Grothendieck.ext _ _ (p.1.map_comp f g)
    dsimp only [Grothendieck.comp_fiber]
    rw [p.2.map_comp]
    simp

def split (A : Family G) (w : H ⥤ Ext A) : Data H A :=
  ⟨w ⋙ proj A, {
    obj := fun x => (w.obj x).fiber
    map := fun f => (w.map f).fiber
    map_id := fun x => by
      rw [Grothendieck.congr (w.map_id x), Grothendieck.id_fiber]
      simp; rfl
    map_comp := fun f g => by
      rw [Grothendieck.congr (w.map_comp f g), Grothendieck.comp_fiber]
      simp; rfl }⟩

namespace Expected

def terminal : Prop := ∀ G : Context.{u}, ∃! _ : G ⥤ empty.{u}, True

def laws : Prop := ∀ {G : Context.{u}} (A : Family G),
  (∀ {x y : G} (f : x ⟶ y),
    A.map f ≫ A.map (inv f) = 𝟙 (A.obj x) ∧
    A.map (inv f) ≫ A.map f = 𝟙 (A.obj y)) ∧
  (∀ {X Y : Ext A} (f : X ⟶ Y),
    𝟙 X ≫ f = f ∧ f ≫ 𝟙 Y = f ∧
    f ≫ (arrowIso A f).inv = 𝟙 X ∧ (arrowIso A f).inv ≫ f = 𝟙 Y ∧
    (arrowIso A f).inv.base = inv f.base) ∧
  ∀ {X Y Z W : Ext A} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W),
    (f ≫ g) ≫ h = f ≫ (g ≫ h) ∧
    (f ≫ g).base = f.base ≫ g.base ∧
    (f ≫ g).fiber = eqToHom (by simp) ≫
      ((cats A).map g.base).toFunctor.map f.fiber ≫ g.fiber

def correspondence : Prop := ∀ {G H K : Context.{u}} (A : Family G),
  (∀ w : H ⥤ Ext A, pair A (split A w) = w) ∧
  (∀ p : Data H A, split A (pair A p) = p) ∧
  (∀ (w : H ⥤ Ext A) (s : K ⥤ H), split A (s ⋙ w) =
    ⟨s ⋙ (split A w).1, restrict (split A w).2 s⟩) ∧
  ∀ (p : Data H A) (s : K ⥤ H),
    pair A ⟨s ⋙ p.1, restrict p.2 s⟩ = s ⋙ pair A p

def substitution : Prop := ∀ {G H K : Context.{u}} (A : Family G),
  reindex A (𝟭 G) = A ∧
  (∀ a : Section A, restrict a (𝟭 G) = a) ∧
  lift A (𝟭 G) = 𝟭 (Ext A) ∧
  ∀ (r : H ⥤ G) (s : K ⥤ H),
    reindex (reindex A r) s = reindex A (s ⋙ r) ∧
    (∀ a : Section A, restrict (restrict a r) s = restrict a (s ⋙ r)) ∧
    lift A r ⋙ proj A = proj (reindex A r) ⋙ r ∧
    lift (reindex A r) s ⋙ lift A r = lift A (s ⋙ r)
end Expected
end
end PC2D1.FND04.GContext
