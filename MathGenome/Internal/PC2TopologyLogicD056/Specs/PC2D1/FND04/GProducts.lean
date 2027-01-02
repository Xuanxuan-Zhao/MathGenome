import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GContext

open CategoryTheory
universe u
namespace PC2D1.FND04.GProducts
open GContext
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G H : Context.{u}} {A : Family G}

abbrev act (A : Family G) {x y : G} (f : x ⟶ y) := ((cats A).map f).toFunctor

structure Component (s t : Section A) where
  app : ∀ x, s.obj x ⟶ t.obj x
  naturality : ∀ {x y} (f : x ⟶ y), s.map f ≫ app y = (act A f).map (app x) ≫ t.map f

@[ext] theorem Component.ext {s t : Section A} {m n : Component s t}
    (e : ∀ x, m.app x = n.app x) : m = n := by
  cases m; cases n; congr; exact funext e

instance sectionCat : Category.{u} (Section A) where
  Hom := Component
  id s := ⟨fun _ => 𝟙 _, by intros; simp⟩
  comp m n := ⟨fun x => m.app x ≫ n.app x, by
    intro x y f
    rw [← Category.assoc, m.naturality, Category.assoc, n.naturality,
      Functor.map_comp, Category.assoc]⟩
  id_comp m := Component.ext fun _ => Category.id_comp _
  comp_id m := Component.ext fun _ => Category.comp_id _
  assoc m n p := Component.ext fun _ => Category.assoc _ _ _

instance fiberGroupoid (A : Family G) (x : G) : Groupoid ((cats A).obj x) :=
  inferInstanceAs (Groupoid (A.obj x))

instance sectionGroupoid : Groupoid.{u} (Section A) where
  inv m := ⟨fun x => inv (Component.app m x), by
    intro x y f
    rw [Functor.map_inv]
    apply (cancel_epi ((act A f).map (Component.app m x))).mp
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc,
      ← Component.naturality, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩
  inv_comp m := Component.ext fun _ => IsIso.inv_hom_id _
  comp_inv m := Component.ext fun _ => IsIso.hom_inv_id _

abbrev inc (A : Family G) (x : G) : A.obj x ⥤ Ext A := Grothendieck.ι (cats A) x
abbrev Fib (B : Family (extend A)) (x : G) := reindex B (inc A x)
abbrev Sec (B : Family (extend A)) (x : G) := Grpd.of (Section (Fib B x))
abbrev back (A : Family G) {x y : G} (f : x ⟶ y) : A.obj y ⥤ A.obj x := act A (inv f)
def hor (A : Family G) {x y : G} (f : x ⟶ y) (b : A.obj y) :
    (inc A x).obj ((back A f).obj b) ⟶ (inc A y).obj b :=
  ⟨f, eqToHom (by
    change (act A (inv f) ⋙ act A f).obj b = b
    have e : act A (inv f) ⋙ act A f = 𝟭 _ :=
      congrArg Cat.Hom.toFunctor (show (cats A).map (inv f) ≫ (cats A).map f = 𝟙 _ by simp)
    rw [e]; rfl)⟩

structure Change (C : Family G) (D : Family H) where
  R : H ⥤ G
  L : R ⋙ C ⟶ D

namespace Change
variable {C : Family G} {D : Family H} (p : Change C D)
abbrev out (x : H) : (cats C).obj (p.R.obj x) ⥤ (cats D).obj x := p.L.app x
theorem square {x y : H} (f : x ⟶ y) :
    p.out x ⋙ act D f = act C (p.R.map f) ⋙ p.out y :=
  (p.L.naturality f).symm

def push (s : Section C) : Section D where
  obj x := (p.out x).obj (s.obj (p.R.obj x))
  map {x y} f := eqToHom (Functor.congr_obj (p.square f) _) ≫ (p.out y).map (s.map (p.R.map f))
  map_id x := by
    rw [s.congr (p.R.map_id x), s.map_id]
    simp [eqToHom_map]
  map_comp {x y z} f g := by
    rw [s.congr (p.R.map_comp f g), s.map_comp]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]
    have e := Functor.congr_hom (p.square g) (s.map (p.R.map f))
    dsimp only [Functor.comp_map] at e
    rw [e]
    simp [act]

def send : Section C ⥤ Section D where
  obj := p.push
  map {s t} m := ⟨fun x => (p.out x).map (Component.app m (p.R.obj x)), by
    intro x y f
    dsimp only [push]
    have e := Functor.congr_hom (p.square f) (Component.app m (p.R.obj x))
    dsimp only [Functor.comp_map] at e
    rw [e]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Functor.map_comp, Component.naturality]⟩
  map_id s := Component.ext fun x => (p.out x).map_id _
  map_comp m n := Component.ext fun x => (p.out x).map_comp _ _
end Change

theorem hor_nat {x y : G} (f : x ⟶ y) {a b : A.obj y} (h : a ⟶ b) :
    (inc A x).map ((back A f).map h) ≫ hor A f b =
    hor A f a ≫ (inc A y).map h := by
  apply Grothendieck.ext _ _ ((Category.id_comp f).trans (Category.comp_id f).symm)
  have e : act A (inv f) ⋙ act A f = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (show (cats A).map (inv f) ≫ (cats A).map f = 𝟙 _ by simp)
  have w := Functor.congr_hom e h
  dsimp only [Functor.comp_map, Functor.id_map, act] at w
  simp [inc, Grothendieck.ι, hor, back, act, eqToHom_map, w]

def shift (B : Family (extend A)) {x y : G} (f : x ⟶ y) :
    Change (Fib B x) (Fib B y) where
  R := back A f
  L := { app := fun b => B.map (hor A f b)
         naturality := fun _ _ h => by
           dsimp only [Fib, reindex, Functor.comp_map]
           rw [← B.map_comp, ← B.map_comp, hor_nat] }

abbrev Along (A : Family G) (r : H ⥤ G) :
    extend (reindex A r) ⥤ extend A := lift A r
abbrev argument (a : Section A) : G ⥤ extend A := pair A ⟨𝟭 G, a⟩

structure Strict where
  unit : ∀ {G : Context.{u}} {A : Family G} (B : Family (extend A)) (x : G),
    (shift B (𝟙 x)).send = 𝟭 _
  mul : ∀ {G : Context.{u}} {A : Family G} (B : Family (extend A)) {x y z : G}
    (f : x ⟶ y) (g : y ⟶ z),
    (shift B (f ≫ g)).send = (shift B f).send ⋙ (shift B g).send

def product (l : Strict.{u}) (B : Family (extend A)) : Family G where
  obj := Sec B
  map f := (shift B f).send
  map_id := l.unit B
  map_comp := l.mul B

structure Abstraction (l : Strict.{u}) where
  curry : ∀ {G : Context.{u}} {A : Family G} (B : Family (extend A)),
    Section B ≃ Section (product l B)
  vertical : ∀ {G : Context.{u}} {A : Family G} (B : Family (extend A)) (w : Section B) (x : G),
    ((curry B w).obj x : Section (Fib B x)) = restrict w (inc A x)
  horizontal : ∀ {G : Context.{u}} {A : Family G} (B : Family (extend A)) (w : Section B)
    {x y : G} (f : x ⟶ y) (b : A.obj y),
    HEq (Component.app (A := Fib B y) ((curry B w).map f) b) (w.map (hor A f b))

def application {l : Strict.{u}} (c : Abstraction l) (B : Family (extend A))
    (s : Section (product l B)) (a : Section A) : Section (reindex B (argument a)) :=
  restrict ((c.curry B).symm s) (argument a)

def Expected : Prop := ∃ (l : Strict.{u}) (c : Abstraction l),
  ∀ {G H : Context.{u}} {A : Family G} (B : Family (extend A)) (r : H ⥤ G),
    product l (reindex B (Along A r)) = reindex (product l B) r ∧
    (∀ w : Section B, HEq (c.curry (reindex B (Along A r)) (restrict w (Along A r)))
      (restrict (c.curry B w) r)) ∧
    (∀ w : Section B, ∀ a : Section A, application c B (c.curry B w) a =
      restrict w (argument a)) ∧
    (∀ s : Section (product l B), c.curry B ((c.curry B).symm s) = s) ∧
    ∀ (s : Section (product l B)) (t : Section (product l (reindex B (Along A r)))),
      HEq t (restrict s r) → ∀ a : Section A,
      HEq (application c (reindex B (Along A r)) t (restrict a r))
        (restrict (application c B s a) r)

end
end PC2D1.FND04.GProducts
