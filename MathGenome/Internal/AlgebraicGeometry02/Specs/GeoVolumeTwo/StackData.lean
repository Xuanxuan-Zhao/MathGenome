import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesSites
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GroupData
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open MonObj GrpObj ModObj
open scoped CategoryTheory.Obj
universe u v w
noncomputable section
namespace GeoVolumeTwo.Stacks
variable {S : Scheme.{u}}

/-- Split presentation. Pullback identities and composites agree by equality,
so the comparison isomorphisms are transports and coherence is proof irrelevance. -/
structure System (S : Scheme.{u}) where
  Obj : Over S → Type v
  Hom : {T : Over S} → Obj T → Obj T → Type w
  id : {T : Over S} → (x : Obj T) → Hom x x
  comp : {T : Over S} → {x y z : Obj T} → Hom x y → Hom y z → Hom x z
  inv : {T : Over S} → {x y : Obj T} → Hom x y → Hom y x
  unitL : ∀ {T} {x y : Obj T} (a : Hom x y), comp (id x) a = a
  unitR : ∀ {T} {x y : Obj T} (a : Hom x y), comp a (id y) = a
  assoc : ∀ {T} {x y z t : Obj T} (a : Hom x y) (b : Hom y z) (c : Hom z t),
    comp (comp a b) c = comp a (comp b c)
  cancelL : ∀ {T} {x y : Obj T} (a : Hom x y), comp (inv a) a = id y
  cancelR : ∀ {T} {x y : Obj T} (a : Hom x y), comp a (inv a) = id x
  pull : {U T : Over S} → (U ⟶ T) → Obj T → Obj U
  pull_id : ∀ {T} (x : Obj T), pull (𝟙 T) x = x
  pull_comp : ∀ {V U T} (g : V ⟶ U) (f : U ⟶ T) (x : Obj T),
    pull g (pull f x) = pull (g ≫ f) x
  res : {U T : Over S} → (f : U ⟶ T) → {x y : Obj T} → Hom x y → Hom (pull f x) (pull f y)
  res_id : ∀ {T} {x y : Obj T} (a : Hom x y), HEq (res (𝟙 T) a) a
  res_comp : ∀ {V U T} (g : V ⟶ U) (f : U ⟶ T) {x y : Obj T} (a : Hom x y),
    HEq (res g (res f a)) (res (g ≫ f) a)
  map_id : ∀ {U T} (f : U ⟶ T) (x : Obj T), res f (id x) = id (pull f x)
  map_comp : ∀ {U T} (f : U ⟶ T) {x y z : Obj T} (a : Hom x y) (b : Hom y z),
    res f (comp a b) = comp (res f a) (res f b)

namespace System
variable (F : System.{u,v,w} S) {A B T : Over S}

lemma res_congr {x y x' y' : F.Obj T} (f : A ⟶ T)
    {a : F.Hom x y} {b : F.Hom x' y'} (hx : x = x') (hy : y = y') (h : HEq a b) :
    HEq (F.res f a) (F.res f b) := by
  subst x' y'
  rw [eq_of_heq h]

structure Point (x : F.Obj A) (y : F.Obj B) (U : Over S) where
  l : U ⟶ A
  r : U ⟶ B
  iso : F.Hom (F.pull l x) (F.pull r y)

lemma Point.eq {F : System S} {x : F.Obj A} {y : F.Obj B} {p q : F.Point x y T}
    (hl : p.l = q.l) (hr : p.r = q.r) (hi : HEq p.iso q.iso) : p = q := by
  cases p; cases q
  cases hl; cases hr; cases hi; rfl

variable {F} {x : F.Obj A} {y : F.Obj B}
def Point.pre (p : F.Point x y T) {U : Over S} (f : U ⟶ T) : F.Point x y U :=
  ⟨f ≫ p.l, f ≫ p.r, F.pull_comp f p.l x ▸ F.pull_comp f p.r y ▸ F.res f p.iso⟩

lemma Point.pre_iso (p : F.Point x y T) {U : Over S} (f : U ⟶ T) :
    HEq (p.pre f).iso (F.res f p.iso) := by
  unfold pre
  simp only [eqRec_heq_iff]; rfl

variable (F)
/-- Two-fibre product of schemes over the system. -/
def product (x : F.Obj A) (y : F.Obj B) : (Over S)ᵒᵖ ⥤ Type (max u w) where
  obj U := F.Point x y U.unop
  map k := ↾fun p => p.pre k.unop
  map_id := by
    intro U
    apply ConcreteCategory.hom_ext
    intro p
    exact Point.eq (Category.id_comp _) (Category.id_comp _)
      ((p.pre_iso (𝟙 _)).trans (F.res_id _))
  map_comp := by
    intro U V W f g
    apply ConcreteCategory.hom_ext
    intro p
    apply Point.eq (Category.assoc _ _ _) (Category.assoc _ _ _)
    exact (p.pre_iso (g.unop ≫ f.unop)).trans ((F.res_comp _ _ _).symm.trans
      ((F.res_congr g.unop (F.pull_comp _ _ _) (F.pull_comp _ _ _) (p.pre_iso f.unop).symm).trans
        ((p.pre f.unop).pre_iso g.unop).symm))

/-- Unique gluing for isomorphisms and effective object descent. Overlaps
and triple overlaps are evaluated on arbitrary common test schemes. -/
def StackFor (J : GrothendieckTopology (Over S)) : Prop :=
  ∀ {T : Over S} {idx : Type (u+1)} {U : idx → Over S} (f : ∀ i, U i ⟶ T),
  Sieve.ofArrows U f ∈ J T →
  (∀ (x y : F.Obj T) (a : ∀ i, F.Hom (F.pull (f i) x) (F.pull (f i) y)),
    (∀ i j (V : Over S) (g : V ⟶ U i) (h : V ⟶ U j), g ≫ f i = h ≫ f j →
      HEq (F.res g (a i)) (F.res h (a j))) →
    ∃! b : F.Hom x y, ∀ i, F.res (f i) b = a i) ∧
  (∀ (x : ∀ i, F.Obj (U i))
    (d : ∀ i j (V : Over S) (g : V ⟶ U i) (h : V ⟶ U j), g ≫ f i = h ≫ f j →
      F.Hom (F.pull g (x i)) (F.pull h (x j))),
    (∀ i j V g h e (W : Over S) (k : W ⟶ V),
      HEq (F.res k (d i j V g h e)) (d i j W (k ≫ g) (k ≫ h) (by simp [e]))) →
    (∀ i j k V g h l (e : g ≫ f i = h ≫ f j) (e' : h ≫ f j = l ≫ f k),
      F.comp (d i j V g h e) (d j k V h l e') = d i k V g l (e.trans e')) →
    ∃ (z : F.Obj T) (a : ∀ i, F.Hom (F.pull (f i) z) (x i)),
      ∀ i j V g h e, HEq (F.comp (F.res g (a i)) (d i j V g h e)) (F.res h (a j)))

def Fppf : Prop := F.StackFor (Descent.fppfTopologyOver S)
def Fpqc : Prop := F.StackFor (Descent.fpqcTopologyOver S)
end System

variable {A B : Over S} (P : (Over S)ᵒᵖ ⥤ Type w)

/-- Represent the product over a presheaf, testing a property of its
second projection. -/
def SchemeTest (a : P.obj (op A)) (b : P.obj (op B))
    (Q : ∀ R : Over S, (R ⟶ B) → Prop) : Prop :=
  ∃ (R : Over S) (l : R ⟶ A) (r : R ⟶ B), Q R r ∧
    P.map l.op a = P.map r.op b ∧
    ∀ (V : Over S) (i : V ⟶ A) (j : V ⟶ B), P.map i.op a = P.map j.op b →
      ∃! k : V ⟶ R, k ≫ l = i ∧ k ≫ r = j

def Chart (a : P.obj (op A)) : Prop :=
  ∀ (T : Over S) (b : P.obj (op T)),
    SchemeTest P a b (fun _ r => Etale r.left ∧ Surjective r.left)

def Space : Prop :=
  Presheaf.IsSheaf (Scheme.etaleTopology.over S) P ∧
  (∀ (T U : Over S) (a : P.obj (op T)) (b : P.obj (op U)),
    SchemeTest P a b (fun _ _ => True)) ∧
  ∃ (T : Over S) (a : P.obj (op T)), Chart P a

namespace System
variable (F : System.{u,v,w} S)
def SpaceDiagonal : Prop :=
  ∀ (T U : Over S) (x : F.Obj T) (y : F.Obj U), Space (F.product x y)

/-- Test smoothness (or étaleness) and surjectivity on a surjective
étale scheme chart of each base change of the proposed atlas. -/
def Atlas (x : F.Obj A) (Q : MorphismProperty Scheme.{u}) : Prop :=
  ∀ (T : Over S) (y : F.Obj T), Space (F.product x y) ∧
    ∃ (U : Over S) (p : F.Point x y U), Chart (F.product x y) (A := U) p ∧
      Q p.r.left ∧ Surjective p.r.left

def Algebraic : Prop := F.Fppf ∧ F.SpaceDiagonal ∧
  ∃ (T : Over S) (x : F.Obj T), F.Atlas x @Smooth

def DM : Prop := F.Fppf ∧ F.SpaceDiagonal ∧
  ∃ (T : Over S) (x : F.Obj T), F.Atlas x @Etale
end System

variable (G X : Over S) [GrpObj G] [ModObj G X]

/-- A scheme over T (written as an arrow in Over S) with a natural
right action on all generalized points over T. -/
structure Bundle where
  T : Over S
  P : Over S
  π : P ⟶ T
  act : ∀ {V : Over S}, (V ⟶ P) → (V ⟶ G) → (V ⟶ P)
  over : ∀ {V} (p : V ⟶ P) g, act p g ≫ π = p ≫ π
  unit : ∀ {V} (p : V ⟶ P), act p 1 = p
  mul : ∀ {V} (p : V ⟶ P) g h, act (act p g) h = act p (g * h)
  natural : ∀ {U V} (k : U ⟶ V) (p : V ⟶ P) g, k ≫ act p g = act (k ≫ p) (k ≫ g)

variable {G X}
/-- A local section whose orbit gives a natural equivariant bijection
from the trivial bundle, tested over every further base change. -/
def Bundle.TrivialOn (D : Bundle G) {U : Over S} (f : U ⟶ D.T) : Prop :=
  ∃ s : U ⟶ D.P, s ≫ D.π = f ∧
    ∀ (V : Over S) (k : V ⟶ U) (p : V ⟶ D.P), p ≫ D.π = k ≫ f →
      ∃! g : V ⟶ G, D.act (k ≫ s) g = p

def Bundle.Principal (D : Bundle G) : Prop :=
  Sieve.generate (fun _ f => D.TrivialOn f) ∈ Descent.fppfTopologyOver S D.T

variable (G X) in
structure Pair extends Bundle G where
  principal : toBundle.Principal
  uMap : P ⟶ X
  equiv : ∀ {V} (p : V ⟶ P) (g : V ⟶ G), act p g ≫ uMap = g⁻¹ • (p ≫ uMap)

/- Formal base changes. In particular every pair over T occurs
with the identity arrow. The underlying scheme is the ordinary pullback. -/
variable (G X) in
structure Object (T : Over S) where
  data : Pair G X
  along : T ⟶ data.T

variable {T U V : Over S}
namespace Object
abbrev pull (f : U ⟶ T) (x : Object G X T) : Object G X U :=
  ⟨x.data, f ≫ x.along⟩

def scheme (x : Object G X T) : Over T :=
  Over.mk (Limits.pullback.fst x.along x.data.π)

/-- Maps of pulled back schemes, written by their action on points.
The first component h stays fixed. -/
structure Map (x y : Object G X T) where
  app : ∀ {V : Over S} (h : V ⟶ T) (p : V ⟶ x.data.P), p ≫ x.data.π = h ≫ x.along →
    (V ⟶ y.data.P)
  over : ∀ {V} (h : V ⟶ T) p e, app h p e ≫ y.data.π = h ≫ y.along
  natural : ∀ {V W} (k : W ⟶ V) (h : V ⟶ T) p e,
    k ≫ app h p e = app (k ≫ h) (k ≫ p) (by rw [Category.assoc, e, Category.assoc])
  action : ∀ {V} (h : V ⟶ T) p e g,
    app h (x.data.act p g) ((x.data.over p g).trans e) = y.data.act (app h p e) g
  preserve : ∀ {V} (h : V ⟶ T) p e, app h p e ≫ y.data.uMap = p ≫ x.data.uMap

variable {x y z : Object G X T}
def Map.refl (x : Object G X T) : Map x x where
  app _ p _ := p
  over _ _ e := e
  natural _ _ _ _ := rfl
  action _ _ _ _ := rfl
  preserve _ _ _ := rfl

def Map.thenMap (a : Map x y) (b : Map y z) : Map x z where
  app h p e := b.app h (a.app h p e) (a.over h p e)
  over _ _ _ := b.over _ _ _
  natural k h p e := by rw [b.natural]; congr 1; exact a.natural k h p e
  action h p e g := by rw [← b.action]; congr 1; exact a.action h p e g
  preserve h p e := (b.preserve _ _ _).trans (a.preserve h p e)

def Map.pre (f : U ⟶ T) (a : Map x y) : Map (pull f x) (pull f y) where
  app h p e := a.app (h ≫ f) p (e.trans (Category.assoc _ _ _).symm)
  over h p e := (a.over _ _ _).trans (Category.assoc _ _ _)
  natural k h p e := by rw [a.natural]; congr 1
  action _ _ _ _ := a.action _ _ _ _
  preserve _ _ _ := a.preserve _ _ _

@[ext] lemma Map.ext {a b : Map x y}
    (h : ∀ {V} (i : V ⟶ T) p e, a.app i p e = b.app i p e) : a = b := by
  cases a; cases b; congr 1; funext V i p e; exact h i p e

@[ext] structure Arrow (x y : Object G X T) where
  hom : Map x y
  inv : Map y x
  left : hom.thenMap inv = .refl x
  right : inv.thenMap hom = .refl y

def Arrow.refl (x : Object G X T) : Arrow x x :=
  ⟨.refl x, .refl x, rfl, rfl⟩

def Arrow.symm (a : Arrow x y) : Arrow y x :=
  ⟨a.inv, a.hom, a.right, a.left⟩

def Arrow.trans (a : Arrow x y) (b : Arrow y z) : Arrow x z where
  hom := a.hom.thenMap b.hom
  inv := b.inv.thenMap a.inv
  left := by
    change (a.hom.thenMap (b.hom.thenMap b.inv)).thenMap a.inv = _
    rw [b.left]; exact a.left
  right := by
    change (b.inv.thenMap (a.inv.thenMap a.hom)).thenMap b.hom = _
    rw [a.right]; exact b.right

def Arrow.pre (f : U ⟶ T) (a : Arrow x y) : Arrow (pull f x) (pull f y) :=
  ⟨a.hom.pre f, a.inv.pre f, congrArg (Map.pre f) a.left, congrArg (Map.pre f) a.right⟩

lemma Arrow.hext {x' y' : Object G X T} (hx : x = x') (hy : y = y')
    {a : Arrow x y} {b : Arrow x' y'}
    (h : ∀ {W} (i : W ⟶ T) p p' e e', HEq p p' →
      HEq (a.hom.app i p e) (b.hom.app i p' e'))
    (k : ∀ {W} (i : W ⟶ T) p p' e e', HEq p p' →
      HEq (a.inv.app i p e) (b.inv.app i p' e')) : HEq a b := by
  subst x' y'
  exact heq_of_eq (Arrow.ext (Map.ext fun i p e => eq_of_heq (h i p p e e HEq.rfl))
    (Map.ext fun i p e => eq_of_heq (k i p p e e HEq.rfl)))

lemma Map.app_eq (a : Map x y) {i j : V ⟶ T} {p q : V ⟶ x.data.P}
    {e e'} (h : i = j) (k : HEq p q) : HEq (a.app i p e) (a.app j q e') := by
  subst j; cases k; rfl

lemma pullId (x : Object G X T) : pull (𝟙 _) x = x := by simp [pull]
lemma pullComp (g : V ⟶ U) (f : U ⟶ T) (x : Object G X T) :
    pull g (pull f x) = pull (g ≫ f) x := by simp [pull]
end Object

open Object
variable (G X) in
def quotientSystem : System S where
  Obj := Object G X
  Hom := Arrow
  id := Arrow.refl
  comp := Arrow.trans
  inv := Arrow.symm
  unitL _ := rfl
  unitR _ := rfl
  assoc _ _ _ := rfl
  cancelL a := Arrow.ext a.right a.right
  cancelR a := Arrow.ext a.left a.left
  pull := pull
  pull_id := pullId
  pull_comp := pullComp
  res f := fun {_ _} a => Arrow.pre f a
  res_id a := Arrow.hext (pullId _) (pullId _)
    (fun i _ _ _ _ h => a.hom.app_eq (Category.comp_id i) h)
    (fun i _ _ _ _ h => a.inv.app_eq (Category.comp_id i) h)
  res_comp g f := fun {_ _} a => Arrow.hext (pullComp g f _) (pullComp g f _)
    (fun i _ _ _ _ h => a.hom.app_eq (Category.assoc i g f) h)
    (fun i _ _ _ _ h => a.inv.app_eq (Category.assoc i g f) h)
  map_id _ _ := rfl
  map_comp _ := fun {_ _ _} _ _ => rfl

variable (G X)
def trivialBundle : Bundle G where
  T := X
  P := X ⊗ G
  π := fst X G
  act p g := lift (p ≫ fst X G) ((p ≫ snd X G) * g)
  over p g := by simp
  unit p := by simp
  mul p g h := by simp [_root_.mul_assoc]
  natural k p g := by simp [comp_lift, MonObj.comp_mul]

omit [ModObj G X] in
lemma trivialPrincipal : (trivialBundle G X).Principal := by
  unfold Bundle.Principal
  have h : ∀ {U : Over S} (f : U ⟶ X), (trivialBundle G X).TrivialOn f := by
    intro U f
    refine ⟨lift f 1, by simp [trivialBundle], ?_⟩
    intro V k p e
    change p ≫ fst X G = k ≫ f at e
    refine ⟨p ≫ snd X G, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext <;> simp [trivialBundle, MonObj.comp_one]; exact e.symm
    · intro g hg
      have := congrArg (fun a => a ≫ snd X G) hg
      simpa [trivialBundle, MonObj.comp_one] using this
  apply (Descent.fppfTopologyOver S).superset_covering _ ((Descent.fppfTopologyOver S).top_mem _)
  intro U f _
  exact Sieve.le_generate _ _ _ (h f)

def trivialPair : Pair G X where
  toBundle := trivialBundle G X
  principal := trivialPrincipal G X
  uMap := (snd X G)⁻¹ • fst X G
  equiv p g := by
    dsimp [trivialBundle] at p ⊢
    simp [ModObj.comp_smul, GrpObj.comp_inv, SemigroupAction.mul_smul]

def trivialAtlas : (quotientSystem G X).Obj X :=
  ⟨trivialPair G X, 𝟙 X⟩
end GeoVolumeTwo.Stacks

namespace Specs.GeoVolumeTwo.StackData
open _root_.GeoVolumeTwo.Stacks
def systemType := Scheme.{u} → Type (max (u+1) (v+1) (w+1))
def productType := ∀ {S : Scheme.{u}} (F : System.{u,v,w} S) {A B : Over S},
  F.Obj A → F.Obj B → (Over S)ᵒᵖ ⥤ Type (max u w)
def stackForType := ∀ {S : Scheme.{u}}, System.{u,v,w} S → GrothendieckTopology (Over S) → Prop
def conditionType := ∀ {S : Scheme.{u}}, System.{u,v,w} S → Prop
def spaceType := ∀ {S : Scheme.{u}}, ((Over S)ᵒᵖ ⥤ Type w) → Prop
def atlasType := ∀ {S : Scheme.{u}} {A : Over S} (F : System.{u,v,w} S),
  F.Obj A → MorphismProperty Scheme.{u} → Prop
def bundleType := ∀ {S : Scheme.{u}} (G : Over S) [GrpObj G], Type (u+1)
def principalType := ∀ {S : Scheme.{u}} {G : Over S} [GrpObj G], Bundle G → Prop
def pairType := ∀ {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X], Type (u+1)
def objectType := ∀ {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X], Over S → Type (u+1)
def arrowType := ∀ {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X] {T : Over S},
  Object G X T → Object G X T → Type (u+1)
def schemeType := ∀ {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X] {T : Over S},
  Object G X T → Over T
def quotientType := ∀ {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X],
  System.{u,u+1,u+1} S
def trivialPairType := ∀ {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X], Pair G X
def trivialAtlasType := ∀ {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X],
  (quotientSystem G X).Obj X
end Specs.GeoVolumeTwo.StackData

namespace Specs.GeoVolumeTwo.StackData
abbrev SystemValue := @GeoVolumeTwo.Stacks.System.{u,v,w}
abbrev BundleValue := @GeoVolumeTwo.Stacks.Bundle.{u}
abbrev PairValue := @GeoVolumeTwo.Stacks.Pair.{u}
abbrev ObjectValue := @GeoVolumeTwo.Stacks.Object.{u}
abbrev ArrowValue := @GeoVolumeTwo.Stacks.Object.Arrow.{u}
end Specs.GeoVolumeTwo.StackData
