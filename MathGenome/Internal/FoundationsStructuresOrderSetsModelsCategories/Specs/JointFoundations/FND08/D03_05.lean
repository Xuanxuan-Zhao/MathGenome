import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FiberedData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_03
import Mathlib.Topology.Sets.Opens
import Mathlib.CategoryTheory.Category.Preorder

open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace Specs.JointFoundations.FND08.Descent
open Fibered
universe t v w u z

def Glues {A : Type u} [Category.{v} A] {B : Type z} [Category.{w} B] (F : A ⥤ B) :=
  ∀ (x y : A) (a : F.obj x ⟶ F.obj y), ∃! b : x ⟶ y, F.map b = a

def Effective {A : Type u} [Category.{v} A] {B : Type z} [Category.{w} B] (F : A ⥤ B) :=
  ∀ d : B, ∃ x : A, Nonempty (F.obj x ≅ d)

def Criterion := ∀ {C : Type u} [Category.{v} C] {E : Type z} [Category.{w} E]
  {p : E ⥤ C} (R : System p) (h : Coherent R) {ι : Type t} {S : C} {X : ι → C}
  {f : ∀ i, X i ⟶ S} (sq : ∀ i j, ChosenPullback (f i) (f j))
  (tr : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)),
  let F := restriction R h sq tr
  HasQuasiInverse F ↔ Glues F ∧ Effective F

variable {X : Type u} [TopologicalSpace X] {U V W : Opens X} {I : Type u}

structure Cover (U : Opens X) (I : Type u) where
  piece : I → Opens X
  sub (i) : piece i ≤ U
  covers : ∀ x ∈ U, ∃ i, x ∈ piece i

structure Sh (U : Opens X) where
  S (V : Opens X) : V ≤ U → Type u
  r {V W : Opens X} (h : V ≤ U) (k : W ≤ V) : S V h → S W (k.trans h)
  self {V : Opens X} (h : V ≤ U) (s : S V h) : r h le_rfl s = s
  trans {V W T : Opens X} (h : V ≤ U) (k : W ≤ V) (l : T ≤ W) (s : S V h) :
    r (k.trans h) l (r h k s) = r h (l.trans k) s
  glue {V : Opens X} (h : V ≤ U) {J : Type u} (A : Cover V J)
    (s : ∀ i, S (A.piece i) ((A.sub i).trans h))
    (matchOn : ∀ i j (T : Opens X) (a : T ≤ A.piece i) (b : T ≤ A.piece j),
      r ((A.sub i).trans h) a (s i) = r ((A.sub j).trans h) b (s j)) :
    ∃! x : S V h, ∀ i, r h (A.sub i) x = s i

def cut (F : Sh U) (h : V ≤ U) : Sh V where
  S W k := F.S W (k.trans h)
  r k := F.r (k.trans h)
  self k := F.self (k.trans h)
  trans k := F.trans (k.trans h)
  glue k := F.glue (k.trans h)

@[ext] structure Map (F G : Sh U) where
  app (V : Opens X) (h : V ≤ U) : F.S V h → G.S V h
  nat {V W : Opens X} (h : V ≤ U) (k : W ≤ V) (s : F.S V h) :
    G.r h k (app V h s) = app W (k.trans h) (F.r h k s)

instance : Category (Sh U) where
  Hom := Map
  id _ := ⟨fun _ _ s => s, by intros; rfl⟩
  comp a b := ⟨fun V h s => b.app V h (a.app V h s), by
    intros; rw [b.nat, a.nat]⟩

def localMap {F G : Sh U} (a : Map F G) (h : V ≤ U) : Map (cut F h) (cut G h) :=
  ⟨fun W k => a.app W (k.trans h), fun k l s => a.nat (k.trans h) l s⟩

/-- In the split fibration, arrows over h are maps into the restriction. -/
abbrev Over (F : Sh V) (G : Sh U) (h : V ≤ U) := Map F (cut G h)

def overComp {F : Sh W} {G : Sh V} {H : Sh U} {k : W ≤ V} {h : V ≤ U}
    (a : Over F G k) (b : Over G H h) : Over F H (k.trans h) :=
  ⟨fun T l s => b.app T (l.trans k) (a.app T l s), by
    intro T R l m s
    exact (b.nat (l.trans k) m _).trans (congrArg (b.app R (m.trans (l.trans k))) (a.nat l m s))⟩

def lift (G : Sh U) (h : V ≤ U) : Over (cut G h) G h := 𝟙 (cut G h)

def Cartesian := ∀ {X : Type u} [TopologicalSpace X] {U V W : Opens X}
  (G : Sh U) (h : V ≤ U) (F : Sh W) (k : W ≤ V) (a : Over F G (k.trans h)),
  ∃! b : Over F (cut G h) k, overComp b (lift G h) = a

structure Datum (A : Cover U I) where
  F (i : I) : Sh (A.piece i)
  θ (i j : I) (V : Opens X) (a : V ≤ A.piece i) (b : V ≤ A.piece j) :
    (F i).S V a → (F j).S V b
  nat (i j : I) {V W : Opens X} (a : V ≤ A.piece i) (b : V ≤ A.piece j) (k : W ≤ V) (s) :
    (F j).r b k (θ i j V a b s) =
      θ i j W (k.trans a) (k.trans b) ((F i).r a k s)
  diag (i : I) (V : Opens X) (a : V ≤ A.piece i) (s) : θ i i V a a s = s
  tri (i j l : I) (V : Opens X) (a : V ≤ A.piece i) (b : V ≤ A.piece j) (c : V ≤ A.piece l) (s) :
    θ j l V b c (θ i j V a b s) = θ i l V a c s

variable {A : Cover U I}

@[ext] structure Compatible (D E : Datum A) where
  f (i : I) : Map (D.F i) (E.F i)
  comm (i j : I) (V : Opens X) (a : V ≤ A.piece i) (b : V ≤ A.piece j) (s) :
    E.θ i j V a b ((f i).app V a s) = (f j).app V b (D.θ i j V a b s)

instance : Category (Datum A) where
  Hom := Compatible
  id D := ⟨fun i => 𝟙 (D.F i), by intros; rfl⟩
  comp {D E H} f g := ⟨fun i => ⟨fun V a s => (g.f i).app V a ((f.f i).app V a s), by intros; rw [Map.nat, Map.nat]⟩, by
    intro i j V a b s
    exact (g.comm i j V a b _).trans (congrArg ((g.f j).app V b) (f.comm i j V a b s))⟩

def restrict (A : Cover U I) : Sh U ⥤ Datum A where
  obj G := {
    F := fun i => cut G (A.sub i)
    θ := fun _ _ _ _ _ s => s
    nat := by intros; rfl
    diag := by intros; rfl
    tri := by intros; rfl }
  map f := ⟨fun i => localMap f (A.sub i), by intros; rfl⟩

def Transitions := ∀ {X : Type u} [TopologicalSpace X] {U : Opens X}
  {I : Type u} {A : Cover U I} (D : Datum A) (i j : I),
  ∃ e : cut (D.F i) (inf_le_left (b := A.piece j)) ≅
      cut (D.F j) (inf_le_right (a := A.piece i)),
    ∀ (V : Opens X) (h : V ≤ A.piece i ⊓ A.piece j),
      Map.app e.hom V h = D.θ i j V (h.trans inf_le_left) (h.trans inf_le_right)

def OpenDescent := ∀ {X : Type u} [TopologicalSpace X] {U : Opens X}
  {I : Type u} (A : Cover U I), Glues (restrict A) ∧ Effective (restrict A) ∧
    HasQuasiInverse (restrict A)

structure Total (X : Type u) [TopologicalSpace X] where
  base : Opens X
  sheaf : Sh base

structure Arrow (P Q : Total X) where
  le : P.base ≤ Q.base
  map : Over P.sheaf Q.sheaf le

instance : Category (Total X) where
  Hom := Arrow
  id P := ⟨le_rfl, lift P.sheaf le_rfl⟩
  comp f g := ⟨f.le.trans g.le, overComp f.map g.map⟩
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

def projection (X : Type u) [TopologicalSpace X] : Total X ⥤ Opens X where
  obj P := P.base
  map f := homOfLE (Arrow.le f)

def SheafFibration := ∀ (X : Type u) [TopologicalSpace X], (projection X).IsFibered

end Specs.JointFoundations.FND08.Descent
