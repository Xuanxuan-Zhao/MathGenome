import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.ChowCycleSpecs
open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open Specs.SchemeFoundations.FlatPullbackOnChow (PreservesRelations quotientPull)
open Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open scoped TensorProduct AlgebraicGeometry

universe u
noncomputable section
namespace GeoVolumeTwo.MotCorr
open MotProduct

variable {k : Type u} [Field k]

abbrev pair (X Y : Variety k) := pullback X.p Y.p
abbrev base (X Y : Variety k) := pullback.fst X.p Y.p ≫ X.p

instance pairNoeth (X Y : Variety k) : IsNoetherian (pair X Y) :=
  Specs.SchemeFoundations.CartierRestrictionOfCycles.noetherianSource (pullback.snd X.p Y.p)

structure Products (k : Type u) [Field k] : Prop where
  proj : ∀ X Y : Variety k, ClassicallyProjective (base X Y)
  pure : ∀ X Y : Variety k, PureDimensional (pair X Y) (X.dim + Y.dim)

abbrev prod (P : Products k) (X Y : Variety k) : Variety k :=
  ⟨_, base X Y, inferInstance, P.proj X Y, inferInstance, inferInstance, _, P.pure X Y⟩

abbrev Corr (X Y : Variety k) (r : ℤ) := ChowQ (pair X Y) (Y.dim - r)
abbrev Arrow (X Y : Variety k) (m n : ℤ) := Corr X Y (n-m)

abbrev Mor (X Y : Variety k) := {f : X.space ⟶ Y.space // f ≫ Y.p = X.p}
abbrev ident (X : Variety k) : Mor X X := ⟨𝟙 _, Category.id_comp _⟩
abbrev seq {X Y Z : Variety k} (f : Mor X Y) (g : Mor Y Z) : Mor X Z :=
  ⟨f.val ≫ g.val, by rw [Category.assoc, g.property, f.property]⟩
abbrev graph {X Y : Variety k} (f : Mor X Y) : X.space ⟶ pair Y X :=
  pullback.lift f.val (𝟙 _) (by rw [f.property, Category.id_comp])

abbrev p12 (X Y Z : Variety k) : pullback X.p (base Y Z) ⟶ pair X Y :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
    (by rw [Category.assoc, pullback.condition])
abbrev p13 (X Y Z : Variety k) : pullback X.p (base Y Z) ⟶ pair X Z :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition, ← pullback.condition (f := Y.p) (g := Z.p)]) 

structure Operations (k : Type u) [Field k] where
  comp : ∀ {X Y Z : Variety k} {m n l : ℤ},
    Arrow X Y m n →ₗ[ℚ] Arrow Y Z n l →ₗ[ℚ] Arrow X Z m l
  trans : ∀ {X Y : Variety k}, Mor X Y → ∀ m : ℤ, Arrow Y X m m

variable (D : Operations k)

def Formula (P : Products k) (M : Family.{u}) : Prop :=
  ∀ (X Y Z : Variety k),
    let T := prod P X (prod P Y Z)
    let a := p12 X Y Z
    letI : IsNoetherian (pullback X.p (base Y Z)) := T.noeth
    let b := pullback.snd X.p (base Y Z)
    let c := p13 X Y Z
    ∃ (_ : Flat a) (_ : IsProper c) (ha : PureRelativeDimension a Z.dim)
      (hb : PureRelativeDimension b X.dim)
      (A : ∀ i, PreservesRelations a i Z.dim ha)
      (B : ∀ j, PreservesRelations b j X.dim hb)
      (C : ∀ i, Chow T.space i →+ Chow (pair X Z) i),
      (∀ i, LiftsProperPush c i (C i)) ∧
      ∀ (m n l : ℤ) (x : Arrow X Y m n) (y : Arrow Y Z n l),
        HEq (D.comp x y) (rationalMap (C _) (M T _ _
          (rationalMap (quotientPull a _ _ ha (A _)) x)
          (rationalMap (quotientPull b _ _ hb (B _)) y)))

def GraphFormula : Prop :=
  ∀ (X Y : Variety k) (f : Mor X Y), ∃ (_ : IsClosedImmersion (graph f)),
    ∀ m, HEq (D.trans f m) ((1 : ℚ) ⊗ₜ[ℤ] cycleClass _ (closedCycle X.dim (graph f)))

structure Laws : Prop where
  assoc : ∀ {X Y Z W : Variety k} {m n l t : ℤ}
    (a : Arrow X Y m n) (b : Arrow Y Z n l) (c : Arrow Z W l t),
    D.comp (D.comp a b) c = D.comp a (D.comp b c)
  left : ∀ {X Y : Variety k} {m n : ℤ} (a : Arrow X Y m n),
    D.comp (D.trans (ident X) m) a = a
  right : ∀ {X Y : Variety k} {m n : ℤ} (a : Arrow X Y m n),
    D.comp a (D.trans (ident Y) n) = a
  functorial : ∀ {X Y Z : Variety k} (f : Mor X Y) (g : Mor Y Z) (m : ℤ),
    D.comp (D.trans g m) (D.trans f m) = D.trans (seq f g) m

structure Motive where
  variety : Variety k
  twist : ℤ
  p : Arrow variety variety twist twist
  idem : D.comp p p = p

variable {D}
abbrev Raw (A B : Motive D) := Arrow A.variety B.variety A.twist B.twist
def Supported (A B : Motive D) (x : Raw A B) : Prop :=
  D.comp A.p x = x ∧ D.comp x B.p = x
abbrev Hom (A B : Motive D) := {x : Raw A B // Supported A B x}

def Split (A : Motive D) (e : Raw A A) : Prop :=
  ∃ (he : D.comp e e = e) (hf : D.comp (A.p - e) (A.p - e) = A.p - e),
    let B : Motive D := ⟨A.variety, A.twist, e, he⟩
    let C : Motive D := ⟨A.variety, A.twist, A.p - e, hf⟩
    ∃ (i : Hom B A) (r : Hom A B) (j : Hom C A) (s : Hom A C),
      i.val = e ∧ r.val = e ∧ j.val = A.p - e ∧ s.val = A.p - e ∧
      D.comp i.val r.val = B.p ∧ D.comp j.val s.val = C.p ∧
      D.comp i.val s.val = 0 ∧ D.comp j.val r.val = 0 ∧
      D.comp r.val i.val + D.comp s.val j.val = A.p

variable (D)
structure Completion : Prop where
  corner : ∀ (A B : Motive D) (x : Raw A B), Supported A B x ↔
    ∃ y : Raw A B, D.comp (D.comp A.p y) B.p = x
  identity : ∀ A : Motive D, Supported A A A.p
  closed : ∀ (A B C : Motive D) (x : Hom A B) (y : Hom B C),
    Supported A C (D.comp x.val y.val)
  split : ∀ (A : Motive D) (e : Hom A A), D.comp e.val e.val = e.val → Split A e.val
  zero : ∀ (A B : Motive D), IsEmpty A.variety.space →
    Nonempty (Unique (Hom A B) × Unique (Hom B A))

def Good (M : Family.{u}) : Prop :=
  ∀ {k : Type u} [Field k] (V : Variety k), MotProduct.Laws (M V) ∧
    (∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K], Extension M V K) ∧
    ∀ (W : Variety k) (f : V.space ⟶ W.space) [Flat f] [IsProper f],
      f ≫ W.p = V.p → ∀ (e : ℕ) (h : PureRelativeDimension f e),
        V.dim = W.dim + e → Projection M V W f e h

end GeoVolumeTwo.MotCorr

namespace Specs.GeoVolumeTwo.MotCorr
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.MotProduct _root_.GeoVolumeTwo.MotCorr

def correspondenceType : Prop :=
  ∃ M : Family.{u}, Good M ∧ ∀ (k : Type u) [Field k],
    (∀ (X : Variety k), IsEmpty X.space → ∀ i, Subsingleton (ChowQ X.space i)) ∧
    ∃ (P : Products k) (D : Operations k), Formula D P M ∧ GraphFormula D ∧
      _root_.GeoVolumeTwo.MotCorr.Laws D ∧ Completion D
end Specs.GeoVolumeTwo.MotCorr
