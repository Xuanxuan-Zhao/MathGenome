import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayPowerTransport
open CategoryTheory MonoidalCategory Opposite Limits
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe v
namespace GeoVolumeTwo.MotDayFiberRectification

open Mot MotDay.Core MotDay.Operations MotDayPowerTransport SSet
abbrev prismEnd (X : SSet.{v}) (i : Fin 2) : X ⟶ X ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))
variable {C T : SSet.{v}}
namespace Bridge
variable {r k l p q : ℕ} (φ : Fin p → Option (Fin q)) (o : Fin q)

/-- Partial projection onto the input positions over o. -/
def project (x : Fin p) : Option (Fin (arity φ o)) :=
  if h : φ x = some o then some (Fintype.equivFin (block φ o) ⟨x,h⟩) else none

def position (j : Fin (arity φ o)) : Fin p :=
  ((Fintype.equivFin (block φ o)).symm j).val


/-- A change of the mixed arrow is invisible at o when the
two arrows have the same composite with the partial projection. -/
def Same (u v : Fin r → Option (Fin p)) : Prop :=
  ∀ x, (u x).bind (project φ o) = (v x).bind (project φ o)

/-- An inert mixed arrow, with an explicit choice of the unique
input sent to each output position. -/
structure Inert (r p : ℕ) where
  arrow : Fin r → Option (Fin p)
  pick : Fin p → Fin r
  exactFiber : ∀ i j, arrow i = some j ↔ i = pick j

/-- Test invariance on the composition face of the mixed cube. -/
def Invariant (f : T ⊗ power C p ⟶ C) : Prop :=
  ∀ r (u v : Inert r p), Same φ o u.arrow v.arrow →
    (T ◁ reindex C u.pick) ≫ f = (T ◁ reindex C v.pick) ≫ f


/-- Universal mixed arrow for the chosen output. -/
def inclusion (j : Fin (arity φ o)) := some (position φ o j)

end Bridge
namespace Bridge
variable {r p q : ℕ} {D : SymmetricMonoidal.{v}} (c : Coordinates D C)

/-- Project to one output before applying D. For a mixed edge, all
vertices except the last are on the old side of the comparison. -/
def toOne (u : Fin r → Option (Fin 1)) : power C r ⟶ C :=
  let e := (nerve.edgeMk (show (⟨r⟩ : PointedArity.{v+1}) ⟶ ⟨1⟩ from u)).map D.val
  (coord c r).inv ≫ (eqToHom (congrArg underlying e.src_eq).symm ≫
    edgeFunctor e.edge ≫ eqToHom (congrArg underlying e.tgt_eq)) ≫
    (coord c 1).hom ≫ entry C 1 0

def output (u : Fin r → Option (Fin p)) (j : Fin p) (x : Fin r) : Option (Fin 1) :=
  if u x = some j then some 0 else none

def mixedEdge (u : Fin r → Option (Fin p)) : power C r ⟶ power C p :=
  collect fun j => toOne c (output u j)


end Bridge
namespace Comparison
abbrev Base := nerve PointedArity.{v+1}

variable (H : Base.{v} ⊗ Δ[1] ⟶ Categories.{v})

def atOne : Relations.Arrow Categories.{v} :=
  SSet.yonedaEquiv ((λ_ _).inv ≫
    (SSet.const (nerveEquiv.symm (⟨1⟩ : PointedArity.{v+1})) ▷ _) ≫ H)

/-- Sufficient data on a prism. On each right flag the last condition
only tests the composition face with inert arrows from the left. -/
structure Model (D : SymmetricMonoidal.{v}) (c : Coordinates D C) where
  G : MonoidalDiagram.{v}
  H : Base.{v} ⊗ Δ[1] ⟶ Categories.{v}
  left : prismEnd _ 0 ≫ H = D.val
  right : prismEnd _ 1 ≫ H = G
  objects : ∀ n (x : Base.obj (op n)) i, ((G.app _ x).ob i).val = power C (x.obj i).size
  projections : ∀ r (i : Fin r),
    let d := fun k => eqToIso (objects ⦋0⦌ (nerveEquiv.symm ⟨k⟩) 0)
    ((d r).inv ≫ Mot.projection G r i ≫ (d 1).hom) ≫ entry C 1 0 = entry C r i
  edge : Monoidal.Realizes (atOne H) ((coord c 1).hom ≫
    (eqToIso (objects ⦋0⦌ (nerveEquiv.symm ⟨1⟩) 0)).inv)
  cuts : ∀ n (x : Base.obj (op n)) (i j : Mot.Index n) (l : i ≤ j)
    m (s : Mot.Flag n m) (w : Mot.Admissible i j s),
    ∃ f : Mot.Family m (power C (x.obj i).size) (power C (x.obj j).size),
      HEq ((G.app _ x).act i j m s w) f ∧
      ∀ o r (u v : Bridge.Inert r (x.obj i).size),
        Bridge.Same (x.map (homOfLE l)) o u.arrow v.arrow →
        (stdSimplex.obj m ◁ Bridge.mixedEdge c u.arrow) ≫ f ≫ entry C _ o =
        (stdSimplex.obj m ◁ Bridge.mixedEdge c v.arrow) ≫ f ≫ entry C _ o


end Comparison
open Comparison
namespace Cone
abbrev Chain (n : SimplexCategory) := ComposableArrows PointedArity.{v+1} n.len

variable {n m l : SimplexCategory} (x : Chain.{v} n) (a : Mot.Index n)
    {Q : PointedArity.{v+1}} (u : x.obj a ⟶ Q)

def obj (Q : PointedArity.{v+1}) (j : Mot.Index n) :=
  if j ≤ a then x.obj j else Q

lemma left {j : Mot.Index n} (h : j ≤ a) : obj x a Q j = x.obj j := ite_eq_left h
lemma right {j : Mot.Index n} (h : ¬ j ≤ a) : obj x a Q j = Q := ite_eq_right h

def arrow {i j : Mot.Index n} (f : i ⟶ j) : obj x a Q i ⟶ obj x a Q j :=
  if hj : j ≤ a then
    eqToHom (left x a ((leOfHom f).trans hj)) ≫ x.map f ≫ eqToHom (left x a hj).symm
  else if hi : i ≤ a then
    eqToHom (left x a hi) ≫ x.map (homOfLE hi) ≫ u ≫ eqToHom (right x a hj).symm
  else eqToHom ((right x a hi).trans (right x a hj).symm)

def extend : Chain.{v} n where
  obj := obj x a Q
  map := arrow x a u
  map_id := by
    intro i
    by_cases hi : i ≤ a <;> simp [arrow,hi]
  map_comp := by
    intro i j k f g
    by_cases hk : k ≤ a
    · have hj := (leOfHom g).trans hk
      simp [arrow,hk,hj]
    by_cases hj : j ≤ a
    · have hi := (leOfHom f).trans hj
      simp [arrow,hk,hj,hi]
      rw [← x.map_comp_assoc]; rfl
    by_cases hi : i ≤ a <;> simp [arrow,hk,hj,hi]

def pull (f : m ⟶ n) : Chain.{v} m := Base.map f.op x

abbrev Simplex (n : SimplexCategory) := CoherentSimplex Quasicategory.{v} true n

end Cone
namespace Initial
open Cone

abbrev Prism := Base.{v} ⊗ Δ[1]
abbrev Color (n : SimplexCategory) := Mot.Index n →o Fin 2

variable {n m : SimplexCategory} (x : Chain.{v} n) (t : Color n)

def Flat : Prop :=
  ∀ i j (e : i ≤ j), t i = 1 →
    ∃ d : x.obj i = x.obj j, x.map (homOfLE e) = eqToHom d

lemma flat_pull (hx : Flat x t) (f : m ⟶ n) :
    Flat (pull x f) (t.comp f.toOrderHom) :=
  fun _ _ e hi => hx _ _ (f.toOrderHom.monotone e) hi


def Cut (a : Mot.Index n) := ∀ i, t i = 0 ↔ i ≤ a

end Initial
namespace Tests
open Cone
variable {n : SimplexCategory}
variable (x : Chain.{v} n) {r : ℕ} (u : Fin r → Option (Fin (x.obj 0).size))

def prepend : Initial.Prism.{v}.obj (op ⦋n.len+1⦌) :=
  (x.precomp (show (⟨r⟩ : PointedArity.{v+1}) ⟶ x.left from u),
    stdSimplex.objEquiv.symm (show ⦋n.len+1⦌ ⟶ ⦋1⦌ from
      SimplexCategory.Hom.mk ⟨fun j => if j.val ≤ 0 then 0 else 1,by
        intro j k h
        dsimp
        split_ifs <;> omega⟩))


end Tests
end GeoVolumeTwo.MotDayFiberRectification
namespace GeoVolumeTwo.MotDayFiberRectification.Frames
open Mot Comparison Cone Initial Tests MotDayPowerTransport MotDay.Operations SSet
variable {n m l : SimplexCategory}
abbrev Piece (m : SimplexCategory) := Initial.Prism.{v}.obj (op m)

def OnRight (z : Piece.{v} m) (j : Mot.Index m) :=
  stdSimplex.asOrderHom z.2 j = 1

/-- The right part of z is labelled by a face (possibly degenerate) of x.
Labels on left vertices are only there to obtain a total order map. -/
def Fits (x : Chain.{v} n) (z : Piece.{v} m) (α : m ⟶ n) : Prop :=
  ∀ l (g : l ⟶ m), (∀ j, OnRight z (g.toOrderHom j)) →
    pull z.1 g = pull x (g ≫ α)

variable {x : Chain.{v} n} {z : Piece.{v} m} {α : m ⟶ n}

lemma Fits.pre (h : Fits x z α) (f : l ⟶ m) :
    Fits x (Initial.Prism.map f.op z) (f ≫ α) :=
  fun k g hg => h k (g ≫ f) hg


def Agree (z : Piece.{v} m) (α β : m ⟶ n) : Prop :=
  ∀ j, OnRight z j → α.toOrderHom j = β.toOrderHom j


/-- Data indexed by the right simplex. Each value includes comparisons
for arbitrary left strings. No choices of inverse degeneracy maps occur. -/
structure Frame (x : Chain.{v} n) where
  get : ∀ m (z : Piece.{v} m) (α : m ⟶ n), Fits x z α → Cone.Simplex.{v} m
  labels : ∀ m z α β h k, Agree z α β → get m z α h = get m z β k
  nat : ∀ m z α h l (f : l ⟶ m),
    get l (Initial.Prism.map f.op z) (f ≫ α) (Fits.pre h f) =
      (get m z α h).restrict f


def lower (k : SimplexCategory) : ⦋k.len+1⦌ ⟶ k :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i.val - 1,by have h : i.val < k.len + 2 := i.isLt; omega⟩,
    fun _ _ e => Nat.sub_le_sub_right e _⟩

namespace Constant
def chain (P : PointedArity.{v+1}) (n : SimplexCategory) : Chain.{v} n :=
  (CategoryTheory.Functor.const _).obj P

end Constant
namespace Matching
/-- A value is already prescribed if the right part is constant,
or if its labels do not hit every vertex of the right simplex. -/
def Known (z : Piece.{v} m) (α : m ⟶ n) : Prop :=
  Flat z.1 (stdSimplex.asOrderHom z.2) ∨
    ∃ β : m ⟶ n, Agree z α β ∧ ¬ Function.Surjective β.toOrderHom

lemma Known.pre (k : Known z α) (f : l ⟶ m) :
    Known (Initial.Prism.map f.op z) (f ≫ α) := by
  rcases k with e|⟨β,w,e⟩
  · exact Or.inl (flat_pull _ _ e f)
  · exact Or.inr ⟨f ≫ β,fun j hj => w _ hj,
      fun h => e (Function.Surjective.of_comp h)⟩

end Matching
namespace Live
variable {i a j : Mot.Index m} {w : Piece.{v} m}

/-- Retain the left string and stop at one output position on the right. -/
def screen (y : Chain.{v} m) (l : a < j) (o : Fin (y.obj j).size) : Chain.{v} m :=
  extend y a (Q := ⟨1⟩) (Bridge.output (y.map (homOfLE l.le)) o)

/-- For each right vertex up to j, compare only positions lying over the
designated output. Include the final position itself. -/
def Linked (z w : Piece.{v} m) (a j : Mot.Index m)
    (o : Fin (z.1.obj j).size) (p : Fin (w.1.obj j).size) : Prop :=
  o.val = p.val ∧ ∀ b (l : a < b) (h : b ≤ j)
    (u : Fin (z.1.obj b).size) (v : Fin (w.1.obj b).size),
    u.val = v.val → z.1.map (homOfLE h) u = some o → w.1.map (homOfLE h) v = some p →
    screen z.1 l u = screen w.1 l v


def Compare (C : SSet.{v}) (z w : Piece.{v} m)
    (Z W : Cone.Simplex.{v} m) : Prop :=
  ∀ a (_hz : Initial.Cut (stdSimplex.asOrderHom z.2) a)
    (_hw : Initial.Cut (stdSimplex.asOrderHom w.2) a) i j (_hi : i ≤ a) (_hj : a < j)
    (o : Fin (z.1.obj j).size) (p : Fin (w.1.obj j).size), Linked z w a j o p →
    ∀ l (s : Mot.Flag m l) (h : Admissible i j s),
    ∃ (f : Family l (power C (z.1.obj i).size) (power C (z.1.obj j).size))
      (g : Family l (power C (w.1.obj i).size) (power C (w.1.obj j).size)),
      HEq (Z.act i j _ s h) f ∧ HEq (W.act i j _ s h) g ∧
      HEq (f ≫ entry C _ o) (g ≫ entry C _ p)

def Compatible (C : SSet.{v}) (x : Chain.{v} n) (F : Frame x) : Prop :=
  ∀ m (z w : Piece.{v} m) (α : m ⟶ n) (h : Fits x z α) (k : Fits x w α),
    Compare C z w (F.get m z α h) (F.get m w α k)

/-- On a new right simplex only projection edges meeting every label
need to be prescribed. This can occur only in dimension one. -/
def NewProjections (C : SSet.{v}) (x : Chain.{v} n) (F : Frame x) : Prop :=
  n.len = 1 → ∀ p (i : Fin p) (α : ⦋1⦌ ⟶ n), Function.Surjective α.toOrderHom →
    ∀ h, HEq (edgeFunctor (F.get _ ((prismEnd Base 1).app _
      (nerve.edgeMk (inert.{v+1} p i)).edge) α h))
      (collect fun _ : Fin 1 => entry C p i)


end Live
variable {i j : Mot.Index n} {s : Mot.Flag n m}
def Valid.Action (C : SSet.{v}) (x : Chain.{v} n) (Z : Cone.Simplex.{v} n)
    (l : i ≤ j) (h : Admissible i j s) : Prop :=
  ∃ f : Family m (power C (x.obj i).size) (power C (x.obj j).size),
    HEq (Z.act i j m s h) f ∧
    ∀ o, Bridge.Invariant (x.map (homOfLE l)) o (f ≫ entry C _ o)

open Matching
variable {D : SymmetricMonoidal.{v}} {C : SSet.{v}} [C.Quasicategory]
structure Partial (c : Coordinates D C) (x : Chain.{v} n) where
  get : ∀ m (z : Piece.{v} m) (α : m ⟶ n), Fits x z α → Known z α → Cone.Simplex.{v} m
  nat : ∀ m z α h k l (f : l ⟶ m),
    get l (Initial.Prism.map f.op z) (f ≫ α) (Fits.pre h f) (Known.pre k f) =
      (get m z α h k).restrict f
  labels : ∀ m z α β h g k d, Agree z α β → get m z α h k = get m z β g d
  compare : ∀ m z w α h g k d, Live.Compare C z w (get m z α h k) (get m w α g d)
  objects : ∀ m z α h k i, ((get m z α h k).ob i).val = power C (z.1.obj i).size
  left : ∀ m z α h k, (∀ i, stdSimplex.asOrderHom z.2 i = 0) →
    get m z α h k = D.val.app _ z.1
  mixed : ∀ z α h k, stdSimplex.asOrderHom z.2 0 = 0 → OnRight z 1 →
    HEq (edgeFunctor (get ⦋1⦌ z α h k))
      (Bridge.mixedEdge c (p := (z.1.obj 1).size) (r := (z.1.obj 0).size)
        (z.1.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))))
  projections : ∀ p (i : Fin p) (α : ⦋1⦌ ⟶ n) h k,
    HEq (edgeFunctor (get _ ((prismEnd Base 1).app _
      (nerve.edgeMk (inert.{v+1} p i)).edge) α h k))
      (collect fun _ : Fin 1 => entry C p i)
  local_action : ∀ m z α h k, (∀ i, OnRight z i) →
    ∀ i j (l : i ≤ j) r (s : Mot.Flag m r) (w : Admissible i j s),
    Valid.Action C z.1 (get m z α h k) l w

def Finished {c : Coordinates D C} (P : Partial c x) : Prop :=
  ∃ F : Frame x, Live.Compatible C x F ∧ Live.NewProjections C x F ∧
    ∀ m z α h k, F.get m z α h = P.get m z α h k

def Expected.glue : Prop :=
  (∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v}) (c : Coordinates D C),
    Strict c → ∀ k (x : Chain.{v} ⦋k⦌), (∀ Q, x ≠ Constant.chain Q ⦋k⦌) →
      ∀ P : Partial c x, Finished P) →
  ∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v}) (c : Coordinates D C),
    Strict c → Nonempty (Comparison.Model D c)

end GeoVolumeTwo.MotDayFiberRectification.Frames
