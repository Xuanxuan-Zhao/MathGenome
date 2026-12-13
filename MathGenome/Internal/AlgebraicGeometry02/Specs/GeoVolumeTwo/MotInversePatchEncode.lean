import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMonoidal

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotInverseLargeExtensions.Prism
open Mot Mot.Monoidal SSet
abbrev Palette := Fin 3 → Vertex Ambient.{u}
variable {n l m : SimplexCategory}

def constant (x : Vertex Ambient.{u}) (n : SimplexCategory) : Ambient.{u}.obj (op n) :=
  Ambient.map (n.const ⦋0⦌ 0).op x

structure Tile (D : Palette.{u}) (n : SimplexCategory) where
  label : Index n →o Fin 3
  val : Ambient.{u}.obj (op n)
  fixed : ∀ l (f : l ⟶ n) k, (∀ i, label (f.toOrderHom i) = k) →
    Ambient.map f.op val = constant (D k) l

namespace Tile
variable {D : Palette.{v}} (x : Tile D n)

def pre (f : l ⟶ n) : Tile D l where
  label := x.label.comp f.toOrderHom
  val := Ambient.map f.op x.val
  fixed k a i h := by
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
    exact x.fixed k (a ≫ f) i h
end Tile

def triple (i : Relations.Arrow Ambient.{u}) (G : Vertex Ambient.{u}) : Palette.{u}
  | 0 => Ambient.δ 1 i
  | 1 => Ambient.δ 0 i
  | 2 => G
abbrev time (k : Fin 3) := (SimplexCategory.δ k).toOrderHom

lemma arrow_const (e : Relations.Arrow Ambient.{u}) (b : Fin 2) :
    Ambient.map (SimplexCategory.const n ⦋1⦌ b).op e =
    constant (Ambient.δ b.rev e) n := by
  unfold constant
  change _ = Ambient.map _ (Ambient.map (SimplexCategory.δ b.rev).op e)
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  have w : SimplexCategory.const n ⦋1⦌ b =
      n.const ⦋0⦌ 0 ≫ SimplexCategory.δ b.rev := by
    ext i; fin_cases b <;> rfl
  rw [w]; rfl

def edgeTile (C : Palette.{u}) (k : Fin 3) (e : Relations.Arrow Ambient.{u})
    (l : Ambient.δ 1 e = C (time k 0)) (r : Ambient.δ 0 e = C (time k 1)) : Tile C ⦋1⦌ where
  label := time k
  val := e
  fixed := by
    intro m f a h
    have s : f = m.const _ (f.toOrderHom 0) := by
      ext i
      apply congrArg Fin.val
      apply (show ∀ x y : Fin 2, time k x = time k y → x = y by fin_cases k <;> decide)
      exact (h i).trans (h 0).symm
    rw [s,arrow_const,← h 0]
    rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) (f.toOrderHom 0) with z|z
    · rw [z]; exact congrArg (fun x => constant x m) l
    · rw [z]; exact congrArg (fun x => constant x m) r

def firstTile (i : Relations.Arrow Ambient.{u}) (Z : Vertex Ambient.{u}) : Tile (triple i Z) ⦋1⦌ :=
  edgeTile _ 2 i rfl rfl

def longTile (i : Relations.Arrow Ambient.{u}) {Z : Vertex Ambient.{u}}
    (a : SSet.Edge (Ambient.δ 1 i) Z) : Tile (triple i Z) ⦋1⦌ :=
  edgeTile _ 1 a.edge a.src_eq a.tgt_eq
structure Patch {C : Palette.{u}} (i e : Tile C ⦋1⦌) (T : SSet.{w}) where
  tri : ∀ m : SimplexCategory, (m ⟶ ⦋2⦌) → T.obj (op m) → Tile C m
  sq : ∀ m : SimplexCategory, (m ⟶ ⦋1⦌) → (m ⟶ ⦋1⦌) → T.obj (op m) → Tile C m
  labTri : ∀ m a x, (tri m a x).label = a.toOrderHom
  labSq : ∀ m a b x, (sq m a b x).label = (a ≫ SimplexCategory.δ (1 : Fin 3)).toOrderHom
  natTri : ∀ m a x l (f : l ⟶ m), (tri m a x).pre f = tri l (f ≫ a) (T.map f.op x)
  natSq : ∀ m a b x l (f : l ⟶ m), (sq m a b x).pre f = sq l (f ≫ a) (f ≫ b) (T.map f.op x)
  left : ∀ m a x, tri m (a ≫ SimplexCategory.δ (2 : Fin 3)) x = i.pre a
  start : ∀ m a x, sq m a (m.const _ 0) x = tri m (a ≫ SimplexCategory.δ (1 : Fin 3)) x
  stop : ∀ m a x, sq m a (m.const _ 1) x = e.pre a

namespace Raw

variable {T U A : SSet.{u}} {d : ℕ}

def read (f : T ⟶ Mapping Δ[d] A) (m : SimplexCategory) (a : m ⟶ ⦋d⦌)
    (x : T.obj (op m)) : A.obj (op m) :=
  (uncurry f).app _ (stdSimplex.objEquiv.symm a,x)

def square {x y : Vertex A} (p : T ⟶ Mapping Δ[1] (mappingSpace x y)) (m : SimplexCategory)
    (a b : m ⟶ ⦋1⦌) (z : T.obj (op m)) :=
  read (uncurry p ≫ forgetEndpoints _ _) m a (stdSimplex.objEquiv.symm b,z)

end Raw

namespace Expected
open Raw in
def read_ext : Prop := ∀ {T A : SSet.{u}} {d : ℕ} {f g : T ⟶ Mapping Δ[d] A} (_h : ∀ m a x, read f m a x = read g m a x),
    f = g

open Raw in
def read_pre : Prop := ∀ {T U A : SSet.{u}} {d : ℕ} {m : SimplexCategory} (f : T ⟶ Mapping Δ[d] A) (p : U ⟶ T)
    (a : m ⟶ ⦋d⦌) (x : U.obj (op m)),
    read (p ≫ f) m a x = read f m a (p.app _ x)

open Raw in
def square_ext : Prop := ∀ {T A : SSet.{u}} {x y : Vertex A} {p q : T ⟶ Mapping Δ[1] (mappingSpace x y)}
    (_h : ∀ m a b z, square p m a b z = square q m a b z), p = q

open Raw in
def square_pre : Prop := ∀ {T U A : SSet.{u}} {m : SimplexCategory} {x y : Vertex A} (p : T ⟶ Mapping Δ[1] (mappingSpace x y)) (j : U ⟶ T)
    (a b : m ⟶ ⦋1⦌) (z : U.obj (op m)),
    square (j ≫ p) m a b z = square p m a b (j.app _ z)


def encode : Prop :=
  ∀ (i : Relations.Arrow Ambient.{u}) (G : Vertex Ambient.{u})
    (e : SSet.Edge (Ambient.δ 1 i) G) (F : Vertex (mappingSpace (Ambient.δ 1 i) G)),
    (forgetEndpoints _ _).app _ F = Named (SSet.yonedaEquiv.symm e.edge) →
    ∀ (T : SSet.{u+1}) (a : T ⟶ mappingSpace (Ambient.δ 0 i) G)
      (t : T ⟶ Mapping Δ[2] Ambient.{u})
      (p : T ⟶ Mapping Δ[1] (mappingSpace (Ambient.δ 1 i) G)),
      t ≫ edgeRestriction _ 2 = SSet.const (Named (SSet.yonedaEquiv.symm i)) →
      t ≫ edgeRestriction _ 0 = a ≫ forgetEndpoints _ _ →
      (p ≫ evalAt _ 1 0) ≫ forgetEndpoints _ _ = t ≫ edgeRestriction _ 1 →
      p ≫ evalAt _ 1 1 = SSet.const F →
      ∃ b : Patch (firstTile i G) (longTile i e) T,
        (∀ m d x, (b.tri m d x).val = Raw.read t m d x) ∧
        (∀ m r s x, (b.sq m r s x).val = Raw.square p m r s x)
end Expected
end GeoVolumeTwo.MotInverseLargeExtensions.Prism
