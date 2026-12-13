import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ShortChanges
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DES03

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo GeoVolumeTwo.Elliptic
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
universe u
noncomputable section
namespace GeoVolumeTwo.MOD08

abbrev Q := Stacks.quotientSystem G.{u} U

/-- A span of strict indexed groupoid equivalences. The middle groupoid
has objects (x,y,m) with m : Match x y and arrows the pairs satisfying
Related. Unique lifting in each direction gives full faithfulness, and
the two object projections are surjective. Match may carry data, e.g.
a specified identification of the torsor with the frames of the curve. -/
structure Comparison where
  Match : {T : Over base.{u}} → moduli.Obj T → Q.Obj T → Type (u+1)
  pull : ∀ {T V} (f : V ⟶ T) {x y}, Match x y → Match (moduli.pull f x) (Q.pull f y)
  pull_id : ∀ {T} {x : moduli.Obj T} {y} (m : Match x y), HEq (pull (𝟙 T) m) m
  pull_comp : ∀ {T V W} (g : W ⟶ V) (f : V ⟶ T) {x y} (m : Match x y),
    HEq (pull g (pull f m)) (pull (g ≫ f) m)
  forward : ∀ {T} (x : moduli.Obj T), ∃ y, Nonempty (Match x y)
  backward : ∀ {T} (y : Q.Obj T), ∃ x, Nonempty (Match x y)
  Related : ∀ {T} {x x' : moduli.Obj T} {y y' : Q.Obj T},
    Match x y → Match x' y' → moduli.Hom x x' → Q.Hom y y' → Prop
  liftE : ∀ {T} {x x' : moduli.Obj T} {y y'} (m : Match x y) (n : Match x' y')
    (a : moduli.Hom x x'), ∃! b, Related m n a b
  liftQ : ∀ {T} {x x' : moduli.Obj T} {y y'} (m : Match x y) (n : Match x' y')
    (b : Q.Hom y y'), ∃! a, Related m n a b
  refl : ∀ {T} {x : moduli.Obj T} {y} (m : Match x y),
    Related m m (moduli.id x) (Q.id y)
  comp : ∀ {T} {x x' x'' : moduli.Obj T} {y y' y''}
    {m : Match x y} {n : Match x' y'} {o : Match x'' y''} {a b c d},
    Related m n a b → Related n o c d → Related m o (moduli.comp a c) (Q.comp b d)
  res : ∀ {T V} (f : V ⟶ T) {x x' : moduli.Obj T} {y y'}
    {m : Match x y} {n : Match x' y'} {a b},
    Related m n a b → Related (pull f m) (pull f n) (moduli.res f a) (Q.res f b)

def cubicObject {T : Over base.{u}} {p : T ⟶ U} {C : StandardCharts T.left 2}
    (D : PointedCubic p C) (s : IsSmoothRelativeCurve D.curve.hom)
    (r : IsProper D.curve.hom)
    (g : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ T.left),
      ConnectedSpace ((baseChange b).obj D.curve).left ∧ genus (structureMap D.curve b) = 1) :
    Object T :=
  ⟨T, ⟨D.curve.left, D.curve.hom, s, r, g, D.origin.left, Over.w D.origin⟩, 𝟙 T⟩

/-- Normalize the correspondence on the universal short equation. -/
def Normalized (F : Comparison.{u}) : Prop :=
  ∃ (C : StandardCharts U.left 2) (D : PointedCubic (𝟙 U) C) , ∃ s r g,
    Nonempty (F.Match (cubicObject D s r g) (Stacks.trivialAtlas G U))

end GeoVolumeTwo.MOD08

namespace Specs.GeoVolumeTwo.MOD08
open _root_.GeoVolumeTwo.MOD08
def presentation : Prop :=
  DES03.conclusion G.{u} U ∧ moduli.{u}.Fppf ∧ ∃ F : Comparison.{u}, Normalized F
end Specs.GeoVolumeTwo.MOD08
