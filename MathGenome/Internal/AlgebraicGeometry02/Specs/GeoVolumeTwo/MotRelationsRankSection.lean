import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpaces
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
namespace GeoVolumeTwo.MotRelationsRankUnion
open Mot SSet
variable {P : Type u} [PartialOrder P]

/-- A strict inverse system and chosen (not necessarily compatible) vertices. -/
structure System (P : Type u) [PartialOrder P] where
  D : P → SSet.{u}
  res : ∀ {i j : P}, i ≤ j → (D j ⟶ D i)
  one : ∀ i, res (le_refl i) = 𝟙 _
  comp : ∀ {i j k} (a : i ≤ j) (b : j ≤ k), res b ≫ res a = res (a.trans b)
  v : ∀ i, Vertex (D i)

def Expected.extendProjected : Prop :=
  ∀ {P : Type u} [PartialOrder P] (F : System P) (S : (nerve P).Subcomplex)
    {E : SSet.{u}} (p : ∀ i, F.D i ⟶ E)
    (_ : ∀ {i j} (h : i ≤ j), F.res h ≫ p i = p j)
    (_ : ∀ i, (F.D i).Quasicategory)
    (a : ∀ {m} (z : (S : SSet).obj m) (i : P), i ≤ z.val.obj 0 → (F.D i).obj m)
    (_ : ∀ {m l} (φ : m ⟶ l) (z : (S : SSet).obj m) i h h',
      (F.D i).map φ (a z i h) = a ((S : SSet).map φ z) i h')
    (_ : ∀ {m} (z : (S : SSet).obj m) {i j} (h : i ≤ j) (k : j ≤ z.val.obj 0),
      (F.res h).app _ (a z j k) = a z i (h.trans k))
    (_ : ∀ z : Vertex (S : SSet), a z _ le_rfl = F.v (z.val.obj 0))
    (_ : ∀ n (x : (nerve P).nonDegenerate (n+1)), x.val ∉ S.obj _ →
      ∀ y, Contractible (mappingSpace (F.v (x.val.obj 0)) y)),
    ∃ w : nerve P ⟶ E, ∀ {m} (z : (S : SSet).obj m) i h,
      w.app _ z.val = (p i).app _ (a z i h)

end GeoVolumeTwo.MotRelationsRankUnion
