import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitData
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Dimension

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open LinearAlgebraicGroups
open GeoVolumeTwo GeoVolumeTwo.GIT

universe u
namespace Specs.GeoVolumeTwo.GitOrbits

/-- The orbit in the entire base changed scheme, including its nonclosed points. -/
def locallyClosed : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (G : Grp (SchemeOver k))
    (X : SchemeOver k) [ModObj G.X X], smoothAffineGroup G →
    LocallyOfFiniteType X.hom → QuasiCompact X.hom →
    ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] (x : FieldPoint X K),
      IsLocallyClosed (orbit G.X x)

/-- The additive formula avoids truncated subtraction. -/
def orbitDimension : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (G : Grp (SchemeOver k))
    (X : SchemeOver k) [ModObj G.X X], smoothAffineGroup G →
    LocallyOfFiniteType X.hom → QuasiCompact X.hom →
    ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] (x : FieldPoint X K),
      topologicalKrullDim (orbit G.X x) + schemeDimension (stabilizer G.X x).left =
        schemeDimension G.X.left

def boundaryDimension : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (G : Grp (SchemeOver k))
    (X : SchemeOver k) [ModObj G.X X], smoothAffineGroup G →
    LocallyOfFiniteType X.hom → QuasiCompact X.hom →
    ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] (x y : FieldPoint X K),
      let T : SchemeOver k := Over.mk (fieldSpecMap k K)
      ∀ t : T.left, (lift (𝟙 T) y).left t ∈ closure (orbit G.X x) \ orbit G.X x →
        topologicalKrullDim (orbit G.X y) < topologicalKrullDim (orbit G.X x)

/-- One closed subset on X tests the geometric stabilizers over every extension. -/
def stabilizerLocus : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (G : Grp (SchemeOver k))
    (X : SchemeOver k) [ModObj G.X X], smoothAffineGroup G →
    LocallyOfFiniteType X.hom → QuasiCompact X.hom →
    ∃ Z : Set X.left, IsClosed Z ∧
      ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] (x : FieldPoint X K)
        (t : (Spec (CommRingCat.of K)).carrier),
        x.left t ∈ Z ↔ 0 < schemeDimension (stabilizer G.X x).left

end Specs.GeoVolumeTwo.GitOrbits
