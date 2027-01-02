import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Deturck

noncomputable section
open scoped ContDiff
namespace IndexGeometry.GEO12.Deturck.OrdinaryJet
open Geometry

abbrev Data (M : Manifold) :=
  (Ix M → Ix M → ℝ) × (Ix M → Ix M → Ix M → ℝ) ×
  (Ix M → Ix M → Ix M → ℝ) × (Ix M → Ix M → Ix M → Ix M → ℝ)

def representation : Prop :=
  ∀ {M : Manifold}, Closed M →
  ∃ R : Data M → Ix M → Ix M → ℝ,
    (∀ i j, ContDiffOn ℝ ∞ (fun z => R z i j) {z | (Matrix.of z.1).PosDef}) ∧
    ∀ (g h : RiemannianMetric M) (c x : M), x ∈ (Sobolev.chart c).source →
    ∀ i j : Ix M,
      let e := coordField c
      let C := fun a b => nabla g (e a) (e b)
      let G := fun a b => component g c a b x
      let D := fun a b k => partialC c a (component g c b k) x
      let B := fun a b k (y : M) => g.g y (e k y) (nabla h (e a) (e b) y)
      let E := fun l a b k => partialC c l (B a b k) x
      let I := fun a b (y : M) => (Matrix.of (fun r s => component g c r s y))⁻¹ a b
      let A := (Matrix.of G)⁻¹
      let S := fun a b k => g.g x (e k x) (C a b x) - B a b k x
      let T := fun k => ∑ a, ∑ b, A a b * S a b k
      let U := fun l k => (∑ a, ∑ b,
        (S a b k * partialC c l (I a b) x - A a b * E l a b k)) -
        ∑ r, components c x (C l k x) r * T r
      R (G, D, (fun a b k => B a b k x), E) i j =
        2 * (∑ a, ∑ b, A a b *
          (g.g x (C i j x) (C a b x) - g.g x (C a j x) (C i b x))) +
        U i j + U j i

end IndexGeometry.GEO12.Deturck.OrdinaryJet
