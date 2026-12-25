import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ChartSmooth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LabeledUnion

namespace JointGeometry.AlgebraicModel.Specs

open _root_.Specs.JointGeometry
open JointGeometry.Smooth

universe u

/-- The smooth structure of a real affine locus is represented by graph atlases
on a finite clopen partition. The parts may have different dimensions. -/
def HasNonsingularAlgebraicModel (M : FiniteManifold.{u}) : Prop :=
    ∃ (n : ℕ) (X : Set (RealAffine.Point n)) (Z : Fin M.count → Set (RealAffine.Point n)),
      IsCompact X ∧ RealAffine.isAlgebraic X ∧ RealAffine.isNonsingular X ∧
      X = ⋃ i, Z i ∧ Pairwise (fun i j => Disjoint (Z i) (Z j)) ∧
      (∀ i, IsClopen (Subtype.val ⁻¹' Z i : Set X)) ∧
      (∀ i (x : X), x.val ∈ Z i →
        RealAffine.localDimension (RealAffine.evalPoint x) = (M.dim i : WithBot ℕ∞)) ∧
      ∃ (T : (i : Fin M.count) → Manifold (M.dim i) .euclidean (LabeledUnion.euclidean (Z i))),
        (∀ i, ChartSmooth.IsGraphSmooth (T i)) ∧
        Nonempty (M.Diffeomorph
          { count := M.count
            Piece := fun i => LabeledUnion.euclidean (Z i)
            topology := fun _ => inferInstance
            dim := M.dim
            kind := fun _ => .euclidean
            atlas := T })

/-- Every compact smooth manifold without boundary has a nonsingular real algebraic model. -/
def nonsingularAlgebraicModel : Prop :=
  ∀ (M : FiniteManifold.{u}), M.IsClosed → HasNonsingularAlgebraicModel M

end JointGeometry.AlgebraicModel.Specs
