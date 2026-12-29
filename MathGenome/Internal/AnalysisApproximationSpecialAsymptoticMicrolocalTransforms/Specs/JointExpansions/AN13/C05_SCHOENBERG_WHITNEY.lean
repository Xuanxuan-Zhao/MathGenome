import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SplineBlocks
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace JointExpansions.AN13.KnotData
open Set

def interpolationMatrix (d : KnotData) (x : Fin d.n → ℝ) : Matrix (Fin d.n) (Fin d.n) ℝ :=
  Matrix.of fun j i => bspline d.knots d.p i.val (x j)

def schoenbergWhitneySpec : Prop :=
  ∀ (d : KnotData) (x : Fin d.n → ℝ), StrictMono x → (∀ i, x i ∈ Icc d.a d.b) →
    ((d.interpolationMatrix x).det ≠ 0 ↔ ∀ i, 0 < bspline d.knots d.p i.val (x i)) ∧
    ((∀ i, x i ∉ d.knots) →
      ((d.interpolationMatrix x).det ≠ 0 ↔
        ∀ i, d.supportLeft i < x i ∧ x i < d.supportRight i))

end JointExpansions.AN13.KnotData
