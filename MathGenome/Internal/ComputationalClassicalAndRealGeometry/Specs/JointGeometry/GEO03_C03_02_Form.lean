import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Quadrics
import Mathlib.Analysis.Matrix.Spectrum

/-! Euclidean normal forms for the polynomial in GEO03-C03-02. -/

open Matrix WithLp
open scoped RealInnerProductSpace

namespace JointGeometry.QuadricFormSpec

variable {ι : Type*} [Fintype ι]

/-- The component of the linear coefficient in the image of the quadratic part. -/
noncomputable def rangeComponent [DecidableEq ι] (q : QuadricsSpec.AffineQuadric ι) :
    EuclideanSpace ℝ ι :=
  q.A.toEuclideanLin.range.starProjection (toLp 2 q.b)

/-- The component of the linear coefficient in the kernel of the quadratic part. -/
noncomputable def kernelComponent [DecidableEq ι] (q : QuadricsSpec.AffineQuadric ι) :
    EuclideanSpace ℝ ι :=
  q.A.toEuclideanLin.ker.starProjection (toLp 2 q.b)

/-- The change from coordinates in an orthonormal basis to standard coordinates. -/
noncomputable def axes (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.trans
    (B.repr.symm.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (ι → ℝ)))

/-- The diagonal polynomial. Zero eigenvalues contribute zero terms. -/
noncomputable def diagonalEval (eigen : ι → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ i, eigen i * (y i) ^ 2

def orthogonalDecomposition : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (q : QuadricsSpec.AffineQuadric ι),
    q.A.toEuclideanLin.ker = q.A.toEuclideanLin.rangeᗮ ∧
    rangeComponent q ∈ q.A.toEuclideanLin.range ∧
    kernelComponent q ∈ q.A.toEuclideanLin.ker ∧
    rangeComponent q + kernelComponent q = toLp 2 q.b ∧
    ∃ h ∈ q.A.toEuclideanLin.range, q.A.toEuclideanLin h = -rangeComponent q

def criticalPoints : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (q : QuadricsSpec.AffineQuadric ι)
    (h : EuclideanSpace ℝ ι), q.A.toEuclideanLin h = -rangeComponent q →
    ∀ x : EuclideanSpace ℝ ι,
      (QuadricsSpec.IsCritical q (ofLp x) ↔
        kernelComponent q = 0 ∧ x - h ∈ q.A.toEuclideanLin.ker) ∧
      (QuadricsSpec.IsCritical q (ofLp x) →
        QuadricsSpec.affineEval q (ofLp x) = QuadricsSpec.affineEval q (ofLp h))

def normalForms : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (q : QuadricsSpec.AffineQuadric ι)
    (h : EuclideanSpace ℝ ι), q.A.toEuclideanLin h = -rangeComponent q →
    ∃ (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (eigen : ι → ℝ),
      (∀ i, q.A.toEuclideanLin (B i) = eigen i • B i) ∧
      QuadricsSpec.eigenvalueMultiset q = Finset.univ.val.map eigen ∧
      QuadricsSpec.IsOrthogonal (axes B) ∧
      (kernelComponent q = 0 →
        ∀ y, QuadricsSpec.affineEval q (axes B y + ofLp h) =
          diagonalEval eigen y + QuadricsSpec.affineEval q (ofLp h)) ∧
      (kernelComponent q ≠ 0 →
        ∃ (j : ι) (a : ℝ), eigen j = 0 ∧ kernelComponent q = ‖kernelComponent q‖ • B j ∧
          ∀ y, QuadricsSpec.affineEval q (axes B y + ofLp (h + a • B j)) =
            diagonalEval eigen y + 2 * ‖kernelComponent q‖ * y j)

end JointGeometry.QuadricFormSpec
