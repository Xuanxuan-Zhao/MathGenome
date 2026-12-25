import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_02_Form

open Matrix WithLp

namespace JointGeometry.QuadricReductionSpec

open QuadricsSpec QuadricFormSpec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Euclidean length of the kernel component of the linear coefficient. -/
noncomputable def kernelNorm (q : AffineQuadric ι) : ℝ := ‖kernelComponent q‖

/-- The set of values at critical points. It encodes the optional critical value. -/
def criticalValues (q : AffineQuadric ι) : Set ℝ :=
  affineEval q '' {x | IsCritical q x}

def kernelNormType :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], AffineQuadric ι → ℝ

def criticalValuesType :=
  ∀ {ι : Type*} [Fintype ι], AffineQuadric ι → Set ℝ

def reduction : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (q : AffineQuadric ι),
    ∃ (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (eigen : ι → ℝ),
      (∀ i, q.A.toEuclideanLin (B i) = eigen i • B i) ∧
      eigenvalueMultiset q = Finset.univ.val.map eigen ∧ IsOrthogonal (axes B) ∧
      (kernelNorm q = 0 →
        ∃ t : ι → ℝ, IsCritical q t ∧ criticalValues q = {affineEval q t} ∧
          ∀ y, affineEval q (axes B y + t) = diagonalEval eigen y + affineEval q t) ∧
      (kernelNorm q ≠ 0 →
        ∃ (j : ι) (t : ι → ℝ), eigen j = 0 ∧ criticalValues q = ∅ ∧
          ∀ y, affineEval q (axes B y + t) = diagonalEval eigen y + 2 * kernelNorm q * y j)

def changeOfVariables : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (q r : AffineQuadric ι)
    (R : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (t : ι → ℝ) (μ : ℝ),
    IsOrthogonal R → μ ≠ 0 →
    (∀ y, affineEval r y = μ * affineEval q (R y + t)) →
    let M := LinearMap.toMatrix' R.toLinearMap
    r.A = μ • (Mᵀ * q.A * M) ∧
    r.b = μ • (Mᵀ *ᵥ (q.A *ᵥ t + q.b)) ∧
    r.c = μ * affineEval q t ∧
    eigenvalueMultiset r = (eigenvalueMultiset q).map (fun a => μ * a) ∧
    kernelNorm r = |μ| * kernelNorm q ∧
    criticalValues r = (fun a => μ * a) '' criticalValues q

def classification : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (q r : AffineQuadric ι),
    EuclideanEquivalent q r ↔
      eigenvalueMultiset r = eigenvalueMultiset q ∧
      kernelNorm r = kernelNorm q ∧ criticalValues r = criticalValues q

def scaledClassification : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (q r : AffineQuadric ι),
    ScaledEuclideanEquivalent q r ↔
      ∃ μ : ℝ, μ ≠ 0 ∧
        eigenvalueMultiset r = (eigenvalueMultiset q).map (fun a => μ * a) ∧
        kernelNorm r = |μ| * kernelNorm q ∧
        criticalValues r = (fun a => μ * a) '' criticalValues q

end JointGeometry.QuadricReductionSpec
