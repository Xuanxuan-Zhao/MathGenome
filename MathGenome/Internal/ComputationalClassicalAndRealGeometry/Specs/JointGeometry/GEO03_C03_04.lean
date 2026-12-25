import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_04_Infinity
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

namespace JointGeometry.AffineClassificationSpec

open QuadricsSpec InertiaSpec Matrix SignType

variable {ι : Type*} [Fintype ι]

/-- The quadratic part of the affine polynomial. -/
noncomputable def quadraticPart (q : AffineQuadric ι) : QuadraticForm ℝ (ι → ℝ) := by
  classical
  exact
    q.A.toQuadraticForm'

/-- Whether the linear coefficient has nonzero restriction to the kernel. -/
def HasNullLinearTerm (q : AffineQuadric ι) : Prop :=
  ∃ v : ι → ℝ, q.A *ᵥ v = 0 ∧ q.b ⬝ᵥ v ≠ 0

/-- The sign of a critical value, when critical points exist. -/
def CriticalSign (q : AffineQuadric ι) (s : SignType) : Prop :=
  ∃ x, IsCritical q x ∧ sign (affineEval q x) = s

noncomputable def signedSquares {p m z : ℕ} (y : Coordinates p m z) : ℝ :=
  (∑ i, y.1 i ^ 2) - ∑ i, y.2.1 i ^ 2

/-- The noncentral case has one linear coordinate in the null block. -/
def parabolicNormalForm : Prop :=
  ∀ {ι : Type*} [Fintype ι] (q : AffineQuadric ι) {p m z : ℕ},
    HasIndices (quadraticPart q) p m z → HasNullLinearTerm q →
    ∃ (hz : 0 < z) (L : Coordinates p m z ≃ₗ[ℝ] (ι → ℝ)) (a : ι → ℝ),
      ∀ y, affineEval q (L y + a) = signedSquares y + y.2.2 ⟨0, hz⟩

/-- The central case has one constant from the sign of the common critical value. -/
def centralNormalForm : Prop :=
  ∀ {ι : Type*} [Fintype ι] (q : AffineQuadric ι) {p m z : ℕ},
    HasIndices (quadraticPart q) p m z → ¬ HasNullLinearTerm q →
    ∃ (a : ι → ℝ) (L : Coordinates p m z ≃ₗ[ℝ] (ι → ℝ)) (μ : ℝ),
      IsCritical q a ∧ (∀ x, IsCritical q x → affineEval q x = affineEval q a) ∧ 0 < μ ∧
      ∀ y, μ * affineEval q (L y + a) =
        signedSquares y + (sign (affineEval q a) : ℝ)

def classification : Prop :=
  ∀ {ι : Type*} [Fintype ι] (q r : AffineQuadric ι) {p m z p' m' z' : ℕ},
    HasIndices (quadraticPart q) p m z → HasIndices (quadraticPart r) p' m' z' →
    (ScaledAffineEquivalent q r ↔
      z = z' ∧
      ((p = p' ∧ m = m' ∧
          ((HasNullLinearTerm q ∧ HasNullLinearTerm r) ∨
            ∃ s : SignType, CriticalSign q s ∧ CriticalSign r s)) ∨
       (p = m' ∧ m = p' ∧
          ((HasNullLinearTerm q ∧ HasNullLinearTerm r) ∨
            ∃ s : SignType, CriticalSign q s ∧ CriticalSign r (-s)))))

/-- The common homogeneous evaluation in time-first coordinates. -/
noncomputable def homogeneousValue (q : AffineQuadric ι) (v : ℝ × (ι → ℝ)) : ℝ :=
  homogeneousEval (QuadricClassificationSpec.homogenize q) (Sum.elim v.2 fun _ => v.1)

/-- Equivalence of degree-two homogenizations by a projectivity fixing infinity.
The scalar relation includes the zero polynomial. -/
def projectiveInterpretation : Prop :=
  ∀ {ι : Type*} [Fintype ι] (q r : AffineQuadric ι),
    ScaledAffineEquivalent q r ↔
      ∃ (e : (ℝ × (ι → ℝ)) ≃ₗ[ℝ] (ℝ × (ι → ℝ))) (μ : ℝ), μ ≠ 0 ∧
        (∀ p, ProjectiveSpec.projectivity e p ∈ ProjectiveSpec.pointSet RightChartSpec.infinity ↔
          p ∈ ProjectiveSpec.pointSet RightChartSpec.infinity) ∧
        ∀ v, homogeneousValue r v = μ * homogeneousValue q (e v)

def emptyLociExample : Prop :=
  ∃ q r : AffineQuadric (Fin 2),
    (∀ x, affineEval q x = x 0 ^ 2 + 2 * x 1 ^ 2 + 1 ∧ affineEval r x = 1) ∧
    (∀ x, affineEval q x ≠ 0 ∧ affineEval r x ≠ 0) ∧
    q.A.rank = 2 ∧ r.A.rank = 0 ∧ ¬ ScaledAffineEquivalent q r

end JointGeometry.AffineClassificationSpec
