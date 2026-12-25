import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Euclidean.Projection

namespace JointGeometry.GramMargin

/-- Full entry coordinates for the blocks, including both off-diagonal entries.
The Euclidean inner product therefore sums the Frobenius inner products of the blocks. -/
abbrev Coordinates {B : Type*} (n : B → Type*) :=
  EuclideanSpace ℝ (Σ b : B, n b × n b)

/-- Read one matrix from the tuple of entries. -/
def block {B : Type*} {n : B → Type*} (q : Coordinates n) (b : B) :
    Matrix (n b) (n b) ℝ := fun i j => q ⟨b, (i, j)⟩

/-- The Euclidean norm of all entries in a single block. -/
noncomputable def frobeniusNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (fun ij : ι × ι => A ij.1 ij.2) : EuclideanSpace ℝ (ι × ι))‖

open Matrix

/-- Projection preserves the strict feasibility margin, with blockwise estimates.
An affine subspace suffices for the metric argument, so the input is allowed real entries
and the defining equations need no rationality hypothesis here. -/
def projectionMarginType : Prop :=
  ∀ {B : Type} [Fintype B] {n : B → Type} [∀ b, Fintype (n b)]
    [∀ b, DecidableEq (n b)] (L : AffineSubspace ℝ (Coordinates n)),
    (∀ q ∈ L, ∀ b, (block q b).IsHermitian) →
    ∀ (qStar y : Coordinates n) (hqStar : qStar ∈ L) (η : ℝ),
      0 < η →
      (∀ b, ∃ h : (block qStar b).IsHermitian, ∀ i, η ≤ h.eigenvalues i) →
      ‖y - qStar‖ < η →
      letI : Nonempty L := ⟨⟨qStar, hqStar⟩⟩
      let q : Coordinates n := EuclideanGeometry.orthogonalProjection L y
      q ∈ L ∧ ‖q - qStar‖ ≤ ‖y - qStar‖ ∧
        ∀ b, (block q b).PosDef ∧
          frobeniusNorm (block q b - block qStar b) ≤ ‖q - qStar‖ ∧
          ∀ x : EuclideanSpace ℝ (n b), ‖x‖ = 1 →
            |x.ofLp ⬝ᵥ ((block q b - block qStar b) *ᵥ x.ofLp)| ≤
              frobeniusNorm (block q b - block qStar b) ∧
            η - ‖y - qStar‖ ≤ x.ofLp ⬝ᵥ (block q b *ᵥ x.ofLp)

end JointGeometry.GramMargin
