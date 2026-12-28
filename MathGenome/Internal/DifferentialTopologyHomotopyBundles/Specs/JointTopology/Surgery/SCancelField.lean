import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelModel
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace JointTopology.CancelData
open scoped ContDiff

variable {k q : ℕ} [NeZero k] [NeZero q]

/-- Positive on the retained side of the two successive roundings. -/
def level (r : DRound.Rounding) (e e' : Width) (δ : Radius) (p : Point k q) : ℝ :=
  if Y p ≤ 3 then M r e' (H r e p) (Q δ p) else H r e p

/-- The old seam is retained on the outer sheet. On the inner side even
points of the exposed flat face satisfy the label estimate. -/
def FieldStatement : Prop :=
  ∀ {k q : ℕ} [NeZero k] [NeZero q] (r : DRound.Rounding) (e e' : Width)
    (δ : Radius), e'.val < δ.val ^ 2 →
    ∀ lam : ℝ, 20 / δ.val ^ 2 ≤ lam →
    ContDiff ℝ ∞ (V (k := k) (q := q) lam) ∧
    ContDiff ℝ ∞ (level (k := k) (q := q) r e e' δ) ∧
    ∀ p : Point k q,
      (p ∈ secondRegion r e e' δ ↔ 0 ≤ level r e e' δ p) ∧
      (0 ≤ p.2.1 → 1 ≤ (V lam p).2.1) ∧
      (p ∈ frontier (secondRegion r e e' δ) → level r e e' δ p = 0) ∧
      (level r e e' δ p = 0 →
        (Y p ≤ 3 → δ.val ≤ ‖p.2.2‖) ∧
        fderiv ℝ (level r e e' δ) p (V lam p) < 0)

end JointTopology.CancelData
