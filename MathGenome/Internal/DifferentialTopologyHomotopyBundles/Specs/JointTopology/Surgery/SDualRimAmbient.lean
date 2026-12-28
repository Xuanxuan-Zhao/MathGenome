import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimSmoothing

namespace JointTopology.RelativeTrace.Graph.Strip
open HandleData SurgeryData Set SmoothManifolds SmoothManifolds.ModelData
universe u

def ambientMotionType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {R : Replacement a M}
    (B : Sharp.Motion R),
    (∀ x, matchesAt (charts M.smooth) (charts M.smooth) (B.path 1) x) →
    ∃ (ρ : ℝ) (f : ℝ → M.X → M.X), 0 < ρ ∧ ρ < R.width ∧
      (∀ t : ℝ, t ≤ 0 → ∀ x, f t x = x) ∧
      (∀ t : ℝ, 1 ≤ t → ∀ x, f t x = B.path 1 x) ∧
      (∀ t x, x ∉ R.seam '' {p | |p.2.val| ≤ ρ} → f t x = B.path (firstTime t) x) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ p : Edge k q R.width, |p.2.val| ≤ ρ → Model R f t p

end JointTopology.RelativeTrace.Graph.Strip
