import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimSmoothing

namespace JointTopology.RelativeTrace.Graph.Strip
open HandleData SurgeryData Set
universe u

def transferMotionType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {R : Replacement a M}
    (B : Sharp.Motion R)
    (hf : ∀ x, matchesAt (charts M.smooth) (charts M.smooth) (B.path 1) x)
    (ρ : ℝ) (f : ℝ → M.X → M.X) (hp : 0 < ρ) (hr : ρ < R.width)
    (start : ∀ t ≤ 0, ∀ x, f t x = x)
    (finish : ∀ t ≥ 1, ∀ x, f t x = B.path 1 x)
    (outside : ∀ t x, x ∉ R.seam '' {p | |p.2.val| ≤ ρ} → f t x = B.path (firstTime t) x)
    (inside : ∀ t ∈ Icc (0:ℝ) 1, ∀ p : Edge k q R.width, |p.2.val| ≤ ρ → Model R f t p),
    ∃ I : EndIsotopy M, ∀ x, I.path 1 x = B.path 1 x

end JointTopology.RelativeTrace.Graph.Strip
