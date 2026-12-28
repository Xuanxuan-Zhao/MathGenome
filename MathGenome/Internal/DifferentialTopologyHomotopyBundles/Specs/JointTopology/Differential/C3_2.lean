import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DRound
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace JointTopology.Corners
open HandleData
open scoped ContDiff
universe u

def original (convex : Bool) (r : ℝ) : Set Plane :=
  if convex then {p | p ∈ square r ∧ 0 ≤ p.1 ∧ 0 ≤ p.2} else angle r

def rounded (g : ℝ → ℝ) (r : ℝ) : Set Plane :=
  {p | p ∈ square r ∧ g (p.1 - p.2) ≤ p.1 + p.2}

/-- In the common coordinates the smooth boundary is the graph q = g(w)
in the open square. The defining function q - g(w) is positive inside.
The construction works uniformly over any seam. -/
def ProductRounding : Prop :=
  ∀ (convex : Bool) (r s : ℝ), 0 < s → s < r →
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ p, p ∉ square s → (p ∈ original convex r ↔ p ∈ rounded g r)) ∧
      (∃ h : original convex r ≃ₜ rounded g r,
        (∀ p, p.val ∉ square s → (h p).val = p.val) ∧
        ∀ (Z : Type u) [TopologicalSpace Z],
          ∃ H : (Z × original convex r) ≃ₜ (Z × rounded g r),
            ∀ z p, H (z,p) = (z,h p)) ∧
      (convex = true →
        rounded g r ⊆ original convex r ∧
        ∀ u v du dv : ℝ, 0 < du → 0 < dv →
          ∃ d : ℝ, 0 < d ∧ HasDerivAt
            (fun t : ℝ => (u + t * du) + (v + t * dv) -
              g ((u + t * du) - (v + t * dv))) d 0)

end JointTopology.Corners
