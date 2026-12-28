import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

namespace JointTopology.SphereInfinity
open Metric
open scoped Manifold ContDiff InnerProductSpace
noncomputable section

abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev S (m : ℕ) := sphere (0 : V (m+1)) 1

/-- The normalized stereographic parametrization from p, with equatorial frame L. -/
def Parametrizes {m : ℕ} (p : S m) (L : V m →ₗᵢ[ℝ] V (m+1))
    (c : OpenPartialHomeomorph (S m) (V m)) : Prop :=
  c.source = {p}ᶜ ∧ c.target = Set.univ ∧
  c ∈ IsManifold.maximalAtlas (𝓡 m) ∞ (S m) ∧
  ∀ w : V m, (c.symm w : V (m+1)) =
    (‖w‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • L w + (‖w‖ ^ 2 - 1) • p.val)

/-- The standard sphere realizes the smooth compactification via two charts
in its maximal smooth atlas. The homeomorphism includes the topology at infinity. -/
def compactificationStatement : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ p : S m,
  ∃ (e : OnePoint (V m) ≃ₜ S m) (c d : OpenPartialHomeomorph (S m) (V m))
    (L : V m →ₗᵢ[ℝ] V (m+1)),
    (∀ w, ⟪p.val, L w⟫_ℝ = 0) ∧ Parametrizes p L c ∧ Parametrizes (-p) L d ∧
    e OnePoint.infty = p ∧ (∀ w : V m, e ↑w = c.symm w) ∧
    e ↑(0 : V m) = -p ∧ d p = 0 ∧
    ∀ w : V m, w ≠ 0 → d (e ↑w) = (‖w‖ ^ 2)⁻¹ • w

end
end JointTopology.SphereInfinity
