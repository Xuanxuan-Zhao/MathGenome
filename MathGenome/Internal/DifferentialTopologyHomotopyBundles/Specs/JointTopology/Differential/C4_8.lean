import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_6

namespace JointTopology.SurfaceGerm.Cusp.Contracts

/-- The Jacobian determinant in standard coordinates, singular locus,
discriminant, and normal forms for the polynomial cusp. -/
def discriminant : Prop :=
  let F := GraphMap model
  (∀ p : Plane, let D := fderiv ℝ F p
    (D (1,0)).1 * (D (0,1)).2 - (D (0,1)).1 * (D (1,0)).2 = p.1 + 3*p.2^2) ∧
  (∀ p : Plane, RankOne F p ↔ p.1 = -3*p.2^2) ∧
  (∀ y : ℝ, F (-3*y^2,y) = (-3*y^2,-2*y^3)) ∧
  F '' {p | RankOne F p} = Set.range (fun y : ℝ => (-3*y^2,-2*y^3)) ∧
  (∀ p : Plane, Y (Y model) p = 6*p.2) ∧
  (∀ p : Plane, RankOne F p → p ≠ 0 → Y (Y model) p ≠ 0 ∧ IsFold F p) ∧
  Y model 0 = 0 ∧ Y (Y model) 0 = 0 ∧ X (Y model) 0 = 1 ∧
  Y (Y (Y model)) 0 = 6 ∧ IsCusp F 0

end JointTopology.SurfaceGerm.Cusp.Contracts
