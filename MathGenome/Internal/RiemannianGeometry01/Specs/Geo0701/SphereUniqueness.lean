import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.KillingHopf

set_option autoImplicit false

namespace Geo0701.Specs.SphereUniqueness

open P202.SpaceFormData P202.KillingHopfData

/-- The identity on the literal sphere is a smooth Riemannian isometry,
including preservation of length distance, for any two induced models. -/
def sphere_identity_type : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a : ℝ), 0 < a →
    ∀ {A A' : EuclideanModel (n + 1)}
      (B : SphericalModel n a A) (B' : SphericalModel n a A'),
      ∃ e : CrossIsometry B.manifold B'.manifold B.metric B'.metric,
        ∀ p, e.homeomorph p = p

end Geo0701.Specs.SphereUniqueness
