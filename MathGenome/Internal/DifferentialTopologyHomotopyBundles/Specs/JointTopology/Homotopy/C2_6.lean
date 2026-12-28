import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSphereSum
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HDiskClass

noncomputable section
namespace JointTopology.Homotopy.C2_6.Spec
open P202Specs.Topology C1_1.Spec HDiskClass.Spec

def presentation {n : ℕ} {p : Sphere (n+2)} (q : CubeMap (n+2) p) : Prop :=
  Topology.IsQuotientMap q.val ∧
  (∀ t, q.val t = p ↔ t ∈ CubeBoundary (n+2)) ∧
  (∀ s t, q.val s = q.val t → s = t ∨ q.val s = p)

/-- The quotient cube q represents the identity. For each based self-map,
the isomorphism evaluates its induced homology map on a generator. -/
def degree : Prop :=
  ∀ (n : ℕ) (p : Sphere (n+2)),
    (∃ q : CubeMap (n+2) p, presentation q) ∧
    ∀ q : CubeMap (n+2) p, presentation q →
      ∃ (e : (H (n+2)).obj (TopCat.of (Sphere (n+2))) ≃ₗ[ℤ] ℤ)
        (d : HPi.Spec.additivePi (n+1) _ p ≃+ ℤ),
        d (Additive.ofMul (cubeClass q)) = 1 ∧
        ∀ g : PointedMap _ _ p p,
          d (Additive.ofMul (cubeClass (cubeMap g q))) =
            e ((H (n+2)).map (TopCat.ofHom g.map) (e.symm 1))

end JointTopology.Homotopy.C2_6.Spec
