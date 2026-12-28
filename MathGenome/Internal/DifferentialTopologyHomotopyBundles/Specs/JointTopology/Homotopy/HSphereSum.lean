import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCubeSphere

noncomputable section
namespace JointTopology.Homotopy.HSphereSum.Spec
open P202Specs.Topology Topology C1_1.Spec

/-- A word in the identity cube and its first-coordinate reversal. -/
def word {r : ℕ} {X : Type} [TopologicalSpace X] {p : X}
    (q : CubeMap (r+1) p) (signs : List Bool) : CubeMap (r+1) p :=
  signs.foldr (fun b a => GenLoop.transAt 0 (if b then q else GenLoop.symmAt 0 q) a)
    GenLoop.const

/-- For any identification of the boundary quotient with the based sphere,
every based map is based homotopic to a signed sum of identities. -/
def generation : Prop :=
  ∀ (r : ℕ) (p : Sphere (r+2)) (q : CubeMap (r+2) p),
    IsQuotientMap q.val →
    (∀ t, q.val t = p ↔ t ∈ CubeBoundary (r+2)) →
    (∀ s t, q.val s = q.val t → s = t ∨ q.val s = p) →
    ∀ f : PointedMap _ _ p p,
      (∃ n : ℤ, cubeClass (cubeMap f q) = cubeClass q ^ n) ∧
      ∃ (signs : List Bool) (g : PointedMap _ _ p p),
        cubeMap g q = word q signs ∧ Nonempty (f.BasedHomotopy g)

end JointTopology.Homotopy.HSphereSum.Spec
