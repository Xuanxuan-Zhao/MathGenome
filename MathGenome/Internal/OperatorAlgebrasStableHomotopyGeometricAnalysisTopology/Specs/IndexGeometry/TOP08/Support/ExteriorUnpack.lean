import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticTrace

namespace Specs.IndexGeometry.TOP08.ExteriorUnpack
open JointTopology HandleData SurgeryData _root_.SmoothManifolds Set Topology

def extendType : Prop :=
  ∀ {d k q : ℕ} {A B N : HandleData.Closed.{0} d}
    {D : Cobordism A N} {E : Cobordism A B} {y : Framing A k q} {b : ℝ}
    (G : QuadraticData.Gluing y b D) (f : D.W.X ≃ₜ E.W.X)
    {r : ℝ}, 0 < r → r < G.width →
    ∀ a : E.W.X → ((ℝ × (V k × V q)) × ℝ),
    (∀ m (s : Set (ModelData.Euclidean m)) (p : s → E.W.X) (t : s),
      charts E.W.smooth s p t → ambient a s p t) →
    (∀ z, (a (f z)).1.1 = (G.height z + 1)/2) →
    (∀ p : QuadraticData.Side k q G.width, |p.2.2.val| ≤ r →
      0 ≤ p.2.2.val ∨ p.2.1.val = -1 →
      a (f (G.seam p)) = (((p.2.1.val + 1)/2, QuadraticData.dirs p.1), p.2.2.val)) →
    ∃ g : E.W.X → D.W.X, (∀ p, g (f (G.outside p)) = G.outside p) ∧
      ∀ x ∈ range G.inside ∩ range G.outside,
        (∀ᶠ z in 𝓝 (f x), ContinuousAt g z) ∧
        (∀ m (s : Set (ModelData.Euclidean m)) (p : s → E.W.X) (t : s),
          p t = f x → charts E.W.smooth s p t → charts D.W.smooth s (g ∘ p) t) ∧
        ∀ᶠ z in 𝓝 x, G.height (g (f z)) = G.height z ∧
          (G.height z = -1 → g (f z) = z)

end Specs.IndexGeometry.TOP08.ExteriorUnpack
