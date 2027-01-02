import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticTrace

namespace IndexGeometry.TOP08.ExteriorRankSpec
open JointTopology HandleData SurgeryData Set Topology SmoothManifolds.ModelData

def regular : Prop :=
  ∀ {d k q : ℕ} {A B N : HandleData.Closed.{0} d}
    {D : Cobordism A N} {E : Cobordism A B} {y : Framing A k q}
    {b : ℝ} (G : QuadraticData.Gluing y b D) (f : D.W.X ≃ₜ E.W.X),
    (∀ z, matchesAt (pair (fun S u t => charts A.smooth S (Subtype.val ∘ u) t)
      (ambient Subtype.val)) (charts E.W.smooth) (f ∘ G.outside) z) →
    ∀ g : E.W.X → D.W.X, (∀ p, g (f (G.outside p)) = G.outside p) →
    ∀ x ∈ range G.inside ∩ range G.outside,
    (∀ᶠ z in 𝓝 (f x), ContinuousAt g z) →
    (∀ m (s : Set (Euclidean m)) (p : s → E.W.X) (t : s), p t = f x →
      charts E.W.smooth s p t → charts D.W.smooth s (g ∘ p) t) →
    (∃ U ∈ 𝓝 (f x), InjOn g U) ∧
    ∀ᶠ z in 𝓝 (f x), ∀ m (s : Set (Euclidean m)) (p : s → E.W.X) (t : s),
      p t = z → ContinuousAt p t →
        (charts E.W.smooth s p t ↔ charts D.W.smooth s (g ∘ p) t)

end IndexGeometry.TOP08.ExteriorRankSpec
