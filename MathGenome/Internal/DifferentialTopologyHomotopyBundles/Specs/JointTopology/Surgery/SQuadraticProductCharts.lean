import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticTrace

namespace JointTopology.QuadraticProduct
open SmoothManifolds ModelData HandleData QuadraticData Set Topology Filter
universe u v

def chartType : Prop :=
  ∀ {d : ℕ} (L : Closed.{u} d) {Y : Type u} [TopologicalSpace Y]
    {Z : Type v} [TopologicalSpace Z] (P : Plots Y) (H : Y → ℝ),
    (∀ {k : ℕ} {s : Set (Euclidean k)} {f : s → Y} {z : s}, P s f z → ContinuousAt f z) →
    (∀ {k : ℕ} {s : Set (Euclidean k)} {f g : s → Y} {z : s},
      f =ᶠ[𝓝 z] g → (P s f z ↔ P s g z)) →
    ∀ (j : Z → L.X) (i : Z × Time → Y), IsEmbedding j → IsEmbedding i →
    (∀ p, H (i p) = p.2.val) →
    (∀ p, matchesAt (pair (fun s g x => charts L.smooth s (j ∘ g) x)
      (ambient Subtype.val)) P i p) →
    ∀ p, j p.1 ∈ interior (range j) → i p ∈ interior (range i) →
    ∃ c : ModelChart (d+1) .halfSpace Y, i p ∈ c.source ∧
      (∀ {k : ℕ} (s : Set (Euclidean k)) (f : s → Y) (z : s), f z ∈ c.source →
        (P s f z ↔ ContinuousAt f z ∧ ambient (fun y => (c y).val) s f z)) ∧
      ∀ y ∈ c.source, (H y = -1 ∨ H y = 1) ↔ (c y).val (Fin.last d) = 0

end JointTopology.QuadraticProduct
