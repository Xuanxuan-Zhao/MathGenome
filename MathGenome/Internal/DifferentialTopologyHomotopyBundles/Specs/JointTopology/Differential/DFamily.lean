import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMapTopology

namespace JointTopology.FamilyContracts
open SmoothManifolds SmoothManifolds.ModelData Filter Topology
universe u v w

/-- All finite orders and the smooth topology, with either boundary model
in each factor. The lift includes smoothness of each slice. -/
def continuousSlicesType : Prop :=
  ∀ {r : ℕ} {k : ModelKind} {P : Type w} [TopologicalSpace P]
    {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (A : Manifold r k P) (S : Manifold m a M) (T : Manifold n b N)
    (F : P × M → N), IsSmoothFamily A S T F →
    ∃ f : P → SmoothMaps S T, (∀ p x, (f p).val x = F (p,x)) ∧
      ∀ l : ℕ∞, @Continuous P _ _ (mapTopology S T l) f

/-- One small parameter neighborhood works simultaneously at every time. -/
def radialSlicesType : Prop :=
  ∀ {r : ℕ} {k : ModelKind} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (R : ℝ) (hR : 0 < R) (A : Manifold r k (Metric.ball (0 : E) R))
    (S : Manifold m a M) (T : Manifold n b N)
    (F : Metric.ball (0 : E) R × M → N), IsSmoothFamily A S T F →
    ∃ f : Metric.ball (0 : E) R → SmoothMaps S T,
      (∀ p x, (f p).val x = F (p,x)) ∧
      ∀ U ∈ @nhds _ (smoothTopology S T) (f ⟨0, Metric.mem_ball_self hR⟩),
        ∀ᶠ p : E in 𝓝 0, ∀ t : unitInterval,
          ∃ h : t.val • p ∈ Metric.ball (0 : E) R, f ⟨t.val • p,h⟩ ∈ U

end JointTopology.FamilyContracts
