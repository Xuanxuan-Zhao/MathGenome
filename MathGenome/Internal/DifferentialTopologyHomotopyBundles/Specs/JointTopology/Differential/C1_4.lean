import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFamily

namespace JointTopology.Contracts
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.PartitionData Set Filter Topology
universe u v

/-- TOP02-1.4. F represents the family on the open ball. The auxiliary lift g
agrees there. Full ambient derivatives are compared in every chart, including
their restrictions along every linear parametrization of the boundary tangent. -/
def compactParametersType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N), CompactSpace M → IsBoundaryless T →
    ∀ (f : M → N) (hf : IsSmooth S T f) (C U : Set M), IsClosed C → IsOpen U → C ⊆ U →
    ∃ d : ℕ, 0 < d ∧ ∃ r : ℝ, 0 < r ∧
    ∃ ρ : M → ℝ, ScalarSmooth S.smoothStructure.val ρ ∧ (∀ x, ρ x ∈ Icc (0:ℝ) 1) ∧
      (∀ x, ρ x = 0 → x ∈ U) ∧
    ∃ F : EuclideanSpace ℝ (Fin d) × M → N,
      (∀ x, F (0,x) = f x) ∧
      (∀ z : EuclideanSpace ℝ (Fin d) × M, z.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r →
        ContinuousAt F z ∧
        ∀ c ∈ S.smoothStructure.val, ∀ e ∈ T.smoothStructure.val,
          z.2 ∈ c.source → F z ∈ e.source →
          JointExtension (fun w => (w.1,(c w.2).val)) (fun w => (e (F w)).val) z) ∧
      (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, ∀ x, 0 < ρ x →
        ∃ e ∈ T.smoothStructure.val, F (p,x) ∈ e.source ∧
          Function.Surjective (fderiv ℝ (fun t => (e (F (t,x))).val) p)) ∧
      (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, ∀ x, ρ x = 0 →
        F (p,x) = f x ∧
        ∀ c ∈ S.smoothStructure.val, ∀ e ∈ T.smoothStructure.val,
          x ∈ c.source → f x ∈ e.source →
          ∃ G H, ChartExtension c e (fun y => F (p,y)) x G ∧ ChartExtension c e f x H ∧
            fderiv ℝ G (c x).val = fderiv ℝ H (c x).val ∧
            (x ∈ boundary S → ∀ L : Euclidean (m-1) →L[ℝ] Euclidean m,
              (fderiv ℝ G (c x).val).comp L = (fderiv ℝ H (c x).val).comp L)) ∧
      (∃ V : Set M, IsOpen V ∧ C ⊆ V ∧ ∀ x ∈ V, ρ x = 0 ∧
        ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, F (p,x) = f x ∧
          ∀ t : unitInterval, t.val • p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ∧
            F (t.val • p,x) = f x) ∧
      ∃ g : EuclideanSpace ℝ (Fin d) → SmoothMaps S T,
        (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, ∀ x, (g p).val x = F (p,x)) ∧
        Tendsto g (𝓝 0) (@nhds _ (smoothTopology S T) ⟨f,hf⟩) ∧
        ∀ W ∈ @nhds _ (smoothTopology S T) (show SmoothMaps S T from ⟨f,hf⟩),
          ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), ∀ t : unitInterval,
            t.val • p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ∧ g (t.val • p) ∈ W

end JointTopology.Contracts
