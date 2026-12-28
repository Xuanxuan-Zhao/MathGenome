import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCoordinates

namespace JointTopology.Contracts
open SmoothManifolds SmoothManifolds.ModelData
universe u

/-- TOP02-1.3. The total function represents its restriction to the open
ball times N. The partial derivative is measured in a target chart. -/
def spanningShiftsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {N : Type u} [TopologicalSpace N]
    (S : Manifold n a N), IsBoundaryless S → ∀ K : Set N, IsCompact K →
    ∃ d : ℕ, 0 < d ∧ ∃ r : ℝ, 0 < r ∧
    ∃ F : EuclideanSpace ℝ (Fin d) × N → N,
      (∀ y, F (0,y) = y) ∧
      ∀ z : EuclideanSpace ℝ (Fin d) × N, z.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r →
        ContinuousAt F z ∧
        (∀ c ∈ S.smoothStructure.val, ∀ b ∈ S.smoothStructure.val,
          z.2 ∈ c.source → F z ∈ b.source →
          JointExtension (fun w => (w.1, (c w.2).val)) (fun w => (b (F w)).val) z) ∧
        (z.2 ∈ K → ∃ b ∈ S.smoothStructure.val, F z ∈ b.source ∧
          Function.Surjective (fderiv ℝ (fun t => (b (F (t,z.2))).val) z.1))

end JointTopology.Contracts
