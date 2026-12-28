import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth

namespace JointTopology.Contracts
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.MapData Set
universe u

/-- TOP02-5.1. Ordered configurations are represented in the ambient finite
product with the injectivity condition. Each parameter block is an N-vector.
The case q = 1 gives the assertion for a single compact set. -/
def independentPerturbationsType : Prop :=
  ∀ {m N : ℕ} {b : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m b M), IsClosedManifold S →
    ∀ (f : M → Euclidean N),
    (∀ x, ManifoldContDiffToEuclideanAt ⊤ S.smoothStructure.val f x) →
    ∀ {q : ℕ} (r : Fin q → ℕ) (K : ∀ j, Set (Fin (r j) → M)),
    (∀ j, IsCompact (K j)) → (∀ j, ∀ x ∈ K j, Function.Injective x) →
    ∃ (d : ℕ) (F : (Fin d → Euclidean N) × M → Euclidean N),
      Continuous F ∧
      (∀ z : (Fin d → Euclidean N) × M, ∀ c ∈ S.smoothStructure.val, z.2 ∈ c.source →
        JointExtension (fun y : (Fin d → Euclidean N) × M => (y.1, (c y.2).val)) F z) ∧
      (∀ x, F (0, x) = f x) ∧
      ∀ j, ∃ U : Set (Fin (r j) → M), IsOpen U ∧ K j ⊆ U ∧
        ∀ x ∈ U, Function.Injective x ∧
          ∀ a : Fin d → Euclidean N,
            Function.Surjective (fderiv ℝ (fun p : Fin d → Euclidean N =>
              fun i => F (p, x i)) a)

end JointTopology.Contracts
