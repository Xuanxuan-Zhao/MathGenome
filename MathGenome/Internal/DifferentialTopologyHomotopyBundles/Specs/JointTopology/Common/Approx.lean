import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth

namespace JointTopology.Contracts
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.MapData Set
universe u v

/-- Relative approximation with local extensions only of the prescribed restriction. -/
def relativeApproximationType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (A : Set M) (F : M → N) (O : Set (M × N)),
    IsBoundaryless T → IsClosed A → Continuous F →
    (∀ x ∈ A, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ g : M → N,
      ManifoldSmoothOn S.smoothStructure.val T.smoothStructure.val g U ∧ EqOn g F (A ∩ U)) →
    IsOpen O → (∀ x, (x, F x) ∈ O) →
    ∃ G : M → N, IsSmooth S T G ∧ EqOn G F A ∧
      ∃ H : unitInterval × M → N, Continuous H ∧
        (∀ x, H (0, x) = F x) ∧ (∀ x, H (1, x) = G x) ∧
        (∀ t, EqOn (fun x => H (t, x)) F A) ∧
        (∀ t x, (x, H (t, x)) ∈ O)

/-- The closed time sets can in particular be disjoint closed endpoint collars.
Only their prescribed values need agree with the constant continuations. -/
def collarApproximationType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N)
    (L R : Set unitInterval) (f g : M → N) (F : unitInterval × M → N)
    (O : Set ((unitInterval × M) × N)),
    IsBoundaryless S → IsBoundaryless T → IsClosed L → IsClosed R → Disjoint L R →
    IsSmooth S T f → IsSmooth S T g → Continuous F →
    (∀ t ∈ L, ∀ x, F (t, x) = f x) → (∀ t ∈ R, ∀ x, F (t, x) = g x) →
    IsOpen O → (∀ z, (z, F z) ∈ O) →
    let A := {z : unitInterval × M | z.1 ∈ L ∪ R}
    ∃ G : unitInterval × M → N, IsSmoothPathFamily S T G ∧ EqOn G F A ∧
      ∃ H : unitInterval × (unitInterval × M) → N, Continuous H ∧
        (∀ z, H (0, z) = F z) ∧ (∀ z, H (1, z) = G z) ∧
        (∀ t, EqOn (fun z => H (t, z)) F A) ∧
        (∀ t z, (z, H (t, z)) ∈ O)

end JointTopology.Contracts
