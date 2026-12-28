import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STubeEndpoint

namespace JointTopology.TubeAssembly
open SmoothManifolds ModelData BundleData BundleMetricData Bundle TubeData TubeEndpoint
universe u v w z t k

def solution {n m : ℕ} {a b : ModelKind} {A : Type u} {M : Type v}
    [TopologicalSpace A] [TopologicalSpace M] {S : Manifold n a A} {T : Manifold m b M}
    {i : A → M} {J : Type k} (P : TubeProblem.{u,v,w,z,t,k} S T i J) : Prop :=
  ∃ (ι : Type u) (E : A → Type) (_ : ∀ x, AddCommGroup (E x))
    (_ : ∀ x, Module ℝ (E x)) (_ : TopologicalSpace (TotalSpace (Euclidean (m-n)) E))
    (B : SmoothVectorBundle S (m-n) ι E) (g : SmoothFiberMetric B) (q : Tube S T i g),
    ∀ y : q.domain, Preserved P.H y.val (i (q.pi y)) ∧
      ∀ j, y.val ∈ P.C j → Preserved (P.constraint j) y.val (i (q.pi y))

def assemblyType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {A : Type u} {M : Type v}
    [TopologicalSpace A] [TopologicalSpace M] {S : Manifold n a A} {T : Manifold m b M}
    {i : A → M} {J : Type k} (P : TubeProblem.{u,v,w,z,t,k} S T i J), solution P

end JointTopology.TubeAssembly
