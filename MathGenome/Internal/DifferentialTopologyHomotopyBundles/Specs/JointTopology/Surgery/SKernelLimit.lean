import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SPlanes

namespace JointTopology.Whitney.KernelContracts
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.FiniteRegularityData
open Filter Topology
universe u v

def flattenTargetType : Prop :=
  ∀ {m : ℕ} {l : ModelKind} {N : Type v} [TopologicalSpace N]
    {T : Manifold m l N} (P : Stratum T) (p : P.carrier)
    (e : ModelChart P.dim P.kind P.carrier) (d : ModelChart m l N),
    e ∈ P.smooth.smoothStructure.val → d ∈ T.smoothStructure.val →
    p ∈ e.source → p.val ∈ d.source →
    MapData.LocalCoordinateExtension ⊤ (fun x : P.carrier => (d x.val).val)
      (fun x => (e x).val) p

def kernelLimitType : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold n k M} {T : Manifold m l N}
    (A B : Stratum S) (P : Stratum T) (g : M → N)
    (r : A.carrier → P.carrier) (s : B.carrier → P.carrier),
    IsSmooth S T g → (∀ x, (r x).val = g x.val) → (∀ x, (s x).val = g x.val) →
    IsSmooth A.smooth P.smooth r → IsSmooth B.smooth P.smooth s →
    MapClassData.IsSubmersion A.smooth P.smooth r →
    MapClassData.IsSubmersion B.smooth P.smooth s →
    ∀ (a : A.carrier) (c : ModelChart n k M) (d : ModelChart m l N),
    c ∈ S.smoothStructure.val → d ∈ T.smoothStructure.val →
    a.val ∈ c.source → g a.val ∈ d.source → ConditionA c A B a →
    ∀ (b : ℕ → B.carrier) (τ K : Plane n), TangentLimit c B a.val b τ →
    PlaneLimit (fun i => fiberPlane c B P s (b i)) K →
    K = τ ⊓ LinearMap.ker ((chartDerivative c d g a.val).toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Euclidean n)).toLinearMap) ∧
    fiberPlane c A P r a ≤ K

def fiberChartType : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold n k M} {T : Manifold m l N}
    (A B : Stratum S) (P Q : Stratum T)
    (r : A.carrier → P.carrier) (s : B.carrier → Q.carrier)
    (a : A.carrier) (c d : ModelChart n k M),
    c ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
    a.val ∈ c.source → a.val ∈ d.source →
    (ConditionAf c A B P Q r s a ↔ ConditionAf d A B P Q r s a)

end JointTopology.Whitney.KernelContracts
