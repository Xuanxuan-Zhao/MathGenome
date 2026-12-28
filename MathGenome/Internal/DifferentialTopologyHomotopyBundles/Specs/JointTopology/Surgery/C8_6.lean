import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_5

namespace JointTopology.Whitney
open SmoothManifolds
open SmoothManifolds.ModelData SmoothManifolds.FiniteRegularityData
open Filter Topology
universe u v

/-- A realization of the slice tangent planes in ambient coordinates.
The two derivatives are those of the successive inclusions. -/
def regularSliceType : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold n k M} {T : Manifold m l N}
    (A : Stratum S) (P : Stratum T) (r : A.carrier → P.carrier),
    IsSmooth A.smooth P.smooth r → MapClassData.IsSubmersion A.smooth P.smooth r →
    ∀ y, ∃ R : Manifold (A.dim - P.dim) .euclidean (r ⁻¹' {y}),
      IsSmoothEmbedding R A.smooth Subtype.val ∧ IsBoundaryless R ∧
      ∀ (p : r ⁻¹' {y}) (c : ModelChart n k M), c ∈ S.smoothStructure.val →
        p.val.val ∈ c.source →
        ∀ e ∈ R.smoothStructure.val, p ∈ e.source →
          (LinearMap.range (chartDerivative e c (fun z => z.val.val) p).toLinearMap).map
            (WithLp.linearEquiv 2 ℝ (Euclidean n)).symm.toLinearMap =
          fiberPlane c A P r p.val

/-- Both Whitney tests in ambient charts. The slice sequences have the
induced topology and their tangent planes are identified in regularSliceType. -/
def regularFibersType : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold n k M} {T : Manifold m l N}
    (A B : Stratum S) (P : Stratum T) (g : M → N)
    (r : A.carrier → P.carrier) (s : B.carrier → P.carrier),
    IsBoundaryless S → IsSmooth S T g →
    (∀ x, (r x).val = g x.val) → (∀ x, (s x).val = g x.val) →
    IsSmooth A.smooth P.smooth r → IsSmooth B.smooth P.smooth s →
    MapClassData.IsSubmersion A.smooth P.smooth r →
    MapClassData.IsSubmersion B.smooth P.smooth s →
    ∀ (a : A.carrier) (c : ModelChart n k M),
    c ∈ S.smoothStructure.val → a.val ∈ c.source →
    (ConditionA c A B a → ConditionAf c A B P P r s a) ∧
    (ConditionB c A B a → ∀ y, r a = y →
      a.val ∈ closure (Subtype.val '' (s ⁻¹' {y})) →
      ∀ (b : ℕ → B.carrier) (K : Plane n), (∀ i, s (b i) = y) →
      Tendsto (fun i => (b i).val) atTop (𝓝 a.val) →
      PlaneLimit (fun i => fiberPlane c B P s (b i)) K →
      fiberPlane c A P r a ≤ K ∧
      ∀ (p : ℕ → A.carrier), (∀ i, r (p i) = y) →
        Tendsto (fun i => (p i).val) atTop (𝓝 a.val) →
        ∀ L : Plane n, PlaneLimit (fun i => secant c (p i).val (b i).val) L → L ≤ K)

end JointTopology.Whitney
