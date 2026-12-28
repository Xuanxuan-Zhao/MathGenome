import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STube
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Partition

namespace JointTopology.ShrinkContracts
open SmoothManifolds ModelData BundleData BundleMetricData PartitionData Bundle TubeData Filter
open scoped Topology
universe u v w z l

def frames : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {A : Type u} [TopologicalSpace A]
    {S : Manifold n a A} {ι : Type w} {E : A → Type z}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (g : SmoothFiberMetric B) (i : ι),
    ∃ e : Fin r → ∀ x, E x,
      (∀ j, SmoothOnBase S (fun x => (B.trivialization i ⟨x,e j x⟩).2) (B.baseSet i)) ∧
      ∀ x ∈ B.baseSet i, (∃ b : Module.Basis (Fin r) ℝ (E x), ∀ j, b j = e j x) ∧
        ∀ j k, g.form x (e j x) (e k x) = if j = k then 1 else 0

def shrink : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {A : Type u} [TopologicalSpace A]
    {S : Manifold n a A} {ι : Type w} {E : A → Type z}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (g : SmoothFiberMetric B)
    (U : Set (TotalSpace (Euclidean r) E)), IsOpen U → (∀ x, ⟨x,0⟩ ∈ U) →
    ∃ s : A → ℝ, ScalarSmooth S.smoothStructure.val s ∧ (∀ x, 0 < s x) ∧
      IsOpen (disk g s) ∧ disk g s ⊆ U

def compact : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {A : Type u} [TopologicalSpace A]
    {S : Manifold n a A} {ι : Type w} {E : A → Type z}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (g : SmoothFiberMetric B)
    (K : Set A), IsCompact K → ∀ U : Set (TotalSpace (Euclidean r) E),
    IsOpen U → (∀ x ∈ K, ⟨x,0⟩ ∈ U) →
    ∃ d : ℝ, 0 < d ∧ ∀ c : ℝ, 0 ≤ c → c ≤ d →
      IsCompact {p : TotalSpace (Euclidean r) E | p.proj ∈ K ∧ normSq g p ≤ c^2} ∧
      {p : TotalSpace (Euclidean r) E | p.proj ∈ K ∧ normSq g p ≤ c^2} ⊆ U

def convergence : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {A : Type u} [TopologicalSpace A]
    {S : Manifold n a A} {ι : Type w} {E : A → Type z}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (g : SmoothFiberMetric B)
    {α : Type l} (f : Filter α) (p : α → TotalSpace (Euclidean r) E) (x : A),
    Tendsto p f (𝓝 ⟨x,0⟩) ↔ Tendsto (fun j => (p j).proj) f (𝓝 x) ∧
      Tendsto (fun j => normSq g (p j)) f (𝓝 0)

def tubeShrink : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {A : Type u} [TopologicalSpace A]
    {S : Manifold n a A} {ι : Type w} {E : A → Type z}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {g : SmoothFiberMetric B}
    {m : ℕ} {b : ModelKind} {M : Type v} [TopologicalSpace M]
    {T : Manifold m b M} {i : A → M} (t : Tube S T i g)
    (V : Set M), IsOpen V → Set.range i ⊆ V →
    ∃ q : Tube S T i g, ScalarSmooth S.smoothStructure.val q.radius ∧
      q.domain ⊆ V ∧ q.domain ⊆ t.domain ∧
      ∀ (y : q.domain) (h : y.val ∈ t.domain),
        (q.chart.symm y).val = (t.chart.symm ⟨y.val,h⟩).val

def tubeCompact : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {A : Type u} [TopologicalSpace A]
    {S : Manifold n a A} {ι : Type w} {E : A → Type z}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {g : SmoothFiberMetric B}
    {m : ℕ} {b : ModelKind} {M : Type v} [TopologicalSpace M]
    {T : Manifold m b M} {i : A → M} (t : Tube S T i g)
    (K : Set A), IsCompact K →
    ∃ d : ℝ, 0 < d ∧ ∀ c : ℝ, 0 ≤ c → c ≤ d →
      {p : TotalSpace (Euclidean r) E | p.proj ∈ K ∧ normSq g p ≤ c^2} ⊆ disk g t.radius ∧
      IsCompact (Subtype.val '' {y : t.domain | t.pi y ∈ K ∧ t.rho y ≤ c^2})

end JointTopology.ShrinkContracts
