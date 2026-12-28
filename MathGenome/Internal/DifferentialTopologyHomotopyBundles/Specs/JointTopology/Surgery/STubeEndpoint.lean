import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STubeVector
namespace JointTopology.TubeEndpoint
open TubeVector
open SmoothManifolds ModelData AtlasData MapData TubeData FiniteRegularityData
  FrameData PartitionData Set Filter
open scoped Topology
noncomputable section
universe u v w z t k l
variable {n m : ℕ} {a b : ModelKind} {A : Type u} {M : Type v}
  [TopologicalSpace A] [TopologicalSpace M] {S : Manifold n a A} {T : Manifold m b M}
  {i : A → M} {J : Type k}


variable {P : TubeProblem.{u,v,w,z,t,k} S T i J}
  (D : ∀ s, Patch P s) (ρ : A → A → ℝ) (O : Set (A × M))

def Good : Prop :=
    IsSmoothPartition S.smoothStructure.val ρ ∧
    (∀ s, tsupport (ρ s) ⊆ i ⁻¹' (D s).W) ∧ IsOpen O ∧
    (∀ q, (q,i q) ∈ O) ∧
    (∀ q x, (q,x) ∈ O → ∀ s, q ∈ tsupport (ρ s) → x ∈ (D s).W) ∧
    let V := field D ρ
    (∀ q x, (q,x) ∈ O → ∀ e d, AtChart T (i q) e → AtChart T x d →
      SmoothMatrix S T (V e d) q x ∧ V e d q x 0 = 0 ∧
      (∀ e' d', AtChart T (i q) e' → AtChart T x d' → ∀ v,
        V e' d' q x (chartDerivative e e' id (i q) v) =
          chartDerivative d d' id x (V e d q x v)) ∧
      (∀ c, AtChart S q c → ∀ u, V e d q x (chartDerivative c e i q u) = 0) ∧
      (∀ v, Kills P.H x d (V e d q x v)) ∧
      ∀ j, (∀ s, 0 < ρ s q → ((D s).W ∩ P.C j).Nonempty) →
        ∀ v, Kills (P.constraint j) x d (V e d q x v)) ∧
    ∀ q c e, AtChart S q c → AtChart T (i q) e → ∀ v,
      V e e q (i q) v - v ∈ LinearMap.range (chartDerivative c e i q).toLinearMap
def Path (e : ModelChart m b M) (q : A) (v : Euclidean m) (γ : ℝ → M) : Prop :=
  γ 0 = i q ∧ ContinuousOn γ (Icc 0 1) ∧
  ∀ r ∈ Icc (0 : ℝ) 1, (q,γ r) ∈ O ∧
    ∀ d, AtChart T (γ r) d →
      HasDerivWithinAt (fun s => (d (γ s)).val)
        (field D ρ e d q (γ r) v) (Icc 0 1) r

def Preserved (H : LocalMap.{v,l} T) (x y : M) : Prop :=
  ∃ (hx : x ∈ H.domain) (hy : y ∈ H.domain), H.map ⟨x,hx⟩ = H.map ⟨y,hy⟩

/-- Inverse in normal coordinates, using a fixed linear complement of di. -/
def SliceInverse (L : Euclidean n →L[ℝ] Euclidean m)
    (F : Euclidean n × Euclidean m → Euclidean m)
    (p : Euclidean n) (y : Euclidean m) : Prop :=
  ∃ K : Submodule ℝ (Euclidean m), IsCompl (LinearMap.range L.toLinearMap) K ∧
    ∃ g : Euclidean m → Euclidean n × K, (∀ᶠ x in 𝓝 y, ContDiffAt ℝ (⊤ : ℕ∞) g x) ∧
      (∀ᶠ x in 𝓝 y, F ((g x).1,(g x).2.val) = x) ∧
      ∀ᶠ z : Euclidean n × K in 𝓝 (p,0), g (F (z.1,z.2.val)) = z

/-- Local representatives on an open cover of the zero section. Uniqueness
compares trajectories even when the other chart or representative differs. -/
def Endpoints : Prop :=
  ∀ p c e, AtChart S p c → AtChart T (i p) e →
    ∃ (U : Set (Euclidean n × Euclidean m)) (F : Euclidean n × Euclidean m → Euclidean m),
    IsOpen U ∧ ((c p).val,0) ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U ∧
    HasFDerivAt (fun v => F ((c p).val,v)) (field D ρ e e p (i p)) 0 ∧
    SliceInverse (chartDerivative c e i p) F (c p).val (e (i p)).val ∧
    ∀ q ∈ c.source, ∀ v, ((c q).val,v) ∈ U →
      i q ∈ e.source ∧ ∃ γ, Path D ρ O e q v γ ∧
      (∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ e.source ∧
        ∀ s, 0 < ρ s q → γ r ∈ (D s).W) ∧
      F ((c q).val,v) = (e (γ 1)).val ∧
      (v = 0 → γ 1 = i q) ∧ Preserved P.H (γ 1) (i q) ∧
      (∀ j, γ 1 ∈ P.C j → Preserved (P.constraint j) (γ 1) (i q)) ∧
      ∀ e', AtChart T (i q) e' → ∀ u η,
        Path D ρ O e' q (chartDerivative e e' id (i q) v + chartDerivative c e' i q u) η →
        EqOn γ η (Icc 0 1)

def endpointType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {A : Type u} {M : Type v}
    [TopologicalSpace A] [TopologicalSpace M] {S : Manifold n a A} {T : Manifold m b M}
    {i : A → M} {J : Type k} (P : TubeProblem.{u,v,w,z,t,k} S T i J),
  ∃ (D : ∀ s, Patch P s) (ρ : A → A → ℝ) (O : Set (A × M)),
    Good D ρ O ∧ Endpoints D ρ O
end
end JointTopology.TubeEndpoint
