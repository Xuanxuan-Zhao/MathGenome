import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STubeProblem
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAffineLift
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.Frames

namespace JointTopology.TubeVector
open SmoothManifolds ModelData AtlasData MapData TubeData FiniteRegularityData
  FrameData PartitionData Set Filter
open scoped Topology
noncomputable section
universe u v w z t k l
variable {n m : ℕ} {a b : ModelKind} {A : Type u} {M : Type v}
  [TopologicalSpace A] [TopologicalSpace M] {S : Manifold n a A} {T : Manifold m b M}
  {i : A → M} {J : Type k}

abbrev Op (m : ℕ) := Euclidean m →L[ℝ] Euclidean m
abbrev AtChart (T : Manifold m b M) (x : M) (e : ModelChart m b M) :=
  e ∈ T.smoothStructure.val ∧ x ∈ e.source

/-- Test the differential using any smooth representative at x. -/
def Kills (H : LocalMap.{v,l} T) (x : M) (d : ModelChart m b M) (v : Euclidean m) :=
  x ∈ H.domain ∧ ∀ h : M → H.Target,
    ManifoldContDiffAt ⊤ T.smoothStructure.val H.manifold.smoothStructure.val h x →
    (∀ q : H.domain, h q.val = H.map q) →
    ∀ r, AtChart H.manifold (h x) r → chartDerivative d r h x v = 0

variable (P : TubeProblem.{u,v,w,z,t,k} S T i J)

/-- Straight coordinates are G after e. The horizontal projection π is
linear and onto. K takes ambient representatives to vertical coefficients. -/
structure Patch (s : A) where
  F : LocalMap.{v,z} T
  along : SubmersiveAlong S i s F
  factors : FactorsThrough P.H F
  W : Set M
  opened : IsOpen W
  center : i s ∈ W
  inside : W ⊆ F.domain
  active : ∀ j, (W ∩ P.C j).Nonempty → i s ∈ P.C j ∧ FactorsThrough (P.constraint j) F
  e : ModelChart m b M
  he : ∀ x ∈ W, AtChart T x e
  r : ModelChart F.dim F.kind F.Target
  hr : ∀ x : W, AtChart F.manifold (F.map ⟨x.val, inside x.property⟩) r
  G : Euclidean m → Euclidean m
  U : Set (Euclidean m)
  openU : IsOpen U
  memU : ∀ x ∈ W, (e x).val ∈ U
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) G U
  inj : InjOn G U
  regular : ∀ y ∈ U, (fderiv ℝ G y).IsInvertible
  π : Euclidean m →L[ℝ] Euclidean F.dim
  onto : Function.Surjective π
  straight : ∀ x : W, π (G (e x.val).val) = (r (F.map ⟨x.val, inside x.property⟩)).val
  c : ModelChart n a A
  hc : ∀ q, i q ∈ W → AtChart S q c
  K : A → Op m
  smoothK : ∀ q, i q ∈ W → VectorSmoothAt S.smoothStructure.val K q
  vertical : ∀ q, i q ∈ W → ∀ v, π (K q v) = 0
  descends : ∀ q, i q ∈ W → ∀ u, K q (chartDerivative c e i q u) = 0
  lifts : ∀ q, i q ∈ W → ∀ v,
    (fderiv ℝ G (e (i q)).val).inverse (K q v) - v ∈
      LinearMap.range (chartDerivative c e i q).toLinearMap

variable {P} {s : A}

def Patch.term (D : Patch P s) (e d : ModelChart m b M) (q : A) (x : M) : Op m :=
  (chartDerivative D.e d id x).comp (((fderiv ℝ D.G (D.e x).val).inverse).comp
    ((D.K q).comp (chartDerivative e D.e id (i q))))

def field (D : ∀ s, Patch P s) (ρ : A → A → ℝ)
    (e d : ModelChart m b M) (q : A) (x : M) : Op m :=
  ∑ᶠ s, ρ s q • (D s).term e d q x

/-- Smooth operator in base and evaluation coordinates. The vector
parameter enters by linear evaluation on a representative modulo di. -/
def SmoothMatrix (S : Manifold n a A) (T : Manifold m b M)
    (V : A → M → Op m) (q : A) (x : M) : Prop :=
  ∀ c d, AtChart S q c → AtChart T x d →
    ∃ U : Set (Euclidean n × Euclidean m), IsOpen U ∧ ((c q).val,(d x).val) ∈ U ∧
    ∃ L : Euclidean n × Euclidean m → Op m, ContDiffOn ℝ (⊤ : ℕ∞) L U ∧
      ∀ᶠ y : A × M in 𝓝 (q,x), L ((c y.1).val,(d y.2).val) = V y.1 y.2

def vectorType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {A : Type u} {M : Type v}
    [TopologicalSpace A] [TopologicalSpace M] {S : Manifold n a A} {T : Manifold m b M}
    {i : A → M} {J : Type k} (P : TubeProblem.{u,v,w,z,t,k} S T i J),
  ∃ (D : ∀ s, Patch P s) (ρ : A → A → ℝ) (O : Set (A × M)),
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
end
end JointTopology.TubeVector
