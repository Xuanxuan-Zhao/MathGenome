import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSubbundles
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.AbstractTubular

namespace JointTopology.TubeContracts
open SmoothManifolds ModelData AtlasData BundleData BundleOperationsData AbstractTubularData
  BundleMetricData Set
attribute [local instance] normalTopology
universe u v w

/-- The vertical derivative, in a linear fiber chart and an ambient chart,
returns the given class after quotient projection. F extends the tube map
on its open domain, so its values elsewhere do not enter this derivative. -/
def NormalCompatible {m n : ℕ} {P M : Type u} [TopologicalSpace P] [TopologicalSpace M]
    {T : Manifold m .euclidean P} {S : Manifold n .euclidean M} {i : P → M}
    (N : NormalBundle T S i) (H : TubularNeighborhood N) : Prop :=
  ∃ F : NormalTotal N → M, (∀ z : H.domain, (H.homeomorph z).val = F z.val) ∧
    ∀ p, ∃ (k : P) (hp : p ∈ (normalBundle N).baseSet k)
      (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
      (hi : i p ∈ d.source) (K : Euclidean (n-m) →L[ℝ] Euclidean n),
      HasFDerivAt (fun v =>
        (d (F ⟨p, ((normalBundle N).trivialization k).symm p v⟩)).val) K 0 ∧
      ∀ v, (LinearMap.range (N.differential p)).mkQ
        ((N.ambientTangent.fiberCoordinates.equiv d hd (i p) hi).symm (K v)) =
        ((normalBundle N).trivialization k).symm p v

def tubularType : Prop :=
  ∀ {m n : ℕ} {P M : Type u} [TopologicalSpace P] [TopologicalSpace M]
    (T : Manifold m .euclidean P) (S : Manifold n .euclidean M) (i : P → M),
    IsSmoothEmbedding T S i → ∃ N : NormalBundle T S i,
      ∃ H : TubularNeighborhood N, NormalCompatible N H ∧
        Nonempty (SmoothFiberMetric (normalBundle N))

def shrinkType : Prop :=
  ∀ {m r : ℕ} {a : ModelKind} {P : Type u} [TopologicalSpace P]
    {T : Manifold m a P} {ι : Type v} {E : P → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle T r ι E) (g : SmoothFiberMetric B)
    (U : Set (Bundle.TotalSpace (Euclidean r) E)), IsOpen U → (∀ p, ⟨p,0⟩ ∈ U) →
    ∃ R : P → ℝ, Continuous R ∧ (∀ p, 0 < R p) ∧
      IsOpen {z : Bundle.TotalSpace (Euclidean r) E | g.form z.proj z.snd z.snd < R z.proj ^ 2} ∧
      (∀ p v, g.form p v v ≤ R p ^ 2 → ⟨p,v⟩ ∈ U) ∧
      ∀ K : Set P, IsCompact K → ∃ c : ℝ, 0 < c ∧
        ∃ V : Set P, IsOpen V ∧ K ⊆ V ∧ ∀ p ∈ V, c < R p

end JointTopology.TubeContracts
