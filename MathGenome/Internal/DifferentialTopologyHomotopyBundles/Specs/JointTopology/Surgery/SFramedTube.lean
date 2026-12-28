import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SNormalSplit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Tubular
import Mathlib.Analysis.InnerProductSpace.PiL2

open SmoothManifolds ModelData AtlasData BundleData BundleOperationsData AbstractTubularData
  Set Filter Topology
open JointTopology StableNormalDefs
noncomputable section

namespace JointTopology.Framed
variable {m n k : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]

def radius (v : Euclidean k) : ℝ := ‖WithLp.toLp 2 v‖

/-- Ambient extensions in product coordinates retain all tangent directions
at a base face, a disk face and their corner. The same extension is smooth
on a whole neighborhood in the ambient product. -/
def Regular (S : Manifold m a X) (T : Manifold n .euclidean (Euclidean n))
    (F : X × Euclidean k → Euclidean n) (z : X × Euclidean k) : Prop :=
  ContinuousAt F z ∧
  ∃ c ∈ S.smoothStructure.val, z.1 ∈ c.source ∧
  ∃ d ∈ T.smoothStructure.val, F z ∈ d.source ∧
  ∃ G : Euclidean m × Euclidean k → Euclidean n,
    (∀ᶠ w in 𝓝 ((c z.1).val,z.2), ContDiffAt ℝ (⊤ : ℕ∞) G w) ∧
    Function.Bijective (fderiv ℝ G ((c z.1).val,z.2)) ∧
    ∀ᶠ y in 𝓝 z, G ((c y.1).val,y.2) = (d (F y)).val

def DiskEmbedding (S : Manifold m a X) (T : Manifold n .euclidean (Euclidean n))
    (F : X × Euclidean k → Euclidean n) (r : ℝ) : Prop :=
  IsEmbedding ({z : X × Euclidean k | radius z.2 ≤ r}.restrict F) ∧
    ∀ z, radius z.2 ≤ r → Regular S T F z

variable {S : Manifold m a X} {T : Manifold n .euclidean (Euclidean n)}
  {i : X → Euclidean n} {hi : IsSmoothEmbedding S T i}
  (N : StableNormalDefs.NormalBundle hi) {D : TrivialBundle S (n-m)}
  (φ : Framing N D)

def Vertical (F : X × Euclidean (n-m) → Euclidean n) (s : ℝ) : Prop :=
  ∀ p, ∃ (d : ModelChart n .euclidean (Euclidean n)) (hd : d ∈ T.smoothStructure.val)
    (hp : i p ∈ d.source) (K : Euclidean (n-m) →L[ℝ] Euclidean n),
    HasFDerivAt (fun v => (d (F (p,v))).val) K 0 ∧
      ∀ v, (N.differential p).range.mkQ
        ((N.ambientTangent.fiberCoordinates.equiv d hd (i p) hp).symm (K v)) =
          s • φ.val p v

def Normalized (F : X × Euclidean (n-m) → Euclidean n) (s : ℝ) : Prop :=
  0 < s ∧ (∀ p, F (p,0) = i p) ∧ Vertical N φ F s ∧ DiskEmbedding S T F 1 ∧
    ∃ b : ℝ, 1 < b ∧ DiskEmbedding S T F b

def Tube (F : X × Euclidean (n-m) → Euclidean n) (R : ℝ) : Prop :=
  0 < R ∧ (∀ p, F (p,0) = i p) ∧ Vertical N φ F 1 ∧
  (n-m = 0 → ∀ p v, v = (0 : Euclidean (n-m)) ∧ F (p,v) = i p) ∧
  ∀ δ : ℝ, 0 < δ → δ < R → DiskEmbedding S T F δ ∧
    Normalized N φ (fun z => F (z.1,δ • z.2)) δ

end JointTopology.Framed

namespace Specs.JointTopology
def framedDiskEmbedding : Prop :=
  ∀ {m n : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X] [CompactSpace X]
    {S : Manifold m a X} {T : Manifold n .euclidean (Euclidean n)}
    (std : T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart n})
    {i : X → Euclidean n} (hi : IsSmoothEmbedding S T i)
    (N : EuclideanNormal std hi) (D : TrivialBundle S (n-m)) (φ : Framing N D),
    ∃ F R, Framed.Tube N φ F R

def restrictFramedTube : Prop :=
  ∀ {m n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    {S : Manifold m .euclidean X} {T : Manifold n .euclidean (Euclidean n)}
    (std : T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart n})
    {i : X → Euclidean n} (hi : IsSmoothEmbedding S T i)
    (N : EuclideanNormal std hi) (D : TrivialBundle S (n-m)) (φ : Framing N D),
    0 < n-m → ∀ H : TubularNeighborhood N, TubeContracts.NormalCompatible N H →
    ∃ F R, Framed.Tube N φ F R ∧ ∀ z : X × Euclidean (n-m), Framed.radius z.2 < R →
      ∃ h : (⟨z.1,φ.val z.1 z.2⟩ : NormalTotal N) ∈ H.domain,
        F z = (H.homeomorph ⟨_,h⟩).val
end Specs.JointTopology
