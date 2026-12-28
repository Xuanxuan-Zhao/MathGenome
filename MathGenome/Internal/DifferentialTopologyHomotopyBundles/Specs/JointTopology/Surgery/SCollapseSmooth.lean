import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFramedTube
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSphereInfinity

open SmoothManifolds
open ModelData AtlasData BundleData BundleOperationsData Set Filter Topology
open JointTopology StableNormalDefs Framed SphereInfinity
open scoped Manifold ContDiff

namespace JointTopology.Collapse
noncomputable section
variable {m n k : ℕ} {X : Type} [TopologicalSpace X]

def point (c : OpenPartialHomeomorph (S n) (V n)) (x : Euclidean n) : S n :=
  c.symm (WithLp.toLp 2 x)

def Formula (F : X × Euclidean k → Euclidean n)
    (c : OpenPartialHomeomorph (S n) (V n))
    (d : OpenPartialHomeomorph (S k) (V k)) (q : S k) (f : S n → S k) : Prop :=
  (∀ z, radius z.2 < 1 → f (point c (F z)) =
    point d (Real.exp (1 / (1 - radius z.2 ^ 2)) • z.2)) ∧
  ∀ y, y ∉ (point c ∘ F) '' {z | radius z.2 < 1} → f y = q

def NormalDerivative {B : Manifold m .euclidean X}
    {T : Manifold n .euclidean (Euclidean n)}
    {i : X → Euclidean n} {hi : IsSmoothEmbedding B T i}
    (N : StableNormalDefs.NormalBundle hi) {D : TrivialBundle B (n-m)}
    (φ : Framing N D) (s : ℝ)
    (c : OpenPartialHomeomorph (S n) (V n))
    (d : OpenPartialHomeomorph (S (n-m)) (V (n-m))) (f : S n → S (n-m)) : Prop :=
  0 < Real.exp 1 / s ∧ ∀ p,
    ∃ (a : ModelChart n .euclidean (Euclidean n)) (ha : a ∈ T.smoothStructure.val)
      (hp : i p ∈ a.source) (A : Euclidean n →L[ℝ] Euclidean (n-m)),
      HasFDerivAt (fun u : Euclidean n =>
        WithLp.ofLp (d (f (point c (a.symm ⟨u, by trivial⟩))))) A (a (i p)).val ∧
      ∀ (w : Euclidean n) (v : Euclidean (n-m)), (N.differential p).range.mkQ
        ((N.ambientTangent.fiberCoordinates.equiv a ha (i p) hp).symm w) = φ.val p v →
          A w = (Real.exp 1 / s) • v
end
end JointTopology.Collapse

open Collapse
namespace Specs.JointTopology
def collapseSmooth : Prop :=
  ∀ {m n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    {B : Manifold m .euclidean X} {T : Manifold n .euclidean (Euclidean n)}
    (std : T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart n})
    {i : X → Euclidean n} (hi : IsSmoothEmbedding B T i)
    (N : EuclideanNormal std hi) (D : TrivialBundle B (n-m)) (φ : Framing N D),
    0 < n-m → ∀ F s, Normalized N φ F s →
    ∀ (p : S n) (q : S (n-m)) {L : V n →ₗᵢ[ℝ] V (n+1)}
      {K : V (n-m) →ₗᵢ[ℝ] V (n-m+1)} {c d e},
      Parametrizes p L c → Parametrizes q K d → Parametrizes (-q) K e →
      ∃ f : S n → S (n-m), Formula F c d q f ∧ ContMDiff (𝓡 n) (𝓡 (n-m)) ∞ f ∧
        f p = q ∧ (∀ᶠ y in 𝓝 p, f y = q) ∧
        f ⁻¹' {-q} = range (point c ∘ i) ∧ NormalDerivative N φ s c d f
end Specs.JointTopology
