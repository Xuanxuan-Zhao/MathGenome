import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCollapseSmooth
import Mathlib.Topology.UnitInterval

open SmoothManifolds ModelData AtlasData BundleData BundleOperationsData Set Filter Topology
open JointTopology StableNormalDefs Framed SphereInfinity Collapse
open scoped Manifold ContDiff
namespace Specs.JointTopology

def framedCollapse : Prop := collapseSmooth

/-- All slices have the prescribed formula, including both ends of any
continuous path of admissible radii. -/
def varyingRadius : Prop :=
  ∀ {m n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    {B : Manifold m .euclidean X} {T : Manifold n .euclidean (Euclidean n)}
    (std : T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart n})
    {i : X → Euclidean n} (hi : IsSmoothEmbedding B T i)
    (N : EuclideanNormal std hi) (D : TrivialBundle B (n-m)) (φ : Framing N D),
    0 < n-m → ∀ F R, Tube N φ F R →
    ∀ (p : S n) (q : S (n-m)) {L : V n →ₗᵢ[ℝ] V (n+1)}
      {K : V (n-m) →ₗᵢ[ℝ] V (n-m+1)} {c d e},
      Parametrizes p L c → Parametrizes q K d → Parametrizes (-q) K e →
      ∀ δ : unitInterval → ℝ, Continuous δ → (∀ t, δ t ∈ Ioo 0 R) →
      ∃ H : unitInterval → S n → S (n-m), Continuous (Function.uncurry H) ∧
        ∀ t, H t p = q ∧ Formula (fun z => F (z.1,δ t • z.2)) c d q (H t)

def changeRadius : Prop :=
  ∀ {m n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    {B : Manifold m .euclidean X} {T : Manifold n .euclidean (Euclidean n)}
    (std : T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart n})
    {i : X → Euclidean n} (hi : IsSmoothEmbedding B T i)
    (N : EuclideanNormal std hi) (D : TrivialBundle B (n-m)) (φ : Framing N D),
    0 < n-m → ∀ F R, Tube N φ F R →
    ∀ (p : S n) (q : S (n-m)) {L : V n →ₗᵢ[ℝ] V (n+1)}
      {K : V (n-m) →ₗᵢ[ℝ] V (n-m+1)} {c d e},
      Parametrizes p L c → Parametrizes q K d → Parametrizes (-q) K e →
      ∀ r s : ℝ, r ∈ Ioo 0 R → s ∈ Ioo 0 R →
      ∀ f g : S n → S (n-m), Formula (fun z => F (z.1,r • z.2)) c d q f →
        Formula (fun z => F (z.1,s • z.2)) c d q g →
        ∃ H : unitInterval → S n → S (n-m), Continuous (Function.uncurry H) ∧
          H 0 = f ∧ H 1 = g ∧ ∀ t, H t p = q

/-- Transport acts on the entire parametrized tube, so the same normal
coordinates are used throughout. Only continuity and bijectivity of the
ambient maps are needed. -/
def transportedCollapse : Prop :=
  ∀ {n k : ℕ} {X : Type} {p : S n} {L : V n →ₗᵢ[ℝ] V (n+1)} {c},
    Parametrizes p L c →
    ∀ (F : X × Euclidean k → Euclidean n) d (q : S k) (f : S n → S k),
    Formula F c d q f → Continuous f →
    ∀ Φ : unitInterval → Euclidean n ≃ Euclidean n,
    (∀ x, Φ 0 x = x) → Continuous (fun z : unitInterval × Euclidean n => Φ z.1 z.2) →
    (∃ C, IsCompact C ∧ ∀ t x, x ∉ C → Φ t x = x) →
    ∃ (G : unitInterval → S n → S n) (H : unitInterval → S n → S k),
      Continuous (Function.uncurry G) ∧ Continuous (Function.uncurry H) ∧ H 0 = f ∧
      (∀ g, Formula (Φ 1 ∘ F) c d q g → H 1 = g) ∧
      ∀ t, G t p = p ∧ (∀ x, G t (point c x) = point c ((Φ t).symm x)) ∧
        H t = f ∘ G t ∧ H t p = q ∧ Formula (Φ t ∘ F) c d q (H t)

end Specs.JointTopology
