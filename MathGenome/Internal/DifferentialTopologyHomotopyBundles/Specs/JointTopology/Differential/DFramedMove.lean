import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DProductChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DWhitneyChart

noncomputable section
namespace JointTopology.FramedMove
open SmoothManifolds ModelData PairData DiskCollar DiskFill FrameBoundary Set Filter Topology RegularLevelData ProductChart
open scoped ContDiff

def twice {m : ℕ} (T : Ambient m) : Manifold (2*m) .euclidean (World m) :=
  (two_mul m).symm ▸ (show Manifold (m+m) .euclidean (World m) from T)

open DWhitneyChart.Model (ProductSpace NormalBlock times region HasMarkedSheets NoOtherBranches)

def framedType : Prop :=
  ∀ {d : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    {S : Manifold (d+1) a M} {L : Axis} {T : Ambient (d+1)},
    IsClosedManifold S → 2 ≤ d → HasStandardEuclideanChart L →
    HasStandardEuclideanChart T → ∀ {f : M → W d}, IsSmoothImmersion S T f →
    ∀ {g h : SmoothMaps L S}, IsSmoothImmersion L S g.val → IsSmoothImmersion L S h.val →
    ∀ {U : Set Plane} {ψ : Plane → W d} {A B : Plane → Columns d},
    Collar T f g h U ψ → lens ⊆ U → ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ B U →
    (∀ p ∈ U, LinearIndependent ℝ (normalMap ψ p ∘ Sum.elim (A p) (B p))) →
    along T f g alpha ψ A → along T f h beta ψ B →
    (∀ r : ℝ, r = 0 ∨ r = 1 → cornerFrames f g h ψ A B r) →
    Apart g h univ →
    ∃ (e : OpenPartialHomeomorph (ProductSpace (d+1)) (W d)) (V : Set Plane)
      (P Q : Set M) (τ : ℝ → ℝ) (C : NormalBlock (d+1) ≃L[ℝ] N d) (F : Box d → W d),
      ContDiff ℝ ∞ τ ∧ StrictMono τ ∧ (∀ x, 0 < deriv τ x) ∧
      τ (-1/2) = 0 ∧ τ (1/2) = 1 ∧
      HasMarkedSheets S (twice T) f P Q e V (height ∘ τ) (-1/2) (1/2) ∧
      NoOtherBranches f P Q e (region (height ∘ τ) (-1/2) (1/2)) ∧
      MapsTo (arc g ∘ τ) times P ∧ MapsTo (arc h ∘ τ) times Q ∧
      (∀ p ∈ V, (τ p.1,p.2) ∈ U ∧ F ((τ p.1,p.2),0) = ψ (τ p.1,p.2)) ∧
      (∀ z ∈ e.source, e z = F ((τ z.1.1,z.1.2), C z.2.1, C z.2.2)) ∧
      ∀ r : ℝ, r = 0 ∨ r = 1 → signedCorner f (arc g) (arc h) F r
end JointTopology.FramedMove
