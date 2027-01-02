import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleReverseForwardChart

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
open JointTopology HandleData Set Topology SmoothManifolds.CornerData

def wallHalfTests {X : Type} [TopologicalSpace X] {d k q : ℕ}
    (W : CornerManifold (d+1) X) (f : ShellDomain k q → X)
    (K H : Set (ShellDomain k q)) : Prop :=
  ∀ p : H, p.val ∈ K →
    matchesAt (ambient (fun u : H => u.val.val)) (tests (cornerAtlas W))
      (f ∘ Subtype.val) p

def wall_smoothingSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {d k q : ℕ},
    0 < k → 0 < q → k + q = d + 1 →
    ∀ (W : CornerManifold (d+1) X) (f : ShellDomain k q → X), IsEmbedding f →
    ∀ K : Set (ShellDomain k q), IsCompact K →
    K ⊆ {z | ‖z.val.1‖ = 1/2 ∧ ‖z.val.2‖ < 1} →
    (∀ z ∉ K, matchesAt (shellPlots k q) (tests (cornerAtlas W)) f z) →
    wallHalfTests W f K {z | ‖z.val.1‖ ≤ 1/2} →
    wallHalfTests W f K {z | 1/2 ≤ ‖z.val.1‖} →
    ∃ e : ShellDomain k q ≃ₜ ShellDomain k q,
      (∀ z, 3/4 ≤ ‖z.val.1‖ ∨ 1 ≤ ‖z.val.2‖ → e z = z) ∧
      ∀ z, matchesAt (shellPlots k q) (tests (cornerAtlas W)) (f ∘ e) z

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
