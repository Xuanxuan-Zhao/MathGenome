import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMorseOpen

namespace JointTopology.CriticalTracks
open SmoothManifolds MorseData MorseOpen Filter Topology Set
open scoped ContDiff
universe u

def tracksType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M), IsBoundaryless S →
    ∀ f : Functions S, IsMorse S f.val →
    InjOn f.val {x | IsCritical S f.val x} →
    let I := {x : M // IsCritical S f.val x}
    ∀ W : I → Set M, (∀ i, W i ∈ 𝓝 i.val) →
    letI := cTwo S
    ∃ (U : I → Set M) (δ : ℝ), 0 < δ ∧
      (∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ U i ⊆ W i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      ∀ᶠ g in 𝓝 f, ∃ p : I → ℝ → M, (∀ i, p i 0 = i.val) ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          let h := fun x => f.val x + s * (g.val x - f.val x)
          (∀ i, p i s ∈ U i ∧ ContinuousAt (p i) s ∧
            (∃ c ∈ S.smoothStructure.val, p i s ∈ c.source ∧
              ContDiffAt ℝ ∞ (fun t => (c (p i t)).val) s ∧
              MapsTo (p i) (Ioo (-1 : ℝ) 2) c.source ∧
              ContDiffOn ℝ ∞ (fun t => (c (p i t)).val) (Ioo (-1 : ℝ) 2)) ∧
            IsNondegenerateCritical S h (p i s) ∧
            ∀ x ∈ U i, IsCritical S h x ↔ x = p i s) ∧
          (∀ x, IsCritical S h x → ∃ i, x = p i s) ∧
          Pairwise (fun i j => δ ≤ dist (h (p i s)) (h (p j s)))

end JointTopology.CriticalTracks
