import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DNormalFrameSign

namespace JointTopology.NormalFrame
open SmoothManifolds BundleData BundleOperationsData SectionData Filter Topology
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

def trackOrderType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold (m+m) .euclidean N} {f : M → N},
    2 ≤ m → IsClosedManifold S → IsSmoothImmersion S T f →
    ∀ (B : NormalBundle S T f) (e : TangentIndex T), e.val.source = Set.univ →
    ∀ (o : DetData.SmoothOrientation T) (H : ℝ → ∀ x, BundleDefs.NormalFiber B x),
    letI := (normal B).topology
    Cylinder (normal B).bundle H →
    ∀ z : ℝ × M, z.1 ∈ Set.Icc (0 : ℝ) 1 → H z.1 z.2 = 0 →
    (∀ (c : TangentIndex S) (i : M), z.2 ∈ c.val.source → z.2 ∈ domain B i →
      ∀ F : ℝ × Euclidean m → Euclidean ((m+m)-m),
      ContDiffAt ℝ (⊤ : ℕ∞) F (z.1,(c.val z.2).val) →
      ((fun y : ℝ × M => F (y.1,(c.val y.2).val)) =ᶠ[𝓝 z]
        (fun y => ((normal B).bundle.trivialization i ⟨y.2,H y.1 y.2⟩).2)) →
      ∀ l : ℝ × Euclidean m →L[ℝ] ℝ,
      Function.Bijective (l.prod (fderiv ℝ F (z.1,(c.val z.2).val))) →
      let u := fun y : ℝ × M => l (y.1,(c.val y.2).val)
      PositiveAt B o H z u ∨ PositiveAt B o H z (-u)) ∧
    (∀ u, PositiveAt B o H z u →
      ∀ᶠ (y : ℝ × M) in 𝓝 z, y.1 ∈ Set.Icc (0 : ℝ) 1 → H y.1 y.2 = 0 → PositiveAt B o H y u) ∧
    (∀ u v, PositiveAt B o H z u → PositiveAt B o H z v →
      ∀ᶠ (y : ℝ × M) in 𝓝 z, y.1 ∈ Set.Icc (0 : ℝ) 1 → H y.1 y.2 = 0 →
        (u z < u y ↔ v z < v y) ∧ (u y < u z ↔ v y < v z))
end JointTopology.NormalFrame
