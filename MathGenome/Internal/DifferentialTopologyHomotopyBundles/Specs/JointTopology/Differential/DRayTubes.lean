import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DRays

namespace JointTopology.RayTubes
open SmoothManifolds Set Filter Topology
open scoped ContDiff
universe u
noncomputable section

abbrev Transverse (m : ℕ) := EuclideanSpace ℝ (Fin (m - 1))
abbrev Cylinder (m : ℕ) := Transverse m × ℝ

variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]

/-- Smooth coordinates in both directions. Along the axis the normal
trivialization is given by the transverse coordinate differentials,
which kill exactly the longitudinal line. -/
def SmoothChart (S : Manifold m a M) (e : OpenPartialHomeomorph (Cylinder m) M) : Prop :=
  ∀ x ∈ e.source, ∀ c ∈ S.smoothStructure.val, e x ∈ c.source →
    ContDiffAt ℝ ∞ (fun y => (c (e y)).val) x ∧
    ∃ g : ModelData.Euclidean m → Cylinder m,
      ContDiffAt ℝ ∞ g (c (e x)).val ∧
      (fun y => g (c y).val) =ᶠ[𝓝 (e x)] e.symm

/-- Radii are normalized by smooth fiber scaling. Restrict to the
open unit disk for the working chart. -/
structure Family (S : Manifold m a M) (P Q : Set M) (h : M → ℝ) where
  ray : P → ℝ → M
  regular : Rays.RegularFamily S ray
  start : ∀ p, ray p 0 = p.val
  proper : ∀ p K, IsCompact K → IsCompact (Ici (-1 : ℝ) ∩ ray p ⁻¹' K)
  chart : P → OpenPartialHomeomorph (Cylinder m) M
  smooth : ∀ p, SmoothChart S (chart p)
  double : ∀ p, Metric.closedBall 0 2 ×ˢ Ioi (-1 : ℝ) ⊆ (chart p).source
  axis : ∀ p s, -1 < s → chart p (0,s) = ray p s
  separate : Pairwise (fun p q => Disjoint (chart p).target (chart q).target)
  avoids : ∀ p, Disjoint (chart p).target Q
  oscillation : ∀ p x, x ∈ (chart p).source → |h (chart p x) - h (ray p x.2)| < 1
  finite : LocallyFinite (fun p => (chart p).target)
  escape : ∀ p b, ∃ T : ℝ, ∀ x ∈ (chart p).source, T ≤ x.2 → b < h (chart p x)
  closedStrip : ∀ p t, -1 < t →
    IsClosed (chart p '' (Metric.closedBall 0 2 ×ˢ Ici t))

def tubesType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M), IsBoundaryless S → 2 ≤ m → ¬ IsCompact (univ : Set M) →
    ∀ P Q : Set M, Disjoint P Q → IsClosed (P ∪ Q) → IsDiscrete (P ∪ Q) →
    ∀ h : M → ℝ, Continuous h → (∀ b, IsCompact (MorseData.sublevel h b)) →
    Nonempty (Family S P Q h)

end
end JointTopology.RayTubes
