import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace JointTopology.CollarComparison
open SmoothManifolds HandleData SmoothManifolds.ModelData Set
universe u v

/-- TOP-02-02, collar comparison, lines 4835–4846. X parametrizes the common
open boundary patch, continued across any rim in product coordinates. The
compact face K may also be the whole base. U can exclude prescribed collars.
The same real height is used on both sides. -/
def compareType : Prop :=
  ∀ {n : ℕ} {X : Type u} [TopologicalSpace X] {a : ModelKind}
    {S : Manifold n a X} {W : Body.{v} (n+1)} {i : X → W.X}
    (c d : Collar S W i) (K : Set X), IsCompact K →
    ∀ U : Set W.X, IsOpen U → i '' K ⊆ U →
    ∃ (F : W.X → W.X) (r : ℝ), IsDiffeomorphism W.smooth W.smooth F ∧
      closure {y | F y ≠ y} ⊆ U ∧ EqOn F id (i '' K) ∧
      0 < r ∧ r ≤ c.width ∧ r ≤ d.width ∧
      ∀ x ∈ K, ∀ s : Ico (0 : ℝ) c.width, ∀ t : Ico (0 : ℝ) d.width,
        s.val = t.val → s.val < r → F (c.j (x,s)) = d.j (x,t)

end JointTopology.CollarComparison
