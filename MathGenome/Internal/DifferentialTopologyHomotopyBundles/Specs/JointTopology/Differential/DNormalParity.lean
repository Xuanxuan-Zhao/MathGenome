import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDifferenceZeros

namespace JointTopology.NormalParity
open SmoothManifolds ModelData DoubleData DifferenceData Filter Topology
open scoped ContDiff
universe u

/-- The tangent image of an immersed sheet in Cartesian coordinates. -/
def TangentImage {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M) (f : M → Ambient m) (P : M → Submodule ℝ (Ambient m)) : Prop :=
  ∀ x, ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧
    ∃ g : Euclidean m → Ambient m, (∀ᶠ z in 𝓝 (c x).val, ContDiffAt ℝ ∞ g z) ∧
      Function.Injective (fderiv ℝ g (c x).val) ∧
      ∀ᶠ y in 𝓝 x, g (c y).val = f y ∧ Set.range (fderiv ℝ g (c y).val) = ↑(P y)

def parityType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M) (f : M → Ambient m) (P : M → Submodule ℝ (Ambient m)),
    2 ≤ m → IsClosedManifold S → TripleFree f → TangentImage S f P →
    (∀ x y, DoublePair f x y → IsCompl (P x) (P y)) →
    let transverse := fun s : M → Ambient m =>
      ∀ x, ∃ C : Sheet S f s x, Set.range (fderiv ℝ C.g (C.c x).val) = ↑(P x)
    (∃ s, transverse s) ∧
    ∀ s, transverse s → {x | s x = 0}.Finite ∧ Even {x | s x = 0}.ncard

end JointTopology.NormalParity
