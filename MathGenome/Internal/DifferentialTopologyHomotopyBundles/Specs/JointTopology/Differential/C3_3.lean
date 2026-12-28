import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHessian

namespace JointTopology.LocalMorseContracts
open SmoothManifolds ModelData MorseData Set
open scoped ContDiff
universe u

def hessian : Prop :=
  HessianContracts.chartExists.{u} ∧ HessianContracts.change.{u} ∧
  HessianContracts.symmetric.{u} ∧ HessianContracts.intrinsic.{u} ∧ HessianContracts.isolated.{u}

/-- In an atlas chart, change coordinates on an open subset of its ambient
target by a smooth diffeomorphism to an open set of negative-positive pairs. -/
def normalForm : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M),
    IsNondegenerateCritical S f p → p ∉ boundary S →
    ∃ (k l : ℕ), HasIndex S f p k ∧ k + l = n ∧
    ∃ c ∈ S.smoothStructure.val, p ∈ c.source ∧
    ∃ (X : Set (Euclidean n)) (Y : Set (Euclidean k × Euclidean l))
      (φ : Euclidean n → Euclidean k × Euclidean l)
      (ψ : Euclidean k × Euclidean l → Euclidean n),
      IsOpen X ∧ IsOpen Y ∧ (c p).val ∈ X ∧ X ⊆ Subtype.val '' c.target ∧
      MapsTo φ X Y ∧ MapsTo ψ Y X ∧ LeftInvOn ψ φ X ∧ RightInvOn ψ φ Y ∧
      ContDiffOn ℝ ∞ φ X ∧ ContDiffOn ℝ ∞ ψ Y ∧ φ (c p).val = 0 ∧
      ∀ q ∈ c.source, (c q).val ∈ X →
        f q = f p + quadraticModel (φ (c q).val).1 (φ (c q).val).2

end JointTopology.LocalMorseContracts
