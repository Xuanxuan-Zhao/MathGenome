import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHessian
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMapTopology

namespace JointTopology.MorseOpen
open SmoothManifolds ModelData MorseData Filter Topology Set
noncomputable section
universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]

abbrev Functions (S : Manifold n a M) := {f : M → ℝ // IsSmoothReal S f}
abbrev Cov (n : ℕ) := Euclidean n →L[ℝ] ℝ
abbrev Jet (M : Type u) (n : ℕ) := M × ℝ × Cov n × (Euclidean n →L[ℝ] Cov n)

/-- Compact-open topology on scalar two-jets, in the full ambient chart coordinates. -/
def cTwo (S : Manifold n a M) : TopologicalSpace (Functions S) :=
  TopologicalSpace.generateFrom {B |
    ∃ c ∈ S.smoothStructure.val, ∃ K : Set M, IsCompact K ∧ K ⊆ c.source ∧
    ∃ V : Set (Jet M n), IsOpen V ∧
      B = {f | ∀ x ∈ K, ∃ g, IsChartExtension S f.val x c g ∧
        (x, f.val x, fderiv ℝ g (c x).val, chartHessian g (c x).val) ∈ V}}

def finiteType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M) (f : M → ℝ), IsMorse S f → {x | IsCritical S f x}.Finite

def openType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M),
    @IsOpen _ (cTwo S) {f | IsMorse S f.val ∧ ∀ x, IsCritical S f.val x → x ∉ boundary S}

/-- Includes chart operator norms and continuous metric norms expressed locally.
The same positive bound works for all sufficiently close functions. -/
def lowerType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M) (f : Functions S) (U : Set M), IsOpen U →
    {x | IsCritical S f.val x} ⊆ U →
    ∀ N : ModelChart n a M → M → Cov n → ℝ,
    (∀ c ∈ S.smoothStructure.val, ∀ x ∈ c.source, ∀ l : Cov n,
      ContinuousAt (fun z : M × Cov n => N c z.1 z.2) (x,l) ∧ (l ≠ 0 → 0 < N c x l)) →
    letI := cTwo S
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ h in 𝓝 f, ∀ x ∉ U, ∃ c g,
      IsChartExtension S h.val x c g ∧ ε ≤ N c x (fderiv ℝ g (c x).val) ∧
      ¬ IsCritical S h.val x
end
end JointTopology.MorseOpen
