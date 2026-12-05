import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothPartitions

/-! The closed-set and compact-set cutoff assertions of GEO-06 C01.06. -/
namespace Specs.Geo06.SmoothCutoffs

open Set
open _root_.SmoothManifolds.ModelData (sectionSupport)
open Specs.Geo06.SmoothAtlases (MixedSmoothManifoldValue)
open Specs.Geo06.SmoothPartitions (MixedScalarSmoothValue)

universe u

abbrev exists_smooth_cutoffType :=
  _root_.Specs.SmoothManifolds.Localization.Partitions.exists_smooth_cutoffType.{u}

abbrev exists_compactly_supported_smooth_cutoffType :=
  _root_.Specs.SmoothManifolds.Localization.Partitions.exists_compactly_supported_smooth_cutoffType.{u}

/-- A cutoff in the given atlas of Euclidean and half-space charts. -/
def IsMixedCutoff {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : MixedSmoothManifoldValue n M) (A U : Set M) (χ : M → ℝ) : Prop :=
  MixedScalarSmoothValue S.smoothStructure.val χ ∧
    (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
    (∃ V : Set M, IsOpen V ∧ A ⊆ V ∧ EqOn χ (fun _ => 1) V) ∧
    sectionSupport χ ⊆ U

def exists_mixed_smooth_cutoffType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : MixedSmoothManifoldValue n M) (A U : Set M),
    IsClosed A → IsOpen U → A ⊆ U → ∃ χ : M → ℝ, IsMixedCutoff S A U χ

def exists_mixed_compactly_supported_smooth_cutoffType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : MixedSmoothManifoldValue n M) (A U : Set M),
    IsCompact A → IsOpen U → A ⊆ U →
    ∃ χ : M → ℝ, IsMixedCutoff S A U χ ∧ IsCompact (sectionSupport χ)

end Specs.Geo06.SmoothCutoffs
