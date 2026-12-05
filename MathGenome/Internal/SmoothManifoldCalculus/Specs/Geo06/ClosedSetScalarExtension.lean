import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothAtlases
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Localization.Extension

/-! The Euclidean-valued extension assertion of GEO-06 C01.06. -/
namespace Specs.Geo06.ClosedSetScalarExtension

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (MixedSmoothManifoldValue)
open Set

universe u

/-- Smoothness at a point for a Euclidean-valued map in the original mixed charts. -/
def MixedSmoothToEuclideanAt {n k : ℕ} {M : Type u} [TopologicalSpace M]
    (B : Set (MixedModelChartValue n M)) (g : M → Euclidean k) (x : M) : Prop :=
  ContinuousAt g x ∧ ∀ e ∈ B, x ∈ e.2.source →
    LocalCoordinateExtension (⊤ : ℕ∞) (fun y => (e.2 y).val) g x

/-- Extension from a closed subset in the uniform model presentation. -/
abbrev exists_supported_smooth_extensionType :=
  _root_.Specs.SmoothManifolds.Localization.Extension.exists_supported_smooth_extensionType.{u}

/-- Extension in the given mixed atlas, with support closed in the whole manifold. -/
def exists_mixed_supported_smooth_extensionType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    (S : MixedSmoothManifoldValue n M) (A U : Set M),
    IsClosed A → IsOpen U → A ⊆ U →
    ∀ f : A → Euclidean k,
      (∀ x : A, ∃ V : Set M, IsOpen V ∧ x.val ∈ V ∧
        ∃ g : M → Euclidean k,
          (∀ y ∈ V, MixedSmoothToEuclideanAt S.smoothStructure.val g y) ∧
          ∀ y : A, y.val ∈ V → g y.val = f y) →
      ∃ F : M → Euclidean k,
        (∀ x, MixedSmoothToEuclideanAt S.smoothStructure.val F x) ∧
        (∀ x : A, F x.val = f x) ∧ sectionSupport F ⊆ U

end Specs.Geo06.ClosedSetScalarExtension
