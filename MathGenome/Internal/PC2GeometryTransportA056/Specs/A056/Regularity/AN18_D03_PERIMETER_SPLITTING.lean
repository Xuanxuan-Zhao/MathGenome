import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.ProductCompetitor
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TranslationSpine
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_MINIMIZER_BLOWUP

open MeasureTheory Set Filter Topology
namespace A056.PerimeterSplittingSpec

/-- The section is expressed in arbitrary orthonormal coordinates on the complement. -/
def split : Prop :=
  ∀ {m k : ℕ}, 1 ≤ m → ∀ {s : Set (E (m+1))},
    GloballyMinimizesPerimeter s →
    ∀ (C : Varifold (univ : Set (E (m+1))) m), C.IsUnitBoundary s → C.IsCone →
    ∀ (L : Submodule ℝ (E (m+1))) (J : E k ≃ₗᵢ[ℝ] ↥Lᗮ),
    (∀ v ∈ L, C.TranslationInvariant v) →
    ∃ t : Set (E k), GloballyMinimizesPerimeter t ∧
      characteristic s =ᵐ[volume] characteristic t ∘ BVProduct.projection L J ∧
      (IsSetCone s → IsSetCone t) ∧ BVProduct.ProductBoundary L J s t

/-- Radial translations fix every tangent, including at the origin. -/
def translations : Prop :=
  ∀ {N m : ℕ} (C T : Varifold (univ : Set (E N)) m) (y : E N),
    C.IsCone → C.IsTangentVarifold y T → ∀ a : ℝ, T.TranslationInvariant (a • y)

/-- At any boundary point, the given limit comes from a conical minimizing phase
along a subsequence of the very same radii. -/
def tangent : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ {s : Set (E (m+1))},
    GloballyMinimizesPerimeter s →
    ∀ (C T : Varifold (univ : Set (E (m+1))) m), C.IsUnitBoundary s →
    ∀ y ∈ C.M, ∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i),
    Tendsto r atTop (𝓝 0) → C.RescalesTo y.val r hr T →
    ∃ (φ : ℕ → ℕ) (F : Set (E (m+1))), StrictMono φ ∧
      GloballyMinimizesPerimeter F ∧ IsSetCone F ∧ T.IsUnitBoundary F ∧ T.val ≠ 0 ∧
      TendstoL1Loc univ (fun i => characteristic (η y.val (r (φ i)) '' s))
        (characteristic F)

end A056.PerimeterSplittingSpec
