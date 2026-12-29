import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GValuationData

noncomputable section
open Filter
open scoped Topology Pointwise
namespace A056.Geometry
variable {n : ℕ}

namespace GValuationData

abbrev IsConvexValuation (φ : Set (E n) → ℝ) : Prop :=
  Geometry.IsConvexValuation φ

abbrev IsHausdorffContinuous (φ : Set (E n) → ℝ) : Prop :=
  Geometry.IsHausdorffContinuous φ

abbrev IsTranslationInvariant (φ : Set (E n) → ℝ) : Prop :=
  Geometry.IsTranslationInvariant φ

abbrev IsProperRotationInvariant (φ : Set (E n) → ℝ) : Prop :=
  Geometry.IsProperRotationInvariant φ

abbrev IsContinuousInvariantValuation (φ : Set (E n) → ℝ) : Prop :=
  Geometry.IsContinuousInvariantValuation φ

abbrev IsSimpleValuation (φ : Set (E n) → ℝ) : Prop :=
  Geometry.IsSimpleValuation φ

abbrev IsEvenValuation (φ : Set (E n) → ℝ) : Prop :=
  Geometry.IsEvenValuation φ

abbrev IsZonotope (K : ConvexBody (E n)) : Prop :=
  Geometry.IsZonotope K

abbrev IsZonoid (K : ConvexBody (E n)) : Prop :=
  Geometry.IsZonoid K

end GValuationData

/-- Every functional on the original domain admits a set-function representative. -/
theorem exists_compactConvex_extension
    (f : {K : Set (E n) // IsCompact K ∧ Convex ℝ K} → ℝ) :
    ∃ φ : Set (E n) → ℝ, ∀ K : {K : Set (E n) // IsCompact K ∧ Convex ℝ K},
      φ K.val = f K := by
  classical
  refine ⟨fun K => if h : IsCompact K ∧ Convex ℝ K then f ⟨K, h⟩ else 0, ?_⟩
  intro K
  exact dif_pos K.property

theorem isZonoid_iff_seq_limit (K : ConvexBody (E n)) :
    IsZonoid K ↔ ∃ Z : ℕ → ConvexBody (E n),
      (∀ i, IsZonotope (Z i)) ∧ Tendsto Z atTop (𝓝 K) := by
  unfold IsZonoid
  exact mem_closure_iff_seq_limit

theorem isZonoid_of_singleton (K : ConvexBody (E n)) (x : E n)
    (h : (K : Set (E n)) = {x}) : IsZonoid K := by
  apply subset_closure (s := {Z : ConvexBody (E n) | IsZonotope Z})
  change IsZonotope K
  refine ⟨1, fun _ => x, fun _ => x, ?_⟩
  simp [h, segment_same]

end A056.Geometry
