import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCylinders

open scoped RealInnerProductSpace Pointwise
namespace A056.Geometry.GPrisms
open GCylinders

/-- The prism assertion allows any compact convex planar base and any direction. -/
def conclusion {n : ℕ} (φ : Set (E n) → ℝ) : Prop :=
  (∀ P, IsCompact P → Convex ℝ P → ∀ (e : E n), ‖e‖ = 1 →
    ∀ b : ℝ, (∀ x ∈ P, ⟪e, x⟫ = b) → ∀ v, φ (P + segment ℝ 0 v) = 0) ∧
  (∀ Q, IsCompact Q → Convex ℝ Q → ∀ v, φ (Q + segment ℝ 0 v) = φ Q) ∧
  (∀ Q, IsCompact Q → Convex ℝ Q → ∀ Z : ConvexBody (E n), IsZonoid Z →
    φ (Q + (Z : Set (E n))) = φ Q) ∧
  (∀ Z : ConvexBody (E n), IsZonoid Z → φ (Z : Set (E n)) = 0)

def expected : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → classification m → ∀ φ : Set (E (m+1)) → ℝ,
    IsContinuousInvariantValuation φ → IsSimpleValuation φ → IsEvenValuation φ →
    φ (cube (m+1)) = 0 → conclusion φ

end A056.Geometry.GPrisms
