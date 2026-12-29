import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.IntegerPush
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothPush

open scoped NNReal ENNReal
namespace A056.MapHomotopySpec

/-- The push is independent of all admissible smooth approximations and cutoffs.
Its boundary realizes the same construction on the boundary of the input. -/
def push : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q} {K : ℝ≥0},
    CompactNormal T → LipschitzWith K f →
    ∃ F, NormalPushSpec.properties T f F ∧
      currentMass F ≤ ENNReal.ofReal (K : ℝ) ^ m.toNat * currentMass T ∧
      (IsIntegerRectifiable T → IsIntegerRectifiable F) ∧
      (IsIntegerRectifiable (currentBoundary T) → IsIntegerRectifiable (currentBoundary F))

/-- The identity is evaluated on arbitrary test forms. The transport in the
last summand identifies degree (m-1)+1 with m. -/
def homotopy : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f g : E N → E q}
    {K J : ℝ≥0} {F G}, CompactNormal T → LipschitzWith K f → LipschitzWith J g →
    IsPushLimit T f F → IsPushLimit T g G →
    ∃ H B, IsHomotopyCurrent T f g H ∧ IsHomotopyCurrent (currentBoundary T) f g B ∧
      CompactNormal H ∧ CompactNormal B ∧
      (∀ α : AmbientTest q m, G α - F α = H (formD ⊤ m α) +
        B (Eq.mpr (congrArg (AmbientTest q) (sub_add_cancel m 1)) α)) ∧
      (currentMass H).toReal ≤ supportDisplacement T f g * (max (K : ℝ) (J : ℝ)) ^ m.toNat *
        (currentMass T).toReal ∧
      (IsIntegerRectifiable T → IsIntegerRectifiable H) ∧
      (IsIntegerRectifiable (currentBoundary T) → IsIntegerRectifiable B)

/-- Include the product boundary formula and the time-integrated smooth
estimate used when the spatial derivative varies along the cone. -/
def calculus : Prop :=
  NormalPushSpec.unique ∧ SmoothPushSpec.interval ∧ SmoothPushSpec.interval_boundary ∧
    TangentialPush.Spec.product ∧ SmoothHomotopySpec.homotopy

end A056.MapHomotopySpec
