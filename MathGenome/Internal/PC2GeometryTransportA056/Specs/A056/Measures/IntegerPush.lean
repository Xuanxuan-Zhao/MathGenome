import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.TangentialPush

open scoped NNReal
namespace A056.IntegerPushSpec

def push : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q}
    {L : ℝ≥0} {S : AmbientCurrent q m}, CompactNormal T → IsIntegerRectifiable T →
    LipschitzWith L f → IsPushLimit T f S → IsIntegerRectifiable S

def homotopy : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f g : E N → E q}
    {K L : ℝ≥0} {S : AmbientCurrent q (m+1)}, CompactNormal T → IsIntegerRectifiable T →
    LipschitzWith K f → LipschitzWith L g → IsHomotopyCurrent T f g S →
    IsIntegerRectifiable S

def boundary : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f g : E N → E q}
    {K L : ℝ≥0}, CompactNormal T → IsIntegerRectifiable (currentBoundary T) →
    LipschitzWith K f → LipschitzWith L g →
    (∀ S, IsPushLimit (currentBoundary T) f S → IsIntegerRectifiable S) ∧
    (∀ B, IsHomotopyCurrent (currentBoundary T) f g B → IsIntegerRectifiable B)

end A056.IntegerPushSpec
