import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

/-! The two Busemann functions of a unit-speed line, with the sign in C04.10. -/

namespace Geo05.BusemannSpec

universe u

variable {X : Type u} [MetricSpace X]

def BusemannType := ∀ {X : Type u} [MetricSpace X], SegmentSpec.GeodesicLine X → X → ℝ

/-- The Busemann function in the positive direction of the line. -/
noncomputable def busemannPlus (γ : SegmentSpec.GeodesicLine X) (x : X) : ℝ :=
  sSup ((fun t : ℝ => t - dist x (γ.val t)) '' Set.Ici 0)

/-- The Busemann function in the negative direction of the line. -/
noncomputable def busemannMinus (γ : SegmentSpec.GeodesicLine X) (x : X) : ℝ :=
  sSup ((fun t : ℝ => t - dist x (γ.val (-t))) '' Set.Ici 0)

def PrescribedBusemannIncreaseType :=
  ∀ {X : Type u} [MetricSpace X], (X → ℝ) → X → SegmentSpec.GeodesicLine X → Prop

/-- The line starts at `x` at time zero and `b` increases at unit speed on it. -/
def PrescribedBusemannIncrease (b : X → ℝ) (x : X) (α : SegmentSpec.GeodesicLine X) : Prop :=
  α.val 0 = x ∧ ∀ t : ℝ, b (α.val t) = b x + t

end Geo05.BusemannSpec
