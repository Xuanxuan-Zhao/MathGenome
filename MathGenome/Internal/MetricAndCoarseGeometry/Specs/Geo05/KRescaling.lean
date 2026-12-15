import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGerms
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChord

set_option autoImplicit false

open Filter
open scoped Topology

namespace Specs.Geo05.KRescaling

open _root_.Geo05.GermSpec

universe u

/-- The distance at arbitrary nonnegative radii, rescaled by the common
arclength scale, converges to the Euclidean chord of the joint angle limit. -/
def tendstoRescaledDistanceType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k θ : ℝ}
    (a b : GermRepresentative p) {r s : ℝ},
    HasHingeAngle k a b θ → 0 ≤ r → 0 ≤ s →
    Tendsto (fun h : ℝ => h⁻¹ * dist (a.point (h * r)) (b.point (h * s)))
      (𝓝[>] (0 : ℝ)) (𝓝 (KChord.chordValue r s θ))

/-- Distances between three rescaled germs satisfy the triangle inequality
at every choice of nonnegative radii when the three joint limits exist. -/
def chordTriangleType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k θab θbc θac : ℝ}
    (a b c : GermRepresentative p) {r s t : ℝ},
    HasHingeAngle k a b θab → HasHingeAngle k b c θbc → HasHingeAngle k a c θac →
    0 ≤ r → 0 ≤ s → 0 ≤ t →
    KChord.chordValue r t θac ≤ KChord.chordValue r s θab + KChord.chordValue s t θbc

end Specs.Geo05.KRescaling
