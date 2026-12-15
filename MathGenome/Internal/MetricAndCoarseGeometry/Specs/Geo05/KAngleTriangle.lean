import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGerms

set_option autoImplicit false

namespace Specs.Geo05.KAngleTriangle

open _root_.Geo05.GermSpec

universe u

def angleMemType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k θ : ℝ} {g h : GeodesicGerm p},
    HasGermAngle k g h θ → θ ∈ Set.Icc 0 Real.pi

def hasGermAngleSelfType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} (k : ℝ) (g : GeodesicGerm p),
    HasGermAngle k g g 0

def hasGermAngleCommType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k θ : ℝ} {g h : GeodesicGerm p},
    HasGermAngle k g h θ ↔ HasGermAngle k h g θ

def angleTriangleType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k A B T : ℝ} {g h j : GeodesicGerm p},
    HasGermAngle k g h A → HasGermAngle k h j B → HasGermAngle k g j T → T ≤ A + B

/-- Joint angle existence supplies a pseudometric with distances in `[0, π]`
on the original geodesic germs, including when there are no germs. -/
def anglePseudoMetricType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} (k : ℝ),
    (∀ g h : GeodesicGerm p, ∃ θ, HasGermAngle k g h θ) →
      ∃ m : PseudoMetricSpace (GeodesicGerm p),
        ∀ g h, @dist _ m.toDist g h = germAngle k g h ∧
          @dist _ m.toDist g h ∈ Set.Icc 0 Real.pi

end Specs.Geo05.KAngleTriangle
