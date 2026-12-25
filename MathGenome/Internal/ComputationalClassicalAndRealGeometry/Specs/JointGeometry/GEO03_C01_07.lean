import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C01_07_Power

open EuclideanGeometry

namespace JointGeometry.Specs.GEO03

set_option linter.checkUnivs false

/-- The angle from `XA` to `XB` agrees modulo `π` with half of any real
representative of the central angle from `A` to `B`. Equality modulo `π`
allows the two angles in `Real.Angle` to differ by `π`. -/
def InscribedAngle : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    [Module.Oriented ℝ V (Fin 2)] (s : Sphere P) (A B X : P),
    A ≠ B → X ≠ A → X ≠ B → A ∈ s → B ∈ s → X ∈ s →
    ∀ θ : ℝ, (θ : Real.Angle) = oangle A s.center B →
      oangle A X B = (↑(θ / 2) : Real.Angle) ∨
        oangle A X B = (↑(θ / 2) : Real.Angle) + (↑Real.pi : Real.Angle)

/-- GEO03-C01-07, including the signed power formula at tangency and the
equal-power line containing the common chord. -/
def InscribedAnglesAndCirclePower.{u, v} : Prop :=
  InscribedAngle.{u, v} ∧ SignedIntersectionProduct.{u, v} ∧ EqualPowerLine.{u, v}

end JointGeometry.Specs.GEO03
