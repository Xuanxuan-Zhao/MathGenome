import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.C0519
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Integration.LocalSigned

namespace IndexGeometry.GEO12.D01_08
open SmoothManifolds.AtlasData SmoothManifolds.OrientationData
open SmoothManifolds.LocalIntegrationData SmoothManifolds.FormPullbackData
open P202Specs.EulerPoincare

universe u

/-- In positive even dimension C05.19 uses the Levi-Civita Pfaffian
in all positive orthonormal frames, divided by (2π)^m. The Euler
characteristic is the alternating sum of rational singular Betti numbers. -/
def positive : Prop := Specs.Geo0702.Euler.C0519.chernGaussBonnetType.{u}

/-- In rank zero the Pfaffian in the canonical empty frame is the empty
product 1. In the chosen orientation the scalar Euler form therefore
has coefficient zeroSign, also for negatively oriented points. -/
def points : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 0 .euclidean M}
    (o : Orientation S), Geo0702.IsClosedManifold S →
    ∃ hQ : HomologyFiniteType ℚ M,
      zeroIntegral o (scalarField S (zeroSign o)) = (topologicalEuler M hQ : ℝ)

end IndexGeometry.GEO12.D01_08
