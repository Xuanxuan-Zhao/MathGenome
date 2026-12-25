import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Frobenius_Geometry

noncomputable section

open AlgebraicGeometry

universe u

namespace Specs.JointGeometry.ShortWeierstrass.Frobenius.LocalDegree

/-- The origin chart action determines the degree of the geometric endomorphism. -/
def DegreeOfOriginChartAction : Prop :=
  ∀ {k : Type u} [Field k] [Fintype k], 3 < ringChar k →
    ∀ {E : Data k} [IsIntegral (scheme (geometric E))]
      (π : Endomorphism (geometric E)), Geometry.OriginChartAction π →
      degree π = Fintype.card k

end Specs.JointGeometry.ShortWeierstrass.Frobenius.LocalDegree
