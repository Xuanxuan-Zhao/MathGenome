import MathGenome.Internal.AlgebraCore.P103.Ch06.AffineIntegralClosureFinite
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteIntegralClosureOfAffineDomain

namespace SchemeFoundations

/-- The integral closure in a finite extension of the fraction field is a
finite module over the original affine domain and is itself an affine domain. -/
theorem finiteIntegralClosureOfAffineDomain :
    Specs.finiteIntegralClosureOfAffineDomainType :=
  P103.Ch06.AffineIntegralClosureFinite.affine_integral_closure

/-- Apply the finite-extension theorem to the identity extension of the
fraction field, with its base-field structure induced through the domain. -/
theorem finiteAffineNormalization : Specs.finiteAffineNormalizationType := by
  intro k A K _ _ _ _ _ _ _ _
  let : Algebra k K := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  let : IsScalarTower k A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (finiteIntegralClosureOfAffineDomain k A K K).1

end SchemeFoundations
