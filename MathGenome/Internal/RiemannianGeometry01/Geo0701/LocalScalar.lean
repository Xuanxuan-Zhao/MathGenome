import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LocalScalar

/-! Local scalar calculus on the boundaryless P202 manifold model. The
operators share the definitions in the independent specification so that
later statements and proofs use the same choice of smooth representative. -/

set_option autoImplicit false
noncomputable section

namespace Geo0701.LocalScalar

open Specs.Geo0701.LocalScalar

abbrev differential : differentialType := differentialValue

abbrev smoothRepresentative : smoothRepresentativeType := smoothRepresentativeValue

abbrev gradient : gradientType := gradientValue

abbrev gradientDerivative : gradientDerivativeType := gradientDerivativeValue

abbrev hessian : hessianType := hessianValue

abbrev laplacian : laplacianType := laplacianValue

end Geo0701.LocalScalar
