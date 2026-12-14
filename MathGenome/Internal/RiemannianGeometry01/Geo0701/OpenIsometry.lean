import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OpenIsometry

set_option autoImplicit false

namespace Geo0701

universe u v

/-- Mutually inverse smooth maps of open subsets whose differentials preserve
the Riemannian pairings on those subsets. -/
def OpenIsometry : Specs.OpenIsometry.OpenIsometryType.{u, v} :=
  Specs.OpenIsometry.OpenIsometryValue

/-- An isometry of open length balls sending center to center and intertwining
the Levi-Civita exponentials by one linear isometry of the center fibers. -/
def CenteredPolarIsometry : Specs.OpenIsometry.CenteredPolarIsometryType.{u, v} :=
  Specs.OpenIsometry.CenteredPolarIsometryValue

end Geo0701
