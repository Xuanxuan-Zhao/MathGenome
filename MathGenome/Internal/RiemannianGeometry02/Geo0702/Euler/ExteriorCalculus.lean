import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.ExteriorCalculus

set_option autoImplicit false
noncomputable section

namespace Geo0702.ExteriorCalculus

open Specs.Geo0702.Euler.ExteriorCalculus

def cotangent : cotangentType :=
  @cotangentValue

def formBundle : formBundleType :=
  @formBundleValue

def canonicalCalculus : canonicalCalculusType :=
  @canonicalCalculusValue

abbrev SmoothForm : smoothFormType :=
  @smoothFormValue

def wedge : wedgeType :=
  @wedgeValue

def exteriorDerivative : exteriorDerivativeType :=
  @exteriorDerivativeValue

def pullback : pullbackType :=
  @pullbackValue

abbrev DeRham : deRhamType :=
  @deRhamValue

def deRhamClass : deRhamClassType :=
  @deRhamClassValue

def deRhamAlgebra : deRhamAlgebraType :=
  @deRhamAlgebraValue

def deRhamPullback : deRhamPullbackType :=
  @deRhamPullbackValue

def integrate : integrateType :=
  @integrateValue

def productOrientation : productOrientationType :=
  @productOrientationValue

def exteriorProduct : exteriorProductType :=
  @exteriorProductValue

abbrev FormMatrix : formMatrixType :=
  @formMatrixValue

def matrixWedge : matrixWedgeType :=
  @matrixWedgeValue

def gradedCommutator : gradedCommutatorType :=
  @gradedCommutatorValue

end Geo0702.ExteriorCalculus
