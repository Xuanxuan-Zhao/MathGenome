import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ExponentialJacobi

set_option autoImplicit false

namespace Specs.Geo0701.C0206

universe u

open P202Specs.Geometry.ExponentialJacobi

/-- The unique Jacobi solution with zero initial value and prescribed covariant
derivative is given by the exponential differential on the full maximal
interval, including zero. -/
def radialJacobiField : Prop := radial_fieldType.{u}

/-- The endpoint submodule consists exactly of Jacobi fields on the actual
interval that vanish at the specified times. -/
def endpointSpace : Prop := endpoint_spaceType.{u}

/-- At positive times on the interval the endpoint submodule is linearly
equivalent to the kernel of the fiber differential and has its nullity. -/
def kernelEquivalence : Prop := kernel_equivalenceType.{u}

/-- The endpoint submodule is finite dimensional. Its dimension is positive
exactly when there is conjugacy along the given geodesic. -/
def finiteMultiplicity : Prop := multiplicity_finiteType.{u}

/-- Conjugacy along the given radial geodesic at positive time is equivalent to
singularity of the exponential differential. -/
def conjugacyIffSingular : Prop := conjugacy_singularityType.{u}

/-- On a nonconstant geodesic a Jacobi field with two distinct zeros is
orthogonal to the velocity throughout the interval. -/
def normalOfTwoZeros : Prop := two_zeros_normalType.{u}

end Specs.Geo0701.C0206
