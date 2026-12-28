import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch17.JensenCenterBoundary

/-! AN04-C06-01, paper.tex lines 3625–3655. The D12 statements use the
sphere-valued scalar convention of AN04. The two natural weights are
the positive and negative parts of the signed closed-disk divisor. -/
namespace Specs.FourVolumeAnalysis.AN04.C06_01
open Specs.D12Complex.Ch17

/-- With regular nonzero boundary values, both supports are interior.
The Poisson integral exists and the identity holds off the divisor. -/
def poissonJensen : Prop :=
  PoissonJensen.finite_divisor_type ∧
  PoissonJensen.integrands_integrable_type ∧
  PoissonJensen.poisson_jensen_type

/-- The punctured factorization allows all integer center orders.
The sums omit zero and the boundary. -/
def jensenCenter : Prop :=
  JensenCenterBoundary.jensen_center_boundary_type

/-- The divisor is finite even on the closed disk for a nonzero germ.
Changing log modulus at boundary divisor points preserves the integral. -/
def boundaryLog : Prop :=
  JensenCenterBoundary.finite_divisor_type ∧
  JensenCenterBoundary.boundary_integrable_type ∧
  JensenCenterBoundary.boundary_redefinition_type

end Specs.FourVolumeAnalysis.AN04.C06_01
