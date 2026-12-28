import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C06_01
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch17.JensenCenterBoundary

namespace FourVolumeAnalysis.AN04.C06_01
open D12Complex

theorem poissonJensen : Specs.FourVolumeAnalysis.AN04.C06_01.poissonJensen :=
  ⟨PoissonJensen.finite_divisor, PoissonJensen.integrands_integrable,
    PoissonJensen.poisson_jensen⟩

theorem jensenCenter : Specs.FourVolumeAnalysis.AN04.C06_01.jensenCenter :=
  JensenCenterBoundary.jensen_center_boundary

theorem boundaryLog : Specs.FourVolumeAnalysis.AN04.C06_01.boundaryLog :=
  ⟨JensenCenterBoundary.finite_divisor, JensenCenterBoundary.boundary_integrable,
    JensenCenterBoundary.boundary_redefinition⟩

end FourVolumeAnalysis.AN04.C06_01
