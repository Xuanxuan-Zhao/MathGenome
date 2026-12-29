import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Modes

noncomputable section
namespace FourVolumes.EQ01.Modes

/-- The L² coefficient of the input along a Dirichlet mode. -/
abbrev coefficient : Spec.coefficientType := @Spec.coefficient

/-- Complete orthonormal weak Dirichlet eigenmodes on a nonempty bounded
Lipschitz open set, with positive real eigenvalues. -/
abbrev IsDirichletBasis : Spec.IsDirichletBasisType := @Spec.IsDirichletBasis

/-- The first m modes span a subspace of H¹₀. -/
abbrev modeSpan : Spec.modeSpanType := @Spec.modeSpan

/-- Finite Fourier sum with values in H¹₀. -/
abbrev projectToV : Spec.projectToVType := @Spec.projectToV

/-- The same sum viewed in L² via the Dirichlet inclusion. -/
abbrev projectH : Spec.projectHType := @Spec.projectH

end FourVolumes.EQ01.Modes
