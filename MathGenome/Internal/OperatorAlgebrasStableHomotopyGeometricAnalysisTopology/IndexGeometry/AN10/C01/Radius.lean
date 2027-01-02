import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C01.Radius
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.GelfandMazur
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace IndexGeometry.AN10.C01
open ExpandedFA.BanachAlgebra
universe u

theorem spectrumRadius_conditional : Specs.IndexGeometry.AN10.C01.spectrumRadius.{u} := by
  intro A _ _ hA a
  obtain ⟨hne, hc, _⟩ := algebra_spectrum_properties A hA a
  obtain ⟨hmax, hub, _⟩ := algebraSpectralRadius_maximum A hA a
  exact ⟨hne, hc, hmax, hub, algebraSpectralRadius_root_limit A hA a,
    algebraSpectralRadius_root_infimum A hA a⟩

theorem polynomialMapping_conditional : Specs.IndexGeometry.AN10.C01.polynomialMapping.{u} := by
  intro A _ _ hA a p
  exact spectrum.map_polynomial_aeval_of_nonempty a p (algebra_spectrum_properties A hA a).1

theorem divisionIsometry_conditional : Specs.IndexGeometry.AN10.C01.divisionIsometry.{u} := by
  intro A _ _ hA hdiv
  exact (gelfand_mazur A hA hdiv).exists

end IndexGeometry.AN10.C01

universe v8_closure_f3e87fdf00ada682_u0
theorem _root_.«IndexGeometry».«AN10».«C01».«divisionIsometry» : _root_.«Specs».«IndexGeometry».«AN10».«C01».«divisionIsometry».{v8_closure_f3e87fdf00ada682_u0} :=
  @_root_.«IndexGeometry».«AN10».«C01».«divisionIsometry_conditional».{v8_closure_f3e87fdf00ada682_u0}
theorem _root_.«IndexGeometry».«AN10».«C01».«polynomialMapping» : _root_.«Specs».«IndexGeometry».«AN10».«C01».«polynomialMapping».{v8_closure_f3e87fdf00ada682_u0} :=
  @_root_.«IndexGeometry».«AN10».«C01».«polynomialMapping_conditional».{v8_closure_f3e87fdf00ada682_u0}
theorem _root_.«IndexGeometry».«AN10».«C01».«spectrumRadius» : _root_.«Specs».«IndexGeometry».«AN10».«C01».«spectrumRadius».{v8_closure_f3e87fdf00ada682_u0} :=
  @_root_.«IndexGeometry».«AN10».«C01».«spectrumRadius_conditional».{v8_closure_f3e87fdf00ada682_u0}
