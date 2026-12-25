import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_TensorProbeNormalization
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_TensorRowComparison

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_TensorProbeNormalization
universe u

namespace JointGeometry.PathSerre

/-- Apply geometric probe normalization to the proven tensor comparison of the
scalar and fiber-valued rows. -/
theorem additiveSecondPage_conditional
    (hProbe : TensorProbeSpecs.ProbeNormalizedSecondPage.{u}) :
    TensorSpecs.Expected.additiveSecondPage.{u} :=
  hProbe (rowComparison.{u, 0})

end JointGeometry.PathSerre

universe v8_closure_e73ba1dfe0f0999f_u0
theorem _root_.«JointGeometry».«PathSerre».«additiveSecondPage» : _root_.«JointGeometry».«PathSerre».«TensorSpecs».«Expected».«additiveSecondPage».{v8_closure_e73ba1dfe0f0999f_u0} :=
  @_root_.«JointGeometry».«PathSerre».«additiveSecondPage_conditional».{v8_closure_e73ba1dfe0f0999f_u0} (@_root_.«JointGeometry».«PathSerre».«probeNormalizedSecondPage».{v8_closure_e73ba1dfe0f0999f_u0})
