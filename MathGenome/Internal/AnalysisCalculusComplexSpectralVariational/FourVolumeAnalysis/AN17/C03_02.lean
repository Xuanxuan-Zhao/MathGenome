import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C03_02
import MathGenome.Internal.VariationalMethods.VariationalNotes.Ch04.LocalValueSupport

namespace FourVolumeAnalysis.AN17

universe u v

/-- Local support of a finite perturbation value (AN17-C03-02). -/
theorem local_value_support : Specs.local_value_support.{u,v} := by
  intro X Y _ _ _ _ _ _ Φ hproper hconvex p r M hp hr hbound
  exact VariationalNotes.Ch04.local_value_support Φ hproper hconvex p r M hp hr hbound

end FourVolumeAnalysis.AN17
