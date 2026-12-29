import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C04_03
import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch05.Darboux

open Set

/-- Every strict intermediate derivative value occurs strictly between the two points. -/
theorem FourVolumes.AN01.derivIntermediateValue (f : ℝ → ℝ) (I : Set ℝ)
    (hI : IsOpen I) (hconn : OrdConnected I) (hf : DifferentiableOn ℝ f I)
    (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) (huv : u < v)
    (m : ℝ) (hm : (deriv f u < m ∧ m < deriv f v) ∨ (deriv f v < m ∧ m < deriv f u)) :
    ∃ c ∈ Ioo u v, deriv f c = m :=
  SingleVariableAnalysis.darboux_strict f I hI hconn hf u v hu hv huv m hm
