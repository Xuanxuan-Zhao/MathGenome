import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Hull
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSH
import Mathlib.Analysis.Normed.Lp.PiLp

noncomputable section
namespace FourVolumes.AN05

/-- Distance in the Euclidean metric, transporting both arguments from the Pi space. -/
def euclideanComplementDistance {n : ℕ} (D : Set (Cn n)) (z : Cn n) : ℝ :=
  Metric.infDist (WithLp.toLp 2 z) (WithLp.toLp 2 '' Dᶜ)

def Expected.boundaryDistance : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)}, IsHolomorphicallyConvex D → D ≠ Set.univ →
    IsPlurisubharmonicOn D (fun z => ((-Real.log (euclideanComplementDistance D z) : ℝ) : EReal)) ∧
    IsPseudoconvex D

end FourVolumes.AN05
