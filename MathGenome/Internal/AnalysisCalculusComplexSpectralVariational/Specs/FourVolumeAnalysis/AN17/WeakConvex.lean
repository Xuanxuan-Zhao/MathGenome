import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Weak
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Convex.Basic

open VariationalNotes.Existence.Specs
universe u
namespace FourVolumeAnalysis.AN17.Specs

def weakClosed_of_isClosed_convex : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (C : Set X),
    IsClosed C → Convex ℝ C → @IsClosed X (weakTopology X) C

/-- Convexity of the real epigraph also covers improper energies. -/
def weakLowerSemicontinuous_of_convex : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → EReal),
    Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} →
    LowerSemicontinuous f → @LowerSemicontinuous X EReal (weakTopology X) _ f

end FourVolumeAnalysis.AN17.Specs
