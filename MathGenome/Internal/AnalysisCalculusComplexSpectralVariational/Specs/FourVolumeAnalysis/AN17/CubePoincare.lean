import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.CubePoincare

/-- Open coordinate cube with lower corner a and side r. -/
def cube {n : ℕ} (a : Domain n) (r : ℝ) : Opens (Domain n) :=
  ⟨{x | ∀ j, x j ∈ Set.Ioo (a j) (a j + r)},
   by simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ j)⟩

def Spec : Prop :=
  ∀ {n m : ℕ} (a : Domain n) (r : ℝ), 0 < r → ∀ (p : Exponent)
    (v : W1p (cube a r) m p),
    let μ := domainMeasure (cube a r)
    let u := value (cube a r) m p v
    eLpNorm (fun x => u x - average μ u) p.ennreal μ ≤
      ENNReal.ofReal (n * r) * eLpNorm (gradient (cube a r) m p v) p.ennreal μ

end FourVolumeAnalysis.AN17.CubePoincare
