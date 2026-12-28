import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_QC_DEF
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Weak

open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter
open scoped Topology
namespace FourVolumeAnalysis.AN17

def Specs.quasiconvex_sufficient : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] (Ω : Opens (Domain n)),
    Bornology.IsBounded (Ω : Set (Domain n)) →
    ∀ (p : Exponent), 1 < p.real →
    ∀ (f : Gradient m n → ℝ), Continuous f → QCSpecs.quasiconvexValue f →
    ∀ C : ℝ, (∀ A, -C ≤ f A ∧ f A ≤ C * (1 + ‖A‖ ^ p.real)) →
    ∀ (u : ℕ → W1p Ω m p) (v : W1p Ω m p),
      Tendsto (fun j => toWeakSpace ℝ _ (u j)) atTop (𝓝 (toWeakSpace ℝ _ v)) →
      (∫ x, f (gradient Ω m p v x) ∂domainMeasure Ω) ≤
        liminf (fun j => ∫ x, f (gradient Ω m p (u j) x) ∂domainMeasure Ω) atTop

end FourVolumeAnalysis.AN17
