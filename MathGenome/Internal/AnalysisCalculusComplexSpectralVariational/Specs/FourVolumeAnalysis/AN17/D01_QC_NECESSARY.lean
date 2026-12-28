import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CellGrid
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SobolevWeak

open MeasureTheory Filter VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.QCSpecs

noncomputable def cubeEnergy {m n : ℕ} {p : Exponent} (f : Gradient m n → ℝ)
    (u : W1p (unitCube n) m p) : EReal :=
  ((∫ x, f (gradient (unitCube n) m p u x) ∂domainMeasure (unitCube n)) : ℝ)

/-- Sequential lower semicontinuity restricted to the trace of each affine map. -/
def affineLSC {m n : ℕ} (p : Exponent) (f : Gradient m n → ℝ) : Prop :=
  ∀ (A : Gradient m n) (u : W1p (unitCube n) m p),
    (value (unitCube n) m p u : Domain n → State m) =ᵐ[domainMeasure (unitCube n)]
      (fun x => WithLp.toLp 2 fun i => ∑ j, A (i,j) * x j) →
    ∀ a : ℕ → W1p (unitCube n) m p,
      (∀ k, a k ∈ affineClass (unitCube n) m p u) → WeaklyConverges a u →
      cubeEnergy f u ≤ liminf (fun k => cubeEnergy f (a k)) atTop

def necessary : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] (p : Exponent), 1 < p.real →
    ∀ f : Gradient m n → ℝ, Continuous f →
      (∃ C : ℝ, ∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real)) →
      affineLSC p f → quasiconvexValue f

end FourVolumeAnalysis.AN17.QCSpecs
