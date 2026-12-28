import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SmoothRecovery
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SobolevWeak

open Filter MeasureTheory VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.AffineRecoverySpecs

/-- The base map may have any offset, only its constant gradient enters the construction. -/
def affineRecovery : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {p : Exponent} {α C : ℝ}
    {f : Gradient m n → ℝ}, CellSpecs.growth f p.real α C →
    let Q := unitCube n
    let μ := domainMeasure Q
    let D := gradient Q m p
    ∀ (A : Gradient m n) (b u : W1p Q m p), (D b : Domain n → Gradient m n) =ᵐ[μ] (fun _ => A) →
      u ∈ affineClass Q m p b →
      ∃ v : ℕ → W1p Q m p, (∀ j, v j ∈ affineClass Q m p b) ∧ WeaklyConverges v u ∧
        (∀ j, Integrable (fun x => f (D (v j) x)) μ) ∧
        Integrable (fun x => CellSpecs.value f (D u x)) μ ∧
        let E := fun j => ∫ x, f (D (v j) x) ∂μ
        let L := ∫ x, CellSpecs.value f (D u x) ∂μ
        limsup E atTop ≤ L ∧ ∀ r > L, ∀ᶠ j in atTop, E j < r

end FourVolumeAnalysis.AN17.AffineRecoverySpecs
