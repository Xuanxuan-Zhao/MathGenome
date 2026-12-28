import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IntervalSpectrum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.DiagonalPvm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D01_07

open MeasureTheory Filter Set ExpandedFA.Unbounded ExpandedFA.SpectralMeasure ExpandedFA.Semigroups.Stone
namespace FourVolumeAnalysis.AN09
open PVMSpec ContinuousPartSpec

/-- The library inverse uses zI - A, so its negative has the paper's coefficients. -/
def discreteExampleSpec : Prop :=
  ∃ E : ProjectionValuedMeasure ℝ SeqHilbert,
    let A := pvmIntegralValue E Complex.ofReal
    SymmetricSpec.selfAdjoint A ∧
    (∀ x : SeqHilbert, x ∈ A.domain ↔
      Summable (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ 2 * ‖x n‖ ^ 2)) ∧
    (∀ (x : A.domain) (n : ℕ+), A x n = ((n : ℕ) : ℂ) * x.val n) ∧
    (∀ n : ℕ+, ∃ h : lp.single 2 n (1 : ℂ) ∈ A.domain,
      A ⟨_,h⟩ = ((n : ℕ) : ℂ) • (lp.single 2 n (1 : ℂ) : SeqHilbert)) ∧
    Nonempty (ResolventInverse A Complex.I) ∧
    (∀ (z : ℂ) (R : ResolventInverse A z),
      (∀ (x : SeqHilbert) (n : ℕ+), (-R.inverse) x n = (((n : ℕ) : ℂ) - z)⁻¹ * x n) ∧
      Tendsto (fun n : ℕ+ => (((n : ℕ) : ℂ) - z)⁻¹) atTop (nhds 0) ∧
      IsCompactOperator R.inverse) ∧
    (∀ a b : ℝ, FiniteDimensional ℂ (E (Ioo a b)).range) ∧
    GraphFredholm.Spec.essentialSpectrumValue A = ∅ ∧
    purePointValue A = ⊤ ∧
    ∃ U : UnitaryGroup SeqHilbert, StoneSpec.formula A U ∧
      ∀ x : SeqHilbert, IsCompact (closure ((fun t : ℝ => U.operators (-t) x) '' Ici 0))

open IntervalSpec in
def continuumExampleSpec : Prop :=
  coordinate ∧ spectra ∧ continuousValue A = ⊤ ∧
    ∃ U : UnitaryGroup H, StoneSpec.formula A U ∧ ∀ x : H,
      (∀ K : H →L[ℂ] H, IsCompactOperator K →
        Tendsto (fun T : ℝ => (∫ t in Ioc 0 T, ‖K (U.operators (-t) x)‖ ^ 2) / T)
          atTop (nhds 0)) ∧
      (IsCompact (closure ((fun t : ℝ => U.operators (-t) x) '' Ici 0)) ↔ x = 0)

end FourVolumeAnalysis.AN09
