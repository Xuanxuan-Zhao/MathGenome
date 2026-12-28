import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ExtractDefects

open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter Topology
namespace FourVolumeAnalysis.AN17
open DefectMeasures.Spec

/-- AN17-D03-07. The indices are distinct points of the closed support.
The last norm is taken on the zero extension of the difference. -/
def CriticalDefectSpec : Prop :=
  ∀ {d : ℕ} {S : ℝ}, Admissible d S →
  ∀ (Ω : Opens (Domain d)), Bornology.IsBounded (Ω : Set (Domain d)) →
  ∀ (u : ℕ → H1Zero Ω 1) (z : H1Zero Ω 1),
  (∀ L : H1Zero Ω 1 →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L z))) →
  ∃ (σ : ℕ → ℕ) (μ ν : Measure (Domain d)),
    StrictMono σ ∧ DefectPair Ω (u ∘ σ) z μ ν ∧
    (∃ A : Set (closure (Ω : Set (Domain d))), A.Countable ∧
      (∀ x ∈ A, 0 < ν.real {x.val} ∧
        S * ν.real {x.val} ^ (2 / criticalExponent d) ≤ μ.real {x.val}) ∧
      ν = Measure.sum (fun x : A => ν {x.val.val} • Measure.dirac x.val.val)) ∧
    ((∀ x, μ {x} = 0) → Tendsto (fun j => eLpNorm
      (fieldZeroExtension Ω Exponent.two (value Ω 1 Exponent.two (u (σ j) - z).val))
      (ENNReal.ofReal (criticalExponent d)) volume) atTop (𝓝 0))

end FourVolumeAnalysis.AN17
