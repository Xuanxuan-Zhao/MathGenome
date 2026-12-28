import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DefectMeasures
import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Sobolev.ZeroExtension

open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter Topology
namespace FourVolumeAnalysis.AN17
open DefectMeasures.Spec

def ExtractDefectsSpec : Prop :=
  ∀ {d : ℕ} {S : ℝ}, Admissible d S →
  ∀ (Ω : Opens (Domain d)), Bornology.IsBounded (Ω : Set (Domain d)) →
  ∀ (u : ℕ → H1Zero Ω 1) (z : H1Zero Ω 1),
  (∀ L : H1Zero Ω 1 →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L z))) →
  ∃ (σ : ℕ → ℕ) (μ ν : Measure (Domain d))
    (E : H1Zero Ω 1 →ₗᵢ[ℝ] H1 (⊤ : Opens (Domain d)) 1),
    StrictMono σ ∧
    (∀ w, value ⊤ 1 Exponent.two (E w) =
      fieldZeroExtension Ω Exponent.two (value Ω 1 Exponent.two w.val)) ∧
    (∀ w, gradient ⊤ 1 Exponent.two (E w) =
      fieldZeroExtension Ω Exponent.two (gradient Ω 1 Exponent.two w.val)) ∧
    DefectPair Ω (u ∘ σ) z μ ν ∧
    let v := fun j => E (u (σ j) - z)
    Bornology.IsBounded (Set.range v) ∧
    Tendsto (fun j => value ⊤ 1 Exponent.two (v j)) atTop (𝓝 0) ∧
    (∀ᵐ x ∂volume, Tendsto (fun j => value ⊤ 1 Exponent.two (v j) x) atTop (𝓝 0)) ∧
    WeakStar (fun j => gradientDensity ⊤ (v j)) μ ∧
    WeakStar (fun j => criticalDensity ⊤ (v j)) ν

end FourVolumeAnalysis.AN17
