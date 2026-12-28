import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DefectMeasures
import Mathlib.Topology.UrysohnsLemma

noncomputable section
open MeasureTheory TopologicalSpace Filter VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.DefectMeasures

abbrev criticalExponent := Spec.criticalExponent
abbrev Admissible := Spec.Admissible

variable {d : ℕ}

abbrev gradientDensity (Ω : Opens (Domain d)) := Spec.gradientDensity Ω
abbrev criticalDensity (Ω : Opens (Domain d)) := Spec.criticalDensity Ω
abbrev WeakStar (m : ℕ → Measure (Domain d)) := Spec.WeakStar m
abbrev DefectPair (Ω : Opens (Domain d)) := Spec.DefectPair Ω

/-- A continuous cutoff leaves all test integrals unchanged simultaneously. -/
theorem weakStar_iff_continuous : Spec.ContinuousTests := by
  intro d K m μ hK hm hμ
  refine ⟨?_, fun h f hf _ => h f hf⟩
  intro h f hf
  obtain ⟨g, hg, _, hc, _⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  have eq (ρ : Measure (Domain d)) (hρ : ρ Kᶜ = 0) :
      (∫ x, (⇑g * f) x ∂ρ) = ∫ x, f x ∂ρ := by
    apply integral_congr_ae
    have ha : ∀ᵐ x ∂ρ, x ∈ K := ae_iff.mpr hρ
    filter_upwards [ha] with x hx
    have hx' : g x = 1 := hg hx
    exact show g x * f x = f x by rw [hx', one_mul]
  have ht := h (⇑g * f) (g.continuous.mul hf) hc.mul_right
  simp only [eq μ hμ, eq _ (hm _)] at ht
  exact ht

end FourVolumeAnalysis.AN17.DefectMeasures
