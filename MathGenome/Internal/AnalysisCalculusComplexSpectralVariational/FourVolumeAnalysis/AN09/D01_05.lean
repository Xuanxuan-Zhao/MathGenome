import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D01_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WeylIntervals
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WeylSequence
import Batteries.Tactic.OpenPrivate

open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure Metric
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
open ExpandedFA.Fredholm.DefinitionsSpec
namespace FourVolumeAnalysis.AN09
open GraphFredholm
open private ball_criterion from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WeylIntervals
universe u

theorem selfAdjointWeylCriterion : D01_05.Spec.criterion.{u} := by
  intro H _ _ _ A ha
  obtain ⟨hn,F,hF,hI⟩ := weylIntervals A ha
  let P := NormalSpectralSpec.measureValue A hn
  obtain ⟨hi,_,_,_,hs⟩ := normalSpectralRepresentation A hn
  obtain ⟨_,E,hE,he,_⟩ := hs ha
  constructor
  · refine ⟨E,he,?_⟩
    intro a large
    refine ⟨?_, (weylSequence A ha).2 E he a⟩
    -- Both real measures restrict the same complex spectral measure.
    have agree (r : ℝ) : F (Set.Ioo (a-r) (a+r)) = E (Set.Ioo (a-r) (a+r)) := by
      have pre : Complex.ofReal ⁻¹' ball (a : ℂ) r = Set.Ioo (a-r) (a+r) := by
        rw [← Real.ball_eq_Ioo]
        ext x
        simp only [Set.mem_preimage, mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
          Complex.norm_real]
      rw [← pre, hF _ measurableSet_ball, hE _ measurableSet_ball]
    change (¬ IsFredholmValue (GraphFredholm.Spec.shiftValue A (a : ℂ))) ↔ _
    rw [(hI a).1]
    constructor
    · intro h r hr hf
      apply h
      refine ⟨r, hr, ?_⟩
      rw [agree r]
      exact hf
    · rintro h ⟨r, hr, hf⟩
      rw [agree r] at hf
      exact h r hr hf
  · -- The complex ball characterization also excludes every resolvent point.
    ext z
    have h := ball_criterion ((resolves_iff_coordinate A P).mpr hi) hn.1 z
    change (¬ IsFredholmValue (shift A z)) ↔ z ∈ operatorSpectrum A ∧
      ¬ ((∃ r : ℝ, 0 < r ∧ ∀ w ∈ operatorSpectrum A, dist w z < r → w = z) ∧
        Nontrivial (shift A z).ker ∧ FiniteDimensional ℂ (shift A z).ker)
    rw [h.1.trans h.2]
    constructor
    · intro hneg
      have hz : z ∈ operatorSpectrum A := by
        by_contra hnz
        exact hneg (.inl hnz)
      exact ⟨hz, fun hd => hneg (.inr ⟨hz,hd⟩)⟩
    · rintro ⟨hz,hd⟩ (hnz | ⟨_,hdisc⟩)
      · exact hnz hz
      · exact hd hdisc

end FourVolumeAnalysis.AN09
