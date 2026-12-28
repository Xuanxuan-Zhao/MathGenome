import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WeakDuhamel
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.SmoothDuhamel
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_02

open Set ExpandedFA.Semigroups C0SemigroupSpec

namespace FourVolumeAnalysis.AN09

theorem duhamel_solution_concepts : DuhamelSpec.solutionConcepts := by
  intro 𝕜 X _ _ _ _ T b hb x f I A u hf
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  obtain ⟨_, _, hm, h0, _⟩ := mild_existence T b hb x f hf
  refine ⟨⟨hm, h0⟩, fun y g v w => mild_stability T b x y f g v w, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [← mild_iff_weak T b x f v]
    exact ⟨fun h => h.2.2.2, fun e => ⟨hb, hf, hm.2.2.1.congr e, e⟩⟩
  · intro hx hdiff
    exact (smooth_duhamel T b hb ⟨x, hx⟩ f hdiff).1
  · intro hc v hv
    obtain ⟨_, hv0, hdiff, hd⟩ := hv
    have he := classical_duhamel T b v f hc hd
    rw [hv0] at he
    let h (t : I) : v t ∈ A.domain := (hd t t.property).choose
    have hi : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hb
    have ha (t : I) : A ⟨v t, h t⟩ = derivWithin v I t - f t :=
      eq_sub_iff_add_eq.mpr
        ((hd t t.property).choose_spec.derivWithin (hi t t.property)).symm
    refine ⟨⟨hb, hf, hdiff.continuousOn, fun t ht => he t ht⟩, h, ha, ?_⟩
    -- In graph coordinates the second component is the continuous difference v' - f.
    have emb := (graphTests A).2.2.2.1
    apply emb.continuous_iff.mpr
    change Continuous (fun t : I => (v t, A ⟨v t, h t⟩))
    simp only [ha]
    exact hdiff.continuousOn.domRestrict.prodMk
      (((hdiff.derivWithin (m := 0) hi (by simp)).continuousOn.sub hc).domRestrict)
  · constructor
    · intro hz
      have hx := (hz.2.2.2 0 ⟨le_rfl, b.coe_nonneg⟩).choose
      rwa [hz.2.1] at hx
    · intro hx
      exact (smooth_duhamel T b hb ⟨x, hx⟩ 0 contDiffOn_const).1

end FourVolumeAnalysis.AN09
