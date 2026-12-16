import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.MaskData
import Mathlib.Probability.Independence.InfinitePi

namespace ShiftLimits.Questions.MaskData

open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev PrimeIndex := Specs.ShiftLimits.Questions.MaskData.PrimeIndex

abbrev Residue := Specs.ShiftLimits.Questions.MaskData.Residue
abbrev Residues := Specs.ShiftLimits.Questions.MaskData.Residues
abbrev Sample := Specs.ShiftLimits.Questions.MaskData.Sample

noncomputable abbrev residueLaw := Specs.ShiftLimits.Questions.MaskData.residueLaw
noncomputable abbrev residuesLaw := Specs.ShiftLimits.Questions.MaskData.residuesLaw
noncomputable abbrev uniformLaw := Specs.ShiftLimits.Questions.MaskData.uniformLaw
noncomputable abbrev law := Specs.ShiftLimits.Questions.MaskData.law

instance law_isProbabilityMeasure : IsProbabilityMeasure law :=
  inferInstanceAs (IsProbabilityMeasure (residuesLaw.prod uniformLaw))

abbrev survives := Specs.ShiftLimits.Questions.MaskData.survives
noncomputable abbrev count := Specs.ShiftLimits.Questions.MaskData.count
noncomputable abbrev expectation := Specs.ShiftLimits.Questions.MaskData.expectation
noncomputable abbrev c := Specs.ShiftLimits.Questions.MaskData.c

theorem residueLaw_singleton (p : PrimeIndex) (a : Residue p) :
    residueLaw p {a} = (↑(p.val ^ 2) : ℝ≥0∞)⁻¹ := by
  change uniformOn Set.univ {a} = _
  rw [uniformOn_univ, Measure.count_singleton, ZMod.card, one_div]

theorem map_fst_law : law.map Prod.fst = residuesLaw := by
  change (residuesLaw.prod uniformLaw).map Prod.fst = residuesLaw
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem map_snd_law : law.map Prod.snd = uniformLaw := by
  change (residuesLaw.prod uniformLaw).map Prod.snd = uniformLaw
  rw [Measure.map_snd_prod, measure_univ, one_smul]

theorem map_eval_law (p : PrimeIndex) :
    law.map (fun ω : Sample => ω.1 p) = residueLaw p := by
  rw [show (fun ω : Sample => ω.1 p) = (fun r : Residues => r p) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply p) measurable_fst, map_fst_law]
  exact Measure.infinitePi_map_eval residueLaw p

theorem iIndepFun_residues :
    iIndepFun (fun (p : PrimeIndex) (ω : Sample) => ω.1 p) law := by
  have h : ∀ p : PrimeIndex, Measurable (fun ω : Sample => ω.1 p) :=
    fun p => (measurable_pi_apply p).comp measurable_fst
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map h).2
  change law.map Prod.fst = Measure.infinitePi (fun p => law.map (fun ω : Sample => ω.1 p))
  rw [map_fst_law]
  simp only [map_eval_law]
  rfl

theorem indepFun_residues_uniform :
    IndepFun (Prod.fst : Sample → Residues) (Prod.snd : Sample → ℝ) law :=
  indepFun_prod (μ := residuesLaw) (ν := uniformLaw) measurable_id measurable_id

end ShiftLimits.Questions.MaskData
