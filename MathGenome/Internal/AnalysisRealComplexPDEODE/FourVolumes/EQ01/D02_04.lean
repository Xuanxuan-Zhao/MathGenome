import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D02_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.RealAutonomous
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D02_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D02_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Primitive

namespace FourVolumes.EQ01.D02_04
open Forms.Spec Triple.Spec Evolution.Expected MeasureTheory ExpandedFA.Semigroups Set
universe u v

theorem energyMild : Spec.energyMildType.{u,v} := by
  intro V H _ _ _ _ _ _ i T a ω α hα ha x f
  obtain ⟨S₀, hS₀, _⟩ := D02_01.generation i a α ω hα ha
  refine ⟨⟨S₀, hS₀⟩, fun hf => RealAutonomous.solvability i T a ω α hα ha x _
    ((j i).comp_memLp' hf), ?_⟩
  intro hdata S hS p hp r hr
  let : IsFiniteMeasure (Time.timeMeasure T) := by
    unfold Time.timeMeasure Time.timeInterval
    infer_instance
  have hf := hdata.elim (fun h => h.integrable (by norm_num)) id
  have hf' : IntegrableOn f (Icc 0 T.val) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact hf
  refine ⟨hr.1, (D02_02.primitive_equation S ⟨T.val, T.property.le⟩ T.property x f hf').2 r
    ⟨hr.1, ?_⟩⟩
  let u : ℝ → V := p.ofLp.1
  let d : ℝ → Antidual ℝ V := p.ofLp.2
  have hu : Integrable u (Time.timeMeasure T) :=
    (Lp.memLp p.ofLp.1).integrable (by norm_num)
  have hd : Integrable d (Time.timeMeasure T) :=
    (Lp.memLp p.ofLp.2).integrable (by norm_num)
  obtain ⟨c, _, _, _, uniq⟩ := primitiveRepresentative T _ d ((J i).integrable_comp hu) hd hp.1
  have rep : ∀ w, IsRepresentative i T u w →
      ∀ t ∈ Icc 0 T.val, j i (w t) = c + ∫ s in (0 : ℝ)..t, d s := by
    intro w hw t ht
    apply uniq (j i ∘ w) ((j i).continuous.comp_continuousOn hw.1) _ ht
    filter_upwards [hw.2] with s hs
    exact congrArg (j i) hs.symm
  obtain ⟨w, hw, hw0⟩ := hp.2.2
  have hc := rep w hw 0 ⟨le_rfl, T.property.le⟩
  simp only [hw0, intervalIntegral.integral_same, add_zero] at hc
  intro t ht
  change t ∈ Icc 0 T.val at ht
  have hm : volume.restrict (Ioc 0 t) ≤ Time.timeMeasure T := by
    unfold Time.timeMeasure Time.timeInterval
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  have hUt : i.val (∫ s in Ioc 0 t, u s) = ∫ s in Ioc 0 t, r s := by
    rw [← i.val.integral_comp_comm (hu.mono_measure hm)]
    apply integral_congr_ae
    filter_upwards [Filter.Eventually.filter_mono (ae_mono hm) hr.2] with s hs
    exact hs.symm
  have he : (∫ s in Ioc 0 t, d s + a (u s)) = ∫ s in Ioc 0 t, j i (f s) :=
    integral_congr_ae (Filter.Eventually.filter_mono (ae_mono hm) hp.2.1)
  rw [integral_add (hd.mono_measure hm) (a.integrable_comp (hu.mono_measure hm)),
    a.integral_comp_comm (hu.mono_measure hm), (j i).integral_comp_comm (hf.mono_measure hm)] at he
  have ht' := rep r hr t ht
  rw [← hc, intervalIntegral.integral_of_le ht.1] at ht'
  have hg : ((∫ s in Ioc 0 t, r s), x - r t + ∫ s in Ioc 0 t, f s) ∈
      (OperatorForm.Spec.part i a).graph := by
    refine (OperatorForm.mem_part_graph i a _ _).mpr ⟨_, hUt, ?_⟩
    rw [map_add, map_sub, ht', ← he]
    abel
  change ∃ h : (∫ s in (0 : ℝ)..t, r s) ∈ (GeneratorValue S).domain,
    r t = x + GeneratorValue S ⟨_, h⟩ + ∫ s in (0 : ℝ)..t, f s
  rw [hS, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  obtain ⟨⟨z, hz⟩, ez, ev⟩ := (OperatorForm.Spec.part i a).mem_graph_iff.mp hg
  change z = ∫ s in Ioc 0 t, r s at ez
  subst z
  refine ⟨hz, ?_⟩
  change r t = x + -(OperatorForm.Spec.part i a ⟨_, hz⟩) + _
  rw [ev]
  dsimp
  abel

end FourVolumes.EQ01.D02_04
