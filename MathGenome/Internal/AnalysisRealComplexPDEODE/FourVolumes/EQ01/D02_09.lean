import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D02_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DualGeneration
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.RealAutonomous
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D02_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Primitive

namespace FourVolumes.EQ01.D02_09
open Forms.Spec Triple.Spec OperatorForm.Spec MeasureTheory Set ExpandedFA.Semigroups
open Evolution
universe u v

set_option maxHeartbeats 800000 in
theorem roughOrbit : Spec.roughOrbit.{u,v} := by
  intro V _ _ _ H _ _ _ i a ha
  obtain ⟨_, _, X, n, h, c, e, _, _, _, _, S, hs, graph⟩ :=
    DualGeneration.generation i a ha
  refine ⟨X, n, h, c, e, S, hs, graph, ?_⟩
  intro T x f hf
  obtain ⟨α, hα, hc⟩ := ha.2
  refine ⟨RealAutonomous.solvability i T a 0 α hα (fun y => by simpa using hc y) x f hf, ?_⟩
  rintro p ⟨hd, he, r, hr, h0⟩
  refine ⟨r, hr, h0, ?_⟩
  let u : ℝ → V := p.ofLp.1
  let d : ℝ → Antidual ℝ V := p.ofLp.2
  let w := fun t => j i (r t)
  have hm : Time.timeMeasure T = volume.restrict (Icc 0 T.val) :=
    restrict_Ioo_eq_restrict_Icc
  let : IsFiniteMeasure (Time.timeMeasure T) := by
    rw [hm]
    exact isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hu : Integrable u (Time.timeMeasure T) := (Lp.memLp p.ofLp.1).integrable (by norm_num)
  have hd' : Integrable d (Time.timeMeasure T) := (Lp.memLp p.ofLp.2).integrable (by norm_num)
  have hf' : IntegrableOn f (Icc 0 T.val) := by
    unfold IntegrableOn
    rw [← hm]
    exact hf.integrable (by norm_num)
  have hw : ContinuousOn w (Icc 0 T.val) := (j i).continuous.comp_continuousOn hr.1
  have hw' : (fun t => J i (u t)) =ᵐ[Time.timeMeasure T] w := by
    filter_upwards [hr.2] with t ht
    exact congrArg (j i) ht.symm
  obtain ⟨k, hk⟩ := primitiveRepresentative T _ d ((J i).integrable_comp hu) hd' hd
  have hrep := hk.2.2.2 w hw hw'
  have hinit : j i x = k := by
    have hz := hrep (left_mem_Icc.mpr T.property.le)
    simpa [w, h0] using hz
  refine ⟨hw, (D02_02.primitive_equation S ⟨T.val,T.property.le⟩ T.property
    (j i x) f hf').2 w ⟨hw, ?_⟩⟩
  intro t ht
  have hle : volume.restrict (Ioc 0 t) ≤ Time.timeMeasure T := by
    rw [hm]
    apply Measure.restrict_mono _ le_rfl
    intro s hst
    exact ⟨hst.1.le, hst.2.trans ht.2⟩
  have hut := hu.mono_measure hle
  let z := ∫ s in Ioc 0 t, u s
  have hz : J i z = ∫ s in (0 : ℝ)..t, w s := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact ((J i).integral_comp_comm hut).symm.trans
      (integral_congr_ae (hw'.filter_mono (ae_mono hle)))
  have hforce : (∫ s in (0 : ℝ)..t, f s) = (∫ s in (0 : ℝ)..t, d s) + a z := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    have eq : (fun s => d s + a (u s)) =ᵐ[Time.timeMeasure T] f := he
    rw [← integral_congr_ae (eq.filter_mono (ae_mono hle)),
      integral_add (hd'.mono_measure hle) (a.integrable_comp hut), a.integral_comp_comm hut]
  have hg := (graph _ (-a z)).mpr ⟨z, hz, rfl⟩
  have hdom := LinearPMap.mem_domain_of_mem_graph hg
  refine ⟨hdom, ?_⟩
  have hval := (Generator S).mem_graph_snd_inj ((Generator S).mem_graph ⟨_, hdom⟩) hg rfl
  change w t = j i x + Generator S ⟨_, hdom⟩ + (∫ s in (0 : ℝ)..t, f s)
  rw [hval, hforce, hrep ht, hinit]
  abel

end FourVolumes.EQ01.D02_09
