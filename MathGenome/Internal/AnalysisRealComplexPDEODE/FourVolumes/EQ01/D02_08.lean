import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D02_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.RealAutonomous
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.StrongEquation
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FormContinuity

namespace FourVolumes.EQ01.D02_08
open MeasureTheory Triple OperatorForm Time
universe v w

theorem strongRegularity : Spec.strongRegularityType.{v,w} := by
  intro V H _ _ _ _ _ _ i a ha T x f hf
  constructor
  · obtain ⟨α, hα, hc⟩ := ha.2
    exact RealAutonomous.solvability i T a 0 α hα (fun y => by simpa using hc y)
      (i.val x) (fun t => j i (f t)) ((j i).comp_memLp' hf)
  intro p hp
  obtain ⟨hu, g, q, hg, hq, hd, he⟩ := StrongEquation.strongEquation i a ha T x f hf p hp
  have graph : ∀ᵐ t ∂timeMeasure T,
      (i.val (p.ofLp.1 t), f t - g t) ∈ (part i a).graph := by
    filter_upwards [he] with t ht
    rw [← ht.1, ← ht.2.2, add_sub_cancel_left]
    exact (q t).property
  obtain ⟨r, hr, hrep⟩ := FormContinuity.continuity i a ha T _ _ hu (hf.sub hg) graph
  have rep : IsRepresentative i T p.ofLp.1 (fun t => i.val (r t)) :=
    ⟨i.val.continuous.comp_continuousOn hr, hrep⟩
  obtain ⟨tr, _, unique, _⟩ := RealAutonomous.timeTrace i T
  let z : ↥(energySpace i T) := ⟨p, hp.1⟩
  have agree : ∀ u, IsRepresentative i T p.ofLp.1 u →
      ∀ t ∈ Set.Icc 0 T.val, i.val (r t) = u t := by
    intro u h t ht
    exact (unique z _ rep ⟨t, ht⟩).trans (unique z u h ⟨t, ht⟩).symm
  refine ⟨hu, g, q, r, hg, hq, hd, ?_, hr, ?_, agree⟩
  · filter_upwards [he, hrep] with t ht hrt
    exact ⟨ht.1, ht.2.1, ht.2.2, i.property.1 hrt⟩
  · obtain ⟨u, h, h0⟩ := hp.2.2
    exact i.property.1 ((agree u h 0 ⟨le_rfl, T.property.le⟩).trans h0)

end FourVolumes.EQ01.D02_08
