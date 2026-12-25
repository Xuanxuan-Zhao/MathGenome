import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C05_08
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_FiniteDefect
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_IdealExhaustion
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_IdealAngles
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false

namespace JointGeometry.AngularDefect

open AngularDefectSpecs Filter KleinTriangleSpecs
open IdealExhaustionSpecs (barycenter contractedVertex)
open scoped Topology

theorem angularDefect : angularDefectType := by
  intro S g hg hchart T
  obtain ⟨F, hvertex, hfinite, _, _, _, hfactor⟩ := IdealExhaustion.finiteExhaustion T
  have hvertices (i : Fin 3) :
      Tendsto (fun n => (F n).vertex i) atTop (𝓝 (T.vertex i)) := by
    have h :
        Continuous (fun t : ℝ => AffineMap.lineMap (barycenter T) (T.vertex i) t) := by
      simp only [AffineMap.lineMap_apply_module']
      exact (continuous_id.smul continuous_const).add continuous_const
    simpa only [hvertex, contractedVertex, Function.comp_def, AffineMap.lineMap_apply_one]
      using (h.tendsto 1).comp hfactor
  have hangles := IdealAngles.angle_tendsto atTop F T
    (Eventually.of_forall hfinite) hvertices
  have hsum : Tendsto (fun n => ∑ i : Fin 3, angle (F n) i) atTop
      (𝓝 (∑ i : Fin 3, angle T i)) :=
    tendsto_finsetSum _ (fun i _ => hangles i)
  have hdefect : Tendsto (fun n => Real.pi - ∑ i : Fin 3, angle (F n) i) atTop
      (𝓝 (Real.pi - ∑ i : Fin 3, angle T i)) :=
    tendsto_const_nhds.sub hsum
  have hcompact (n : ℕ) := FiniteDefect.finiteDefect g hg hchart (F n) (hfinite n)
  have hnonneg : 0 ≤ Real.pi - ∑ i : Fin 3, angle T i := by
    apply ge_of_tendsto' hdefect
    intro n
    rw [← (hcompact n).2]
    exact ENNReal.toReal_nonneg
  have harea : Tendsto (fun n => area g hg (F n)) atTop
      (𝓝 (ENNReal.ofReal (Real.pi - ∑ i : Fin 3, angle T i))) := by
    refine (ENNReal.tendsto_ofReal hdefect).congr (fun n => ?_)
    rw [← (hcompact n).2, ENNReal.ofReal_toReal (hcompact n).1.ne]
  have heq := tendsto_nhds_unique (IdealExhaustion.areaExhaustion g hg hchart T F hvertex) harea
  rw [heq]
  exact ⟨ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal hnonneg⟩

theorem allIdealArea : allIdealAreaType := by
  intro S g hg hchart T hideal
  obtain ⟨hfinite, hdefect⟩ := angularDefect g hg hchart T
  have hzero (i : Fin 3) : angle T i = 0 := by
    simp [angle, hideal i]
  have hreal : (area g hg T).toReal = Real.pi := by
    simpa only [hzero, Finset.sum_const_zero, sub_zero] using hdefect
  rw [← ENNReal.ofReal_toReal hfinite.ne, hreal]

end JointGeometry.AngularDefect
