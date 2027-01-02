import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StrongUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Star
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Homomorphisms

namespace IndexGeometry.AN10.StrongUnit
open Filter Topology
open scoped CStarAlgebra
universe u v w

theorem strongConvergence : Spec.StrongConvergence.{u,v,w} := by
  intro A _ H _ _ _ π hπ ι _ _ _ e he
  have hnorm (i : ι) : ‖π (e i)‖ ≤ 1 :=
    (C02.Homomorphisms.quotientAndControl.2.1 A (H →L[ℂ] H) π (e i)).trans
      (he.1 i).2.2
  have hspan (y : H) (hy : y ∈ Submodule.span ℂ
      {z : H | ∃ (a : A) (x : H), π a x = z}) :
      Tendsto (fun i => π (e i) y) atTop (𝓝 y) := by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, x, rfl⟩ := hz
      have hc : Continuous (fun b : A => π b x) := by fun_prop
      have ht := (hc.tendsto a).comp (he.2 a (Set.mem_univ a)).1
      simpa only [Function.comp_def, map_mul, mul_apply_eq_comp] using ht
    | zero => simp
    | add a b _ _ ha hb => simpa only [map_add] using ha.add hb
    | smul r a _ ha => simpa only [map_smul] using ha.const_smul r
  intro x
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hπ x) (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hspan y hy) (ε / 3) (by positivity)] with i hi
  have hle : dist (π (e i) x) (π (e i) y) ≤ dist x y :=
    ((π (e i)).dist_le_opNorm x y).trans (mul_le_of_le_one_left dist_nonneg (hnorm i))
  apply lt_of_le_of_lt (dist_triangle4 _ (π (e i) y) y _)
  rw [dist_comm y x]
  linarith

end IndexGeometry.AN10.StrongUnit
