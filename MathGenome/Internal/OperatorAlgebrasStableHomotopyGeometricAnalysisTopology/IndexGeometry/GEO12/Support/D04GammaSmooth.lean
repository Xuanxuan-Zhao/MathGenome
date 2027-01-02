import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.D04GammaSmooth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Deturck

open scoped ContDiff Manifold
open Set
namespace IndexGeometry.GEO12.D04GammaSmooth
open Geometry RicciFlow Deturck TensorCalculus
variable {M : Manifold} {G : ℝ → RiemannianMetric M}

/-- Restore the fixed connection term in the smooth difference pairing. -/
private theorem pairing (hg : SmoothMetrics G univ) (a : M) (i j k : Fin M.dim) :
    Strip.RegularOn univ (Sobolev.chart a).source (fun p =>
      (G p.1).g p.2 (coordField a k p.2)
        (nabla (G p.1) (coordField a i) (coordField a j) p.2)) := by
  have ho := isOpen_extChartAt_source (I := M.model) a
  have hc (l : Fin M.dim) : VectorFieldOn M (Sobolev.chart a).source (coordField a l) :=
    Transport.Native.extend_smooth a (basis a l)
  have hf := hg _ ho _ _ (hc k) (nabla_smooth (G 0) ho (hc i) (hc j))
  apply ((Strip.slot_smooth uniqueDiffOn_univ hg (G 0) a i j k).add hf).congr
  intro p _
  simp only [Pi.add_apply, Gauge.slot, Gauge.B, map_sub, sub_add_cancel]

private theorem coordinates (hg : SmoothMetrics G univ) (a : M) (i j : Fin M.dim) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Model M) ∞
      (fun p : ℝ × M => components a p.2
        (nabla (G p.1) (coordField a i) (coordField a j) p.2))
      (univ ×ˢ (Sobolev.chart a).source) := by
  apply contMDiffOn_pi_module_iff.mpr
  intro l
  let V := fun p : ℝ × M => nabla (G p.1) (coordField a i) (coordField a j) p.2
  have hs : Strip.RegularOn univ (Sobolev.chart a).source (fun p =>
      ∑ k, OrdinaryJet.inv (G p.1) a l k p.2 * (G p.1).g p.2 (coordField a k p.2) (V p)) := by
    intro p hp
    exact ContMDiffWithinAt.sum fun k _ =>
      (Strip.inv_smooth hg a l k p hp).mul (pairing hg a i j k p hp)
  apply hs.congr
  intro p hp
  change coframe a l p.2 (V p) = _
  rw [OrdinaryJet.chart_dual (G p.1) a p.2 hp.2]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (_ * ·) ((G p.1).symm p.2 (V p) (coordField a k p.2))

theorem gamma_smooth : Spec.gamma_smooth := by
  intro M hM G hg a i j t q hq
  have hi := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hq).contMDiffAt
    ((MetricBundle.target_open hM a).mem_nhds hq)
  have hl : ContMDiffAt 𝓘(ℝ, ℝ × Model M) (𝓘(ℝ, ℝ).prod M.model) ∞
      (fun p : ℝ × Model M => (p.1, (Sobolev.chart a).symm p.2)) (t,q) :=
    contDiffAt_fst.contMDiffAt.prodMk (hi.comp (t,q) contDiffAt_snd.contMDiffAt)
  have hs := (coordinates hg a i j).contMDiffAt
    ((isOpen_univ.prod (isOpen_extChartAt_source (I := M.model) a)).mem_nhds
      (show (t, (Sobolev.chart a).symm q) ∈ univ ×ˢ (Sobolev.chart a).source from
        ⟨mem_univ _, (Sobolev.chart a).map_target hq⟩))
  exact (hs.comp (t,q) hl).contDiffAt

end IndexGeometry.GEO12.D04GammaSmooth
