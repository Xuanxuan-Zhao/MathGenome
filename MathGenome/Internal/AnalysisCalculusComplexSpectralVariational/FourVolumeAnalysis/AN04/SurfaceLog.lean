import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SurfaceLog
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.ExpCover
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SurfaceTopology
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open D12Complex.Surfaces Set Filter
open scoped Topology
universe u

namespace FourVolumeAnalysis.AN04

theorem surfaceLog : Specs.FourVolumeAnalysis.AN04.surfaceLog_type.{u} := by
  intro X _ _ S f hf hn
  let : LocallyPathConnectedSpace X := (surfaceConnectivity S).1
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  obtain ⟨L, ⟨_, hL⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (⟨f, hf.1⟩ : C(X, ℂ)) (a₀ := a) (Complex.exp_log (hn a)) hn
  have hlog (x : X) : Complex.exp (L x) = f x := congrFun hL x
  refine ⟨L, ⟨L.continuous, ?_⟩, hlog⟩
  intro e he
  refine ⟨e.val.open_target, ?_⟩
  intro z hz
  let x := e.val.symm z
  obtain ⟨r, B, hr, _, _, _, _, hu, hp⟩ := exp_logSheets (f x) (hn x)
  have hx : L x ∈ Complex.exp ⁻¹' Metric.ball (f x) r := by
    rw [mem_preimage, hlog]
    exact Metric.mem_ball_self hr
  rw [← hu] at hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  obtain ⟨ho, hb, _, _, hi, _⟩ := hp k
  have hc : ContinuousAt (L ∘ e.val.symm) z :=
    L.continuous.continuousAt.comp (e.val.symm.continuousAt hz)
  have hd := hb.2 (f x) (Metric.mem_ball_self hr)
  apply (hd.comp z ((hf.2 e he).2 z hz)).congr_of_eventuallyEq
  filter_upwards [hc (ho.1.mem_nhds hk)] with w hw
  simp only [Function.comp_apply, ← hlog (e.val.symm w)]
  exact (hi hw).symm

theorem surfaceSqrt : Specs.FourVolumeAnalysis.AN04.surfaceSqrt_type.{u} := by
  intro X _ _ S f hf hn
  obtain ⟨L, hL, hlog⟩ := surfaceLog hf hn
  refine ⟨fun x => Complex.exp (L x / 2), ⟨(hL.1.div_const 2).cexp, ?_⟩, ?_⟩
  · intro e he
    exact ⟨e.val.open_target, fun z hz => (((hL.2 e he).2 z hz).div_const 2).cexp⟩
  · intro x
    rw [sq, ← Complex.exp_add, add_halves, hlog]

end FourVolumeAnalysis.AN04
