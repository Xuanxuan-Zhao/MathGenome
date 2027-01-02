import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FiberBaseSlope
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

noncomputable section
open IndexGeometry.TOP05.BordismSpec Filter Asymptotics
open scoped Topology Manifold ContDiff
namespace IndexGeometry.TOP08.FiberBaseSlope
open NormalSpec NormalMapSpec FixedCollapseSpec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- A linear left inverse measures the displacement to first order. -/
private theorem remainder {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E}
    {L : E →L[ℝ] F} (h : HasFDerivAt f L z) (Q : F →L[ℝ] E)
    (hq : ∀ v, Q (L v) = v) :
    (fun w => f w - f z - L (Q (f w - f z))) =o[𝓝 z]
      (fun w => Q (f w - f z)) := by
  have hg := Q.hasFDerivAt.comp z h
  have e : (fun w => Q (f w - f z)) ~[𝓝 z] (fun w => w - z) := by
    change (fun w => Q (f w - f z) - (w - z)) =o[𝓝 z] (fun w => w - z)
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, hq, map_sub] using hg.isLittleO
  have hr := (h.sub (L.hasFDerivAt.comp z hg)).isLittleO
  apply IsLittleO.trans_isBigO _ e.isBigO_symm
  refine hr.congr_left fun w => ?_
  simp only [Function.comp_apply, Pi.sub_apply, sub_apply, ContinuousLinearMap.comp_apply,
    hq, sub_self, sub_zero, map_sub]
  abel

private theorem extend {E F S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace S]
    (L : E →L[ℝ] F) (v : S → E) (hv : Continuous v)
    (g : unitInterval × S → F) (hg : Continuous g) (h0 : ∀ u, g (0,u) = 0)
    (hr : ∀ u : S, (fun p : unitInterval × S => g p - L (p.1.val • v p.2))
      =o[𝓝 (0,u)] (fun p => p.1.val • v p.2)) :
    ∃ D : unitInterval × S → F, Continuous D ∧
      (∀ (t : unitInterval) u, g (t,u) = t.val • D (t,u)) ∧ ∀ u, D (0,u) = L (v u) := by
  let t : unitInterval × S → ℝ := fun p => p.1.val
  let w : unitInterval × S → E := fun p => v p.2
  let r := fun p => g p - L (t p • w p)
  have ht : Continuous t := continuous_subtype_val.comp continuous_fst
  have hw : Continuous w := hv.comp continuous_snd
  have cr : Continuous r := hg.sub (L.continuous.comp (ht.smul hw))
  refine ⟨fun p => (t p)⁻¹ • r p + L (w p), continuous_iff_continuousAt.mpr ?_, ?_, ?_⟩
  · rintro ⟨a,u⟩
    apply ContinuousAt.add _ (L.continuous.comp hw).continuousAt
    by_cases ha : a = 0
    · subst a
      have hb : (fun p => t p • w p) =O[𝓝 ((0 : unitInterval),u)] t := by
        simpa only [smul_eq_mul, mul_one] using
          (isBigO_refl t (𝓝 ((0 : unitInterval),u))).smul
            ((hw.continuousAt (x := ((0 : unitInterval),u))).tendsto.isBigO_one ℝ)
      have he : r =o[𝓝 ((0 : unitInterval),u)] t := (hr u).trans_isBigO hb
      change Tendsto _ _ (𝓝 ((t (0,u))⁻¹ • r (0,u)))
      rw [show t (0,u) = 0 from rfl, inv_zero, zero_smul]
      exact he.tendsto_inv_smul_nhds_zero
    · exact (ht.continuousAt.inv₀ (fun h => ha (Subtype.ext h))).smul cr.continuousAt
  · intro a u
    by_cases ha : a.val = 0
    · have : a = 0 := Subtype.ext ha
      rw [ha, zero_smul, this, h0]
    · change g (a,u) = a.val • (a.val⁻¹ • (g (a,u) - L (a.val • v u)) + L (v u))
      rw [smul_add, smul_inv_smul₀ ha, map_smul, sub_add_cancel]
  · intro u
    change (0 : ℝ)⁻¹ • r (0,u) + L (v u) = L (v u)
    simp

private theorem chart_remainder (M : GEO12.Manifold) {d : ℕ} (f : M → V d)
    (hf : Embedded M f) (x : M) (hx : x ∉ bd M)
    (L : V M.dim →L[ℝ] V d) (hl : ∀ v, L v = derivative M f x v)
    (Q : V d →L[ℝ] V M.dim) (hq : ∀ v, Q (L v) = v) :
    (fun w => f w - f x - L (Q (f w - f x))) =o[𝓝 x]
      (fun w => Q (f w - f x)) := by
  let c := extChartAt M.model x
  let F := writtenInExtChartAt M.model 𝓘(ℝ, V d) x f
  have hi := (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx
  have hd := ((hf.1 x).mdifferentiableAt (by simp)).hasMFDerivAt.2.hasFDerivAt
    (range_mem_nhds_isInteriorPoint hi)
  have hd' : HasFDerivAt F L (c x) := by
    convert hd using 1
    exact ContinuousLinearMap.ext hl
  have he : ∀ w ∈ c.source, F (c w) = f w := by
    intro w hw
    simp only [F, writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_apply,
      show (extChartAt M.model x).symm (c w) = w from c.left_inv hw]
    rfl
  have h0 := he x (mem_extChartAt_source x)
  apply ((remainder hd' Q hq).comp_tendsto (show ContinuousAt c x from continuousAt_extChartAt x).tendsto).congr'
  all_goals
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with w hw
    simp only [Function.comp_apply, he w hw, h0]

theorem base_slope : FiberBaseSlopeSpec.baseSlopeType := by
  intro X A n R hbd x b P ρ y _hρ hp hy hy0 hproj
  let C : V n →ₗ[ℝ] V R.M.dim :=
    { toFun := fun a j => a (Fin.cast R.dim j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let B : V n →L[ℝ] V R.M.dim :=
    ((tangentSpaceCastModel R.M.model x).toLinearEquiv.toLinearMap.comp
      (b.equivFun.symm.toLinearMap.comp C)).toContinuousLinearMap
  let L : V R.M.dim →L[ℝ] V R.b.ambient :=
    ((derivative R.M R.b.emb x).comp
      (tangentSpaceCastModel R.M.model x).symm.toLinearEquiv.toLinearMap).toContinuousLinearMap
  let Q := B.comp P.toContinuousLinearMap
  have hb : (C.comp (P.comp (derivative R.M R.b.emb x))) = b.equivFun.toLinearMap := by
    apply b.ext
    intro i
    funext j
    change P (derivative R.M R.b.emb x (b i)) (Fin.cast R.dim j) = b.equivFun (b i) j
    rw [hp, Module.Basis.equivFun_self, Pi.single_apply]
    simp [eq_comm]
  have hq : ∀ v, Q (L v) = v := by
    intro v
    change b.equivFun.symm ((C.comp (P.comp (derivative R.M R.b.emb x))) v) = _
    rw [hb]
    exact b.equivFun.symm_apply_apply v
  have hx : x ∉ bd R.M := by rw [hbd]; exact Set.notMem_empty _
  have hr := chart_remainder R.M R.b.emb R.b.regular x hx L (fun _ => rfl) Q hq
  let S := Convexity.StdSimplex ℝ (Fin (n+1))
  let v : S → V R.M.dim := fun u => B (ρ • center n u)
  have hc : Continuous (center n) := by
    have h := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous
    exact continuous_pi fun i => ((continuous_apply i.succ).comp h).sub continuous_const
  have hv : Continuous v := B.continuous.comp ((continuous_const (y := ρ)).smul hc)
  let g : unitInterval × S → V R.b.ambient := fun p => R.b.emb (y p) - R.b.emb x
  have hg : Continuous g := (R.b.regular.2.1.continuous.comp hy).sub continuous_const
  have h0 : ∀ u, g (0,u) = 0 := by intro u; simp [g, hy0]
  have he : ∀ p : unitInterval × S, Q (g p) = p.1.val • v p.2 := by
    rintro ⟨t,u⟩
    change B (P (g (t,u))) = t.val • B (ρ • center n u)
    rw [← map_smul]
    congr 1
    funext j
    simp only [g, hproj, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  obtain ⟨D,hD,hd,hz⟩ := extend L v hv g hg h0 (by
    intro u
    have ht : Tendsto y (𝓝 (0,u)) (𝓝 x) := by
      rw [← hy0 u]
      exact hy.continuousAt
    exact (hr.comp_tendsto ht).congr
      (fun p => congrArg (fun a => g p - L a) (he p)) he)
  refine ⟨D,hD,fun t u => sub_eq_iff_eq_add.mp (hd t u), fun u => ?_⟩
  rw [hz]
  simp only [v, map_smul]
  rfl

end IndexGeometry.TOP08.FiberBaseSlope
