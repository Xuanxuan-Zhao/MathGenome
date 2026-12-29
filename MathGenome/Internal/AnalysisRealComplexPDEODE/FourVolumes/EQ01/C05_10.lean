import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_10
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith

open Filter Topology Metric Set
open scoped unitInterval NNReal
namespace FourVolumes.EQ01

private theorem localSolvability {𝕜 : Type} [RCLike 𝕜]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (F : I × X → Y) (D : I × X → X →L[𝕜] Y)
    (hF : Continuous F) (hD : Continuous D)
    (hd : ∀ t x, HasFDerivAt (fun y => F (t, y)) (D (t, x)) x)
    (s : I) (x : X) (hx : F (s, x) = 0)
    (e : X ≃L[𝕜] Y) (he : D (s, x) = e.toContinuousLinearMap) :
    ∀ᶠ t in 𝓝 s, ∃ y, F (t, y) = 0 := by
  let := NormedSpace.restrictScalars ℝ 𝕜 X
  let A := e.symm.toContinuousLinearMap
  let G (t : I) (v : X) := v - A (F (t, v))
  let B (p : I × X) := ContinuousLinearMap.id 𝕜 X - A.comp (D p)
  have dG (t : I) (v : X) : HasFDerivAt (G t) (B (t, v)) v :=
    (hasFDerivAt_id v).sub (A.hasFDerivAt.comp v (hd t v))
  have hB : Continuous B := continuous_const.sub (continuous_const.clm_comp hD)
  have hzero : B (s, x) = 0 := by
    ext v
    simp [B, he, A]
  have hsmall : {p | ‖B p‖ < 1 / 2} ∈ 𝓝 (s, x) :=
    hB.norm.continuousAt.eventually (gt_mem_nhds (by norm_num [hzero]))
  rw [nhds_prod_eq] at hsmall
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hsmall
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.mp hV
  have hG : Continuous (fun t => G t x) :=
    continuous_const.sub (A.continuous.comp (hF.comp (continuous_id.prodMk continuous_const)))
  have hcenter : ∀ᶠ t in 𝓝 s, dist (G t x) x < r / 2 :=
    (hG.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa [G, hx] using half_pos hr))
  filter_upwards [hU, hcenter] with t ht htx
  let K : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hL : LipschitzOnWith K (G t) (closedBall x r) := by
    apply (convex_closedBall x r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun v => B (t, v)) (fun v _ => (dG t v).hasFDerivWithinAt)
    intro v hv
    change ‖B (t, v)‖ ≤ (1 : ℝ) / 2
    exact le_of_lt (hUV (show (t, v) ∈ U ×ˢ V from ⟨ht, hrV hv⟩))
  have hxr := mem_closedBall_self (x := x) hr.le
  have hm : MapsTo (G t) (closedBall x r) (closedBall x r) := by
    intro v hv
    apply mem_closedBall.mpr
    have hl := hL.dist_le_mul v hv x hxr
    change dist (G t v) (G t x) ≤ (1 / 2 : ℝ) * dist v x at hl
    linarith [dist_triangle (G t v) (G t x) x, mem_closedBall.mp hv]
  have hc : ContractingWith K (hm.restrict _ _ _) :=
    ⟨by change (1 / 2 : ℝ) < 1; norm_num, fun v w => hL v.property w.property⟩
  obtain ⟨y, _, hy, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hc hxr (edist_ne_top _ _)
  refine ⟨y, e.symm.injective ?_⟩
  change y - e.symm (F (t, y)) = y at hy
  rw [map_zero]
  exact sub_eq_self.mp hy

theorem methodOfContinuity : Specs.methodOfContinuity := by
  intro 𝕜 _ X Y _ _ _ _ _ _ F D hF hD hd h0 hinv hseq
  let S : Set I := {t | ∃ x, F (t, x) = 0}
  have hclosed : IsClosed S := by
    apply IsSeqClosed.isClosed
    intro a t ha hat
    choose z hz using (show ∀ n, ∃ x, F (a n, x) = 0 from ha)
    obtain ⟨_, x, _, _, _, hx⟩ := hseq a z t hat hz
    exact ⟨x, hx⟩
  have hall : Icc (0 : I) 1 ⊆ S := by
    apply (hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0
    rintro s ⟨⟨x, hx⟩, _, hs⟩
    obtain ⟨e, he⟩ := hinv s hs x hx
    exact mem_nhdsWithin_of_mem_nhds (localSolvability F D hF hD hd s x hx e he)
  intro t
  exact hall (show t ∈ Icc (0 : I) 1 from ⟨t.property.1, t.property.2⟩)

end FourVolumes.EQ01
