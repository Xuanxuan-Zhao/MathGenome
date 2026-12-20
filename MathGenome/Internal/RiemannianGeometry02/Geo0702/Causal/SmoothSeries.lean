import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.SmoothSeries
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Models
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.FunctionSeries

set_option autoImplicit false

namespace Geo0702.Causal.SmoothSeries

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.PartitionData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.CovectorData
open Specs.Geo0702.Causal.SmoothSeries (ambientChart)
open Set Filter Function
open scoped Topology BigOperators Nat ContDiff

universe u

private theorem smooth_sum_on_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : IsOpen V) (f : ℕ → E → ℝ)
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) V)
    (hbound : ∀ (k : ℕ) x, x ∈ V → ∃ W ∈ 𝓝 x, W ⊆ V ∧
      ∃ b : ℕ → ℝ, Summable b ∧
        ∀ᶠ j in atTop, ∀ y ∈ W, ‖iteratedFDerivWithin ℝ k (f j) V y‖ ≤ b j) :
    let F := fun x => ∑' j, f j x
    ContDiffOn ℝ ∞ F V ∧ ∀ k : ℕ,
      (∀ x ∈ V, HasSum (fun j => iteratedFDerivWithin ℝ k (f j) V x)
        (iteratedFDerivWithin ℝ k F V x)) ∧
      TendstoLocallyUniformlyOn
        (fun t : Finset ℕ => fun x => ∑ j ∈ t, iteratedFDerivWithin ℝ k (f j) V x)
        (iteratedFDerivWithin ℝ k F V) atTop V := by
  let D := fun k j => iteratedFDerivWithin ℝ k (f j) V
  let L := fun k x => ∑' j, D k j x
  have hs (k : ℕ) (x : E) (hx : x ∈ V) : Summable (fun j => D k j x) := by
    obtain ⟨W, hW, _, b, hb, h⟩ := hbound k x hx
    exact .of_norm_bounded_eventually hb (Nat.cofinite_eq_atTop ▸
      (h.mono fun j hj => hj x (mem_of_mem_nhds hW)))
  have hu (k : ℕ) : TendstoLocallyUniformlyOn
      (fun t : Finset ℕ => fun x => ∑ j ∈ t, D k j x) (L k) atTop V := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro x hx
    obtain ⟨W, hW, _, b, hb, h⟩ := hbound k x hx
    exact ⟨W, mem_nhdsWithin_of_mem_nhds hW,
      tendstoUniformlyOn_tsum_of_cofinite_eventually hb (Nat.cofinite_eq_atTop ▸ h)⟩
  let C := fun k => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ
  have hd (k : ℕ) (x : E) (hx : x ∈ V) :
      HasFDerivAt (L k) (C k (L (k + 1) x)) x := by
    have hder j y (hy : y ∈ V) :
        HasFDerivAt (D k j) (C k (D (k + 1) j y)) y := by
      have hdif := (hf j).differentiableOn_iteratedFDerivWithin
        (m := k) (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k) hV.uniqueDiffOn y hy
      have H := (hdif.differentiableAt (hV.mem_nhds hy)).hasFDerivAt
      rw [← fderivWithin_of_mem_nhds (hV.mem_nhds hy),
        fderivWithin_iteratedFDerivWithin] at H
      exact H
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn (l := atTop) (g := L k)
      (g' := fun y => C k (L (k + 1) y)) hV
      (f := fun t : Finset ℕ => fun y => ∑ j ∈ t, D k j y)
      (f' := fun t : Finset ℕ => fun y => C k (∑ j ∈ t, D (k + 1) j y)) ?_ ?_ ?_ hx
    · exact (C k).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hu (k + 1))
    · intro t y hy
      change HasFDerivAt _ ((C k).toLinearEquiv (∑ j ∈ t, D (k + 1) j y)) y
      rw [map_sum]
      exact HasFDerivAt.fun_sum fun j _ => hder j y hy
    · intro y hy
      exact (hs k y hy).hasSum
  let F := fun x => ∑' j, f j x
  have hL (k : ℕ) : EqOn (iteratedFDerivWithin ℝ k F V) (L k) V := by
    induction k with
    | zero =>
      intro x _
      simp only [iteratedFDerivWithin_zero_eq_comp, comp_apply, L, D, F]
      exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.map_tsum)
    | succ k ih =>
      intro x hx
      rw [iteratedFDerivWithin_succ_eq_comp_left, comp_apply, fderivWithin_congr' ih hx,
        (hd k x hx).hasFDerivWithinAt.fderivWithin (hV.uniqueDiffOn x hx)]
      exact (C k).symm_apply_apply _
  refine ⟨?_, fun k => ⟨fun x hx => hL k hx ▸ (hs k x hx).hasSum, ?_⟩⟩
  · apply (contDiffOn_iff_continuousOn_differentiableOn hV.uniqueDiffOn).2
    refine ⟨fun k _ => ?_, fun k _ => ?_⟩
    · apply ContinuousOn.congr _ (hL k)
      apply (hu k).continuousOn
      exact .of_forall fun t => continuousOn_finsetSum _ fun j _ =>
        (hf j).continuousOn_iteratedFDerivWithin (by simp) hV.uniqueDiffOn
    · apply DifferentiableOn.congr _ (hL k)
      exact fun x hx => (hd k x hx).differentiableAt.differentiableWithinAt
  · exact (hu k).congr_right (hL k).symm


section Charts

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

private theorem scalar_smooth_in_chart {S : SmoothManifold n .euclidean M} {f : M → ℝ}
    (hf : ScalarSmooth S.smoothStructure.val f) (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val) :
    ContDiffOn ℝ ∞ (f ∘ (ambientChart e).symm) (ambientChart e).target := by
  let c := ambientChart e
  intro x hx
  have hp : c.symm x ∈ e.source := c.map_target hx
  obtain ⟨U, hU, hxU, G, hG, hEq⟩ := (hf (c.symm x)).2 e he hp
  have hv : (e (c.symm x)).val = x := c.right_inv hx
  change (e (c.symm x)).val ∈ U at hxU
  rw [hv] at hxU
  have hcomp : ContinuousAt c.symm x := c.symm.continuousAt hx
  have hE : (fun y => G y 0) =ᶠ[𝓝 x] f ∘ c.symm := by
    filter_upwards [hcomp.eventually hEq, c.open_target.mem_nhds hx] with y hy hyt
    have hval : (e (c.symm y)).val = y := c.right_inv hyt
    change G (e (c.symm y)).val = (fun _ : Fin 1 => f (c.symm y)) at hy
    rw [hval] at hy
    exact congrFun hy 0
  exact (((contDiffOn_pi.mp hG 0).contDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq
    hE.symm).contDiffWithinAt

private theorem chart_transition (S : SmoothManifold n .euclidean M)
    {e d : ModelChart n .euclidean M} (he : e ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val) :
    let J := (ambientChart e).symm.trans (ambientChart d)
    ContDiffOn ℝ ∞ J J.source := by
  dsimp only
  let J := (ambientChart e).symm.trans (ambientChart d)
  intro x hx
  let mk := fun y : Euclidean n => (⟨y, Set.mem_univ y⟩ : ModelSpace n .euclidean)
  have hmem (y : Euclidean n) (hy : y ∈ J.source) :
      mk y ∈ (e.symm.trans d).source := by
    exact hy
  obtain ⟨U, hU, hxU, G, hG, hEq⟩ :=
    (S.smoothStructure.property.1.2 e he d hd).1 (mk x) (hmem x hx)
  have hE : G =ᶠ[𝓝 x] J := by
    filter_upwards [hU.mem_nhds hxU, J.open_source.mem_nhds hx] with y hy hy'
    exact hEq (mk y) (hmem y hy') hy
  exact ((hG.contDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq hE.symm).contDiffWithinAt

private theorem scalar_smooth_of_charts {S : SmoothManifold n .euclidean M} {f : M → ℝ}
    (hf : Continuous f)
    (hcharts : ∀ e ∈ S.smoothStructure.val,
      ContDiffOn ℝ ∞ (f ∘ (ambientChart e).symm) (ambientChart e).target) :
    ScalarSmooth S.smoothStructure.val f := by
  intro p
  refine ⟨(continuous_pi fun _ => hf).continuousAt, fun e he hp => ?_⟩
  let c := ambientChart e
  refine ⟨c.target, c.open_target, c.map_source hp, fun x (_ : Fin 1) => f (c.symm x),
    contDiffOn_pi.mpr (fun _ => hcharts e he), ?_⟩
  filter_upwards [c.open_source.mem_nhds hp] with y hy
  exact congrArg (fun z => fun _ : Fin 1 => f z) (c.left_inv hy)

private noncomputable def geom (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

private theorem geom_pos (j : ℕ) : 0 < geom j := by
  unfold geom
  positivity

private theorem summable_geom : Summable geom :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem compact_norm_bound {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {L : Set E} (hL : IsCompact L) {f : E → F} (hf : ContinuousOn f L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ L, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hL.bddAbove_image hf.norm
  exact ⟨max B 0, le_max_right _ _, fun x hx => (hB (mem_image_of_mem _ hx)).trans
    (le_max_left _ _)⟩

/-- Finite compact chart covers of the prescribed exhaustion supply countably
many derivative bounds. Include earlier covers when choosing each coefficient. -/
private theorem choose_weights (S : SmoothManifold n .euclidean M)
    (K : ℕ → Set M) (hK : ∀ j, IsCompact (K j)) (hcover : (⋃ j, interior (K j)) = univ)
    (u : ℕ → M → ℝ) (hu : ∀ j, ScalarSmooth S.smoothStructure.val (u j)) :
    ∃ (a : ℕ → ℝ), (∀ j, 0 < a j ∧ a j ≤ geom j) ∧
      ∀ p : M, ∃ e ∈ S.smoothStructure.val, ∃ L : Set (Euclidean n),
        let c := ambientChart e
        IsCompact L ∧ L ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ interior L ∧
        ∃ m : ℕ, ∀ j k, m ≤ j → k ≤ j → ∀ x ∈ L,
          ‖iteratedFDerivWithin ℝ k (fun y => a j * u j (c.symm y)) c.target x‖ ≤ geom j := by
  classical
  choose e he hep using S.smoothStructure.property.1.1
  let c := fun p => ambientChart (e p)
  have hex p : ∃ L : Set (Euclidean n),
      IsCompact L ∧ c p p ∈ interior L ∧ L ⊆ (c p).target :=
    exists_compact_subset (c p).open_target ((c p).map_source (hep p))
  choose L hLc hLint hLt using hex
  let V := fun p => (c p).symm '' interior (L p)
  have hVo p : IsOpen (V p) :=
    (c p).symm.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans (hLt p))
  have hpV p : p ∈ V p := ⟨c p p, hLint p, (c p).left_inv (hep p)⟩
  have hfin m := (hK m).elim_finite_subcover V hVo
    (show K m ⊆ ⋃ p, V p from fun p _ => mem_iUnion.mpr ⟨p, hpV p⟩)
  choose cover hcov using hfin
  let U := fun j => (Finset.range (j + 1)).biUnion cover
  have hloc j p := scalar_smooth_in_chart (hu j) (e p) (he p)
  have hb j p k := compact_norm_bound (hLc p) <|
    ((hloc j p).continuousOn_iteratedFDerivWithin (m := k)
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k).le (c p).open_target.uniqueDiffOn).mono (hLt p)
  choose B hB0 hB using hb
  let A := fun j => 1 + ∑ p ∈ U j, ∑ k ∈ Finset.range (j + 1), B j p k
  have hA j : 1 ≤ A j := le_add_of_nonneg_right <|
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun k _ => hB0 j p k
  have hApos j : 0 < A j := zero_lt_one.trans_le (hA j)
  let a := fun j => geom j / A j
  refine ⟨a, fun j => ⟨div_pos (geom_pos j) (hApos j), div_le_self (geom_pos j).le (hA j)⟩, ?_⟩
  intro p
  have hp : p ∈ ⋃ j, interior (K j) := hcover.symm ▸ mem_univ p
  obtain ⟨m, hm⟩ := mem_iUnion.mp hp
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hcov m (interior_subset hm))
  obtain ⟨hqm, hqV⟩ := mem_iUnion.mp hq
  obtain ⟨x, hx, hxp⟩ := hqV
  have hxt := hLt q (interior_subset hx)
  have hps : p ∈ (c q).source := hxp ▸ (c q).map_target hxt
  have hpx : c q p ∈ interior (L q) := by rwa [← hxp, (c q).right_inv hxt]
  refine ⟨e q, he q, L q, hLc q, hLt q, hps, hpx, m, ?_⟩
  intro j k hmj hkj y hy
  have hqu : q ∈ U j := Finset.mem_biUnion.mpr
    ⟨m, Finset.mem_range_succ_iff.mpr hmj, hqm⟩
  have hkr := Finset.mem_range_succ_iff.mpr hkj
  have hBA : B j q k ≤ A j := calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), B j q i :=
      Finset.single_le_sum (fun i _ => hB0 j q i) hkr
    _ ≤ ∑ p ∈ U j, ∑ i ∈ Finset.range (j + 1), B j p i :=
      Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun i _ => hB0 j p i) hqu
    _ ≤ A j := le_add_of_nonneg_left zero_le_one
  change ‖iteratedFDerivWithin ℝ k (a j • (u j ∘ (c q).symm)) (c q).target y‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply
    ((hloc j q).contDiffWithinAt (hLt q hy) |>.of_le
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k).le)
      (c q).open_target.uniqueDiffOn (hLt q hy), norm_smul,
      Real.norm_of_nonneg (div_pos (geom_pos j) (hApos j)).le]
  calc
    _ ≤ a j * A j := mul_le_mul_of_nonneg_left ((hB j q k y hy).trans hBA)
      (div_pos (geom_pos j) (hApos j)).le
    _ = geom j := div_mul_cancel₀ _ (hApos j).ne'

/-- A bound in a selected chart gives local summable bounds in any
overlapping chart by the higher chain rule. -/
private theorem chart_bounds (S : SmoothManifold n .euclidean M)
    (u : ℕ → M → ℝ) (hu : ∀ j, ScalarSmooth S.smoothStructure.val (u j)) {a : ℕ → ℝ}
    (ha : ∀ p : M, ∃ e ∈ S.smoothStructure.val, ∃ L : Set (Euclidean n),
      let c := ambientChart e
      IsCompact L ∧ L ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ interior L ∧
      ∃ m : ℕ, ∀ j k, m ≤ j → k ≤ j → ∀ x ∈ L,
        ‖iteratedFDerivWithin ℝ k (fun y => a j * u j (c.symm y)) c.target x‖ ≤ geom j)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val) :
    let c := ambientChart e
    ∀ (k : ℕ) x, x ∈ c.target → ∃ W ∈ 𝓝 x, W ⊆ c.target ∧
      ∃ b : ℕ → ℝ, Summable b ∧ ∀ᶠ j in atTop, ∀ y ∈ W,
        ‖iteratedFDerivWithin ℝ k (fun z => a j * u j (c.symm z)) c.target y‖ ≤ b j := by
  dsimp only
  let c := ambientChart e
  intro k x hx
  obtain ⟨d, hd, L, _, hLt, hps, hpL, m, hm⟩ := ha (c.symm x)
  let d' := ambientChart d
  let J := c.symm.trans d'
  have hJ : ContDiffOn ℝ ∞ J J.source := chart_transition S he hd
  let V := J.source ∩ J ⁻¹' interior L
  have hVo : IsOpen V := J.isOpen_inter_preimage isOpen_interior
  have hxV : x ∈ V := ⟨⟨hx, hps⟩, hpL⟩
  obtain ⟨P, hPc, hxP, hPV⟩ := exists_compact_subset hVo hxV
  have hPJ : P ⊆ J.source := hPV.trans inter_subset_left
  have hJy : MapsTo J J.source d'.target := fun y hy => d'.map_source hy.2
  have hb i := compact_norm_bound hPc <|
    (hJ.continuousOn_iteratedFDerivWithin (m := i)
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl i).le J.open_source.uniqueDiffOn).mono hPJ
  choose B hB0 hB using hb
  let C := 1 + ∑ i ∈ Finset.range (k + 1), B i
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hB0 i)
  refine ⟨P, mem_interior_iff_mem_nhds.mp hxP, fun y hy => (hPJ hy).1,
    fun j => (k ! * C ^ k) * geom j, summable_geom.mul_left _, ?_⟩
  filter_upwards [eventually_ge_atTop (max m k)] with j hj y hy
  let g := fun z => a j * u j (d'.symm z)
  have hg : ContDiffOn ℝ ∞ g d'.target :=
    contDiffOn_const.mul (scalar_smooth_in_chart (hu j) d hd)
  have hEq : EqOn (g ∘ J) (fun z => a j * u j (c.symm z)) J.source := by
    intro z hz
    change a j * u j (d'.symm (d' (c.symm z))) = _
    have hz' : c.symm z ∈ d'.source := hz.2
    rw [d'.left_inv hz']
  have hyJ := hPJ hy
  have hyc : y ∈ c.target := hyJ.1
  rw [iteratedFDerivWithin_of_isOpen k c.open_target hyc,
    ← iteratedFDerivWithin_of_isOpen k J.open_source hyJ]
  rw [← iteratedFDerivWithin_congr hEq hyJ k]
  have H := norm_iteratedFDerivWithin_comp_le hg hJ
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k).le
    d'.open_target.uniqueDiffOn J.open_source.uniqueDiffOn hJy hyJ
    (C := geom j) (D := C)
    (fun i hi => hm j i (le_trans (le_max_left _ _) hj)
      (hi.trans ((le_max_right _ _).trans hj)) (J y) (interior_subset (hPV hy).2))
    (fun i hi hik => calc
      _ ≤ B i := hB i y hy
      _ ≤ C := (Finset.single_le_sum (fun i _ => hB0 i)
        (Finset.mem_range_succ_iff.mpr hik)).trans (le_add_of_nonneg_left zero_le_one)
      _ ≤ C ^ i := le_self_pow₀ hC (by omega))
  convert H using 1
  ring

/-- For a scalar function, the intrinsic differential is the chart Jacobian
paired with the coordinates of the tangent derivation. -/
private theorem eval_dFunction {S : SmoothManifold n .euclidean M}
    {p : M} {e : ModelChart n .euclidean M} (hp : p ∈ e.source)
    (coords : Fin n → SmoothGerm S p)
    (hcoords : ∀ (v : TangentSpace S p) (g : SmoothGerm S p) (G : Euclidean n → ℝ),
      GermChartExtension S p e g G →
      v.val g = ∑ i, v.val (coords i) * fderiv ℝ G (e p).val (Pi.single i 1))
    (f : M → ℝ) (hf : ScalarSmooth S.smoothStructure.val f)
    (hchart : ContDiffOn ℝ ∞ (f ∘ (ambientChart e).symm) (ambientChart e).target)
    (v : TangentSpace S p) :
    let c := ambientChart e
    dFunction S f hf p v = ∑ i, v.val (coords i) *
      fderivWithin ℝ (f ∘ c.symm) c.target (c p) (Pi.single i 1) := by
  let c := ambientChart e
  have hx : c p ∈ c.target := c.map_source hp
  have hG : GermChartExtension S p e (functionGerm S f hf p) (f ∘ c.symm) := by
    refine ⟨⟨c.target, c.open_target, hx, hchart⟩, ?_⟩
    change Filter.Germ.ofFun _ = Filter.Germ.ofFun f
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [c.open_source.mem_nhds hp] with y hy
    exact congrArg f (c.left_inv hy)
  change v.val (functionGerm S f hf p) = _
  rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds hx)]
  exact hcoords v _ _ hG

end Charts

theorem positive_smooth_series : Specs.Geo0702.Causal.SmoothSeries.PositiveSmoothSeries := by
  classical
  intro n M inst S K _ hK hcover u hu hu₁
  obtain ⟨a, ha, hlocal⟩ := choose_weights S K hK hcover u hu
  let F := fun p => ∑' j, a j * u j p
  have hnorm j p : ‖a j * u j p‖ ≤ geom j := by
    rw [norm_mul, Real.norm_of_nonneg (ha j).1.le]
    exact (mul_le_of_le_one_right (ha j).1.le (hu₁ j p)).trans (ha j).2
  have hFcont : Continuous F :=
    continuous_tsum (fun j => continuous_const.mul (continuous_iff_continuousAt.mpr
      fun p => (continuous_apply (0 : Fin 1)).continuousAt.comp (hu j p).1))
      summable_geom hnorm
  have hchart e he := smooth_sum_on_open (ambientChart e).open_target
    (fun j x => a j * u j ((ambientChart e).symm x))
    (fun j => contDiffOn_const.mul (scalar_smooth_in_chart (hu j) e he))
    (chart_bounds S u hu hlocal e he)
  have hF : ScalarSmooth S.smoothStructure.val F :=
    scalar_smooth_of_charts hFcont (fun e he => (hchart e he).1)
  refine ⟨a, ha, hF, (fun p => .of_norm_bounded summable_geom (fun j => hnorm j p)),
    (fun e he => (hchart e he).2), ?_⟩
  intro p v
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨coords, _, _, _, _, _, hcoords⟩ := SmoothManifolds.coordinate_tangent_model S p e he hp
  let c := ambientChart e
  have hx : c p ∈ c.target := c.map_source hp
  have hxu : UniqueDiffWithinAt ℝ c.target (c p) := c.open_target.uniqueDiffOn (c p) hx
  have H := ((hchart e he).2 1).1 (c p) hx
  have Heval (w : Euclidean n) :
      HasSum (fun j => a j * fderivWithin ℝ (u j ∘ c.symm) c.target (c p) w)
        (fderivWithin ℝ (F ∘ c.symm) c.target (c p) w) := by
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Euclidean n) ℝ (fun _ => w)
    have h := ev.hasSum H
    change HasSum (fun j => iteratedFDerivWithin ℝ 1 (a j • (u j ∘ c.symm))
      c.target (c p) (fun _ => w))
      (iteratedFDerivWithin ℝ 1 (F ∘ c.symm) c.target (c p) (fun _ => w)) at h
    simpa only [iteratedFDerivWithin_one_apply hxu, fderivWithin_const_smul_field _ hxu,
      smul_apply, smul_eq_mul] using h
  have Hsum := hasSum_sum (s := Finset.univ) fun i _ =>
    (Heval (Pi.single i 1)).mul_left (v.val (coords i))
  rw [eval_dFunction hp coords hcoords F hF (hchart e he).1 v]
  convert Hsum using 1
  ext j
  rw [eval_dFunction hp coords hcoords (u j) (hu j) (scalar_smooth_in_chart (hu j) e he) v,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Geo0702.Causal.SmoothSeries
