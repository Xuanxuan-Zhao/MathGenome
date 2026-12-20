import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ConeCutoff
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.PseudoGauss
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AffineGeodesics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Geo0702.Causal.ConeCutoff

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData SmoothManifolds.MapData
open P202.ConnectionData P202.GeodesicData P202.ExponentialData
  P202.ExponentialJacobiData P202.MetricData
open _root_.Geo0701.PseudoMetricData.Specs (PseudoMetric IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
open Specs.Geo0702.Causal.ConeCutoff
open Set Filter Asymptotics
open scoped Topology

universe u

noncomputable abbrev cutoff : CutoffType.{u} := @Specs.Geo0702.Causal.ConeCutoff.cutoff
noncomputable abbrev gradient : GradientType.{u} := @Specs.Geo0702.Causal.ConeCutoff.gradient

private theorem scalar_flat (k : ℕ) :
    iteratedFDeriv ℝ k expNegInvGlue 0 = 0 := by
  have hc : Continuous (iteratedFDeriv ℝ k expNegInvGlue) :=
    expNegInvGlue.contDiff.continuous_iteratedFDeriv (n := (⊤ : ℕ∞)) (by simp)
  have hz : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by simp [closure_Iio]
  apply hc.continuousWithinAt.eq_const_of_mem_closure hz
  intro x hx
  have he : expNegInvGlue =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    exact expNegInvGlue.zero_of_nonpos (mem_Iio.mp hy).le
  rw [(he.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds]
  exact congrFun iteratedFDeriv_fun_zero x

private theorem scalar_comp_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : E → ℝ} {x : E} (he : ContDiffAt ℝ (⊤ : ℕ∞) e x) (hx : e x = 0) (k : ℕ) :
    iteratedFDeriv ℝ k (expNegInvGlue ∘ e) x = 0 := by
  rw [iteratedFDeriv_comp (expNegInvGlue.contDiff.contDiffAt) he (i := k) (by simp), hx]
  ext v
  simp [FormalMultilinearSeries.taylorComp, ftaylorSeries, scalar_flat]

/-- Cutting a smooth function down to an open set preserves smoothness when
all its derivatives vanish on the boundary under consideration. -/
private theorem smooth_piecewise_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {A W : Set E} (hA : IsOpen A) (hW : IsOpen W)
    (hf : ∀ x ∈ W, ContDiffAt ℝ (⊤ : ℕ∞) f x)
    (hflat : ∀ x ∈ W, x ∈ closure A → x ∉ A → ∀ k, iteratedFDeriv ℝ k f x = 0) :
    letI := Classical.decPred (· ∈ A)
    ∀ x ∈ W, ContDiffAt ℝ (⊤ : ℕ∞) (A.piecewise f 0) x ∧
      (x ∉ A → ∀ k, iteratedFDeriv ℝ k (A.piecewise f 0) x = 0) := by
  classical
  let g := A.piecewise f (0 : E → ℝ)
  let J := fun (k : ℕ) => A.piecewise (iteratedFDeriv ℝ k f) 0
  have hDJ (k : ℕ) (x : E) (hx : x ∈ W) :
      HasFDerivAt (J k)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ (J (k+1) x)) x := by
    by_cases hxa : x ∈ A
    · rw [show J (k+1) x = iteratedFDeriv ℝ (k+1) f x by simp [J, hxa]]
      have hder := congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (f := f) (n := k)) x
      rw [← (show _ = _ from hder : fderiv ℝ (iteratedFDeriv ℝ k f) x =
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ
          (iteratedFDeriv ℝ (k+1) f x))]
      refine ((hf x hx).differentiableAt_iteratedFDeriv (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k)).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [hA.mem_nhds hxa] with y hy
      simp [J, hy]
    have hz : J k x = 0 := by simp [J, hxa]
    rw [show J (k+1) x = 0 by simp [J, hxa],
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ).map_zero]
    by_cases hxc : x ∈ closure A
    · have hd := ((hf x hx).differentiableAt_iteratedFDeriv (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k)).hasFDerivAt
      rw [show fderiv ℝ (iteratedFDeriv ℝ k f) x = 0 by
        simp only [fderiv_iteratedFDeriv, Function.comp_apply, hflat x hx hxc hxa (k+1),
          LinearIsometryEquiv.map_zero]] at hd
      rw [hasFDerivAt_iff_isLittleO] at hd ⊢
      simp only [hz, hflat x hx hxc hxa k, zero_apply, sub_zero] at hd ⊢
      refine (IsBigO.of_bound' (Eventually.of_forall (fun y => ?_))).trans_isLittleO hd
      by_cases hy : y ∈ A <;> simp [J, hy]
    · apply (hasFDerivAt_const (c := (0 : E [×k]→L[ℝ] ℝ)) x).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
      have hn : y ∉ A := fun ha => hy (subset_closure ha)
      simp [J, hn]
  have hJ (k : ℕ) (x : E) (hx : x ∈ W) : iteratedFDeriv ℝ k g x = J k x := by
    induction k generalizing x with
    | zero =>
      ext v
      by_cases hxa : x ∈ A <;> simp [g, J, hxa, iteratedFDeriv_zero_apply]
    | succ k ih =>
      have he : iteratedFDeriv ℝ k g =ᶠ[𝓝 x] J k :=
        Filter.Eventually.mono (hW.mem_nhds hx) fun y hy => ih y hy
      have hd := (hDJ k x hx).congr_of_eventuallyEq he
      simp [iteratedFDeriv_succ_eq_comp_left, hd.fderiv]
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g W := by
    apply contDiffOn_of_differentiableOn
    intro k _ x hx
    have he : iteratedFDerivWithin ℝ k g W =ᶠ[𝓝 x] J k := by
      filter_upwards [hW.mem_nhds hx] with y hy
      rw [iteratedFDerivWithin_of_isOpen k hW hy, hJ k y hy]
    exact ((hDJ k x hx).congr_of_eventuallyEq he).differentiableAt.differentiableWithinAt
  intro x hx
  refine ⟨hg.contDiffAt (hW.mem_nhds hx), fun h k => ?_⟩
  rw [show A.piecewise f 0 = g from rfl, hJ k x hx]
  simp [J, h]

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)} {U : Set M}

private theorem future_timelike {g : LorentzMetric S} (o : TimeOrientation g)
    {p : M} {v : TangentSpace S p} (hv : v ∈ o.future p) :
    IsTimelike g.toPseudoMetric v := by
  obtain ⟨w, _, he⟩ := o.component p
  rw [he] at hv
  exact @connectedComponentIn_subset _ (fiberTopology S p) _ w v hv

private theorem radial_future (N : ConvexNormalNeighborhood C F U)
    {g : LorentzMetric S} (o : TimeOrientation g) (hC : IsLeviCivita g.toPseudoMetric C)
    (q y : U) (hy : y ∈ N.futureTimelikeLog o q) :
    N.radialVector q y ∈ o.future y := by
  let w : Phase S := ⟨q, N.log q y⟩
  let r := F.curve w
  let I := F.interval w
  have hmax := N.maximalFamily w
  have h0 : r 0 = w := hmax.2.1
  have h1 : 1 ∈ I.carrier := N.timeOne q q.property y y.property
  have ht : IsTimelike g.toPseudoMetric w.2 := future_timelike o hy
  have hc : w.2 ∈ o.futureCausal w.1 := ⟨@subset_closure _ (fiberTopology S q) _ _ hy, ht.1⟩
  have hd := Geo0702.Causal.AffineGeodesics.causal_direction o C hC I r hmax.2.2.1
    0 hmax.1 (Or.inl (show IsTimelike g.toPseudoMetric (r 0).2 from h0.symm ▸ ht)) 1 h1
  have hcf : (r 1).2 ∈ o.futureCausal (r 1).1 := hd.2.1.mpr (h0.symm ▸ hc)
  have hpy : (r 1).1 = y.val := (N.segment q q.property y y.property).2.1
  have hrad : N.radialVector q y = castTangent S hpy (r 1).2 := by
    unfold ConvexNormalNeighborhood.radialVector
    rw [Geo0702.Causal.PseudoGauss.terminal_velocity C F N.maximalFamily q _ h1]
  have hclosed : N.radialVector q y ∈ o.closedFuture y := by
    rw [hrad]
    have transport {p p' : M} (h : p = p') (v : TangentSpace S p)
        (hv : v ∈ o.closedFuture p) : castTangent S h v ∈ o.closedFuture p' := by
      subst p'
      exact hv
    exact transport hpy _ hcf.1
  obtain ⟨a, hpair, hfuture, _, hcone, _⟩ :=
    Geo0702.Causal.ConeAlgebra.adaptedCoordinates o y
  have hle := (hcone _).mp hclosed
  apply (hfuture _).mpr
  refine lt_of_le_of_ne hle fun he => ?_
  have hnegative := (Geo0702.Causal.PseudoGauss.energy g.toPseudoMetric hC N q y).1
  rw [hpair, real_inner_self_eq_norm_sq, he] at hnegative
  change _ = g.toPseudoMetric.form q w.2 w.2 at hnegative
  linarith [ht.2]

private theorem chart_cutoff (N : ConvexNormalNeighborhood C F U) (L : Spacetime S)
    (q y : U) (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
    (hy : y.val ∈ d.source) :
    let f := fun x : Euclidean n => cutoff N L q (d.symm ⟨x, mem_univ x⟩)
    ContDiffAt ℝ (⊤ : ℕ∞) f (d y).val ∧
    (y ∉ N.futureTimelikeLog L.timeOrientation q → ∀ k, iteratedFDeriv ℝ k f (d y).val = 0) ∧
    (y ∈ N.futureTimelikeLog L.timeOrientation q →
      f =ᶠ[𝓝 (d y).val] fun x : Euclidean n =>
        Real.exp (1 / N.logEnergy L.metric.toPseudoMetric q (d.symm ⟨x, mem_univ x⟩))) := by
  classical
  let g := L.metric.toPseudoMetric
  let o := L.timeOrientation
  let lift : Euclidean n → ModelSpace n .euclidean := fun x => ⟨x, mem_univ x⟩
  let inv := d.symm ∘ lift
  let x₀ := (d y).val
  let W := {x | lift x ∈ d.target ∧ inv x ∈ U}
  have hcLift : Continuous lift := continuous_id.subtype_mk _
  have hcInv (x : Euclidean n) (hx : lift x ∈ d.target) : ContinuousAt inv x :=
    (d.continuousAt_symm hx).comp hcLift.continuousAt
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (hcLift.continuousAt.eventually_mem (d.open_target.mem_nhds hx.1)).and
      ((hcInv x hx.1).eventually_mem (N.isOpen.mem_nhds hx.2))
  have hlift : lift x₀ = d y := Subtype.ext rfl
  have hi₀ : inv x₀ = y.val := by
    change d.symm (lift x₀) = y.val
    rw [hlift, d.left_inv hy]
  have hx₀ : x₀ ∈ W := ⟨hlift.symm ▸ d.map_source hy, hi₀.symm ▸ y.property⟩
  let K := selectedCoordinates S q
  let v := fun x => K (N.log q (inv x))
  have hv (x : Euclidean n) (hx : x ∈ W) : ContDiffAt ℝ (⊤ : ℕ∞) v x := by
    obtain ⟨B, hB, hxB, J, hJ, hEq⟩ :=
      (N.fiberSmooth q q.property).2.2.1 d hd (inv x) ⟨hx.2, d.map_target hx.1⟩
    change (d (inv x)).val ∈ B at hxB
    rw [show (d (inv x)).val = x by
      change (d (d.symm (lift x))).val = x
      rw [d.right_inv hx.1]]
      at hxB
    refine (hJ.contDiffAt (hB.mem_nhds hxB)).congr_of_eventuallyEq ?_
    filter_upwards [(hcInv x hx.1).eventually hEq, hW.mem_nhds hx] with z hz hzW
    change J (d (d.symm (lift z))).val = v z at hz
    rw [d.right_inv hzW.1] at hz
    exact hz.symm
  obtain ⟨a, hpair, hfuture, _, _, _⟩ := Geo0702.Causal.ConeAlgebra.adaptedCoordinates o q
  let b := (K.symm.trans a).toContinuousLinearEquiv.toContinuousLinearMap
  let z := fun x => b (v x)
  have hz (x : Euclidean n) (hx : x ∈ W) : ContinuousAt z x :=
    b.continuous.continuousAt.comp (hv x hx).continuousAt
  have hza (x : Euclidean n) : z x = a (N.log q (inv x)) := by
    change a (K.symm (K (N.log q (inv x)))) = _
    rw [LinearEquiv.symm_apply_apply]
  -- In adapted coordinates the future cone is the strict norm inequality.
  let A := {x | x ∈ W ∧ ‖(z x).2‖ < (z x).1}
  have hA : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact Filter.Eventually.and (hW.mem_nhds hx.1)
      (((hz x hx.1).snd.norm).eventually_lt (hz x hx.1).fst hx.2)
  have ha (x : Euclidean n) (hx : x ∈ W) :
      x ∈ A ↔ N.log q (inv x) ∈ o.future q := by
    change (_ ∧ _) ↔ _
    rw [hfuture, ← hza]
    exact and_iff_right hx
  let e := fun x => N.logEnergy g q (inv x)
  let B := ((g.form q).compl₁₂ K.symm.toLinearMap K.symm.toLinearMap).toContinuousBilinearMap
  have hB (x : Euclidean n) : B (v x) (v x) = e x := by
    change g.form q (K.symm (K (N.log q (inv x)))) (K.symm (K (N.log q (inv x)))) = _
    simp only [LinearEquiv.symm_apply_apply]
    rfl
  have he (x : Euclidean n) (hx : x ∈ W) : ContDiffAt ℝ (⊤ : ℕ∞) e x := by
    have h := (B.contDiff.comp_contDiffAt x (hv x hx)).clm_apply (hv x hx)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => (hB y).symm)
  let f := expNegInvGlue ∘ (fun x => -e x)
  have hf (x : Euclidean n) (hx : x ∈ W) : ContDiffAt ℝ (⊤ : ℕ∞) f x :=
    expNegInvGlue.contDiff.comp_contDiffAt x (he x hx).neg
  have hflat (x : Euclidean n) (hx : x ∈ W) (hc : x ∈ closure A) (hn : x ∉ A) :
      ∀ k, iteratedFDeriv ℝ k f x = 0 := by
    have hle : ‖(z x).2‖ ≤ (z x).1 := by
      by_contra! hh
      have H := ((hz x hx).fst.eventually_lt (hz x hx).snd.norm hh)
      obtain ⟨w, hw⟩ := mem_closure_iff_nhds.mp hc _ H
      exact (not_lt_of_gt hw.1) hw.2.2
    have heq : ‖(z x).2‖ = (z x).1 := le_antisymm hle (le_of_not_gt (fun h => hn ⟨hx, h⟩))
    -- Equality in the cone inequality gives zero radial energy.
    have he0 : e x = 0 := by
      change g.form q (N.log q (inv x)) (N.log q (inv x)) = 0
      rw [hpair, ← hza, real_inner_self_eq_norm_sq, heq]
      ring
    exact scalar_comp_flat (he x hx).neg (by simp [he0])
  let _ : DecidablePred (· ∈ A) := Classical.decPred _
  have hs := smooth_piecewise_zero hA hW hf hflat x₀ hx₀
  have hEquation : A.piecewise f 0 =ᶠ[𝓝 x₀] (fun x => cutoff N L q (inv x)) := by
    filter_upwards [hW.mem_nhds hx₀] with x hx
    by_cases h : x ∈ A
    · have hh := (ha x hx).mp h
      have hneg : e x < 0 := (future_timelike o hh).2
      rw [piecewise_eq_of_mem A f 0 h]
      have hscalar : ¬ -e x ≤ 0 := not_le.mpr (neg_pos.mpr hneg)
      simp [cutoff, Specs.Geo0702.Causal.ConeCutoff.cutoff, hh, f, expNegInvGlue, hscalar,
        e, g, o]
    · have hh : N.log q (inv x) ∉ o.future q := fun hh => h ((ha x hx).mpr hh)
      simp [Set.piecewise, h, cutoff, Specs.Geo0702.Causal.ConeCutoff.cutoff, o, hh]
  have hxa : x₀ ∈ A ↔ y ∈ N.futureTimelikeLog o q := by
    rw [ha x₀ hx₀, hi₀]
    rfl
  refine ⟨hs.1.congr_of_eventuallyEq hEquation.symm, fun h k => ?_, fun h => ?_⟩
  · exact ((hEquation.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds).symm.trans (hs.2 (fun ha => h (hxa.mp ha)) k)
  · filter_upwards [hA.mem_nhds (hxa.mpr h)] with x hx
    have hh := (ha x hx.1).mp hx
    change (if N.log q (inv x) ∈ o.future q then Real.exp (1 / e x) else 0) = _
    rw [ite_eq_left hh]
    rfl

theorem cutoff_properties : CutoffProperties.{u} := by
  classical
  intro n M _ S C F U N L hC q y
  let g := L.metric.toPseudoMetric
  let o := L.timeOrientation
  let P := N.radialVector q y
  let E := N.logEnergy g q y
  let c := -2 * Real.exp (1 / E) / E ^ 2
  have hpos : 0 < cutoff N L q y ↔ y ∈ N.futureTimelikeLog o q := by
    change 0 < (if N.log q y ∈ o.future q then Real.exp (1 / E) else 0) ↔
      N.log q y ∈ o.future q
    split <;> simp_all [Real.exp_pos]
  have hneg (hy : y ∈ N.futureTimelikeLog o q) : E < 0 := (future_timelike o hy).2
  have hgrad (hy : y ∈ N.futureTimelikeLog o q) : gradient N L q y = c • P := by
    change (if y ∈ N.futureTimelikeLog o q then c • P else 0) = _
    exact ite_eq_left hy
  refine ⟨hpos, ?_, ?_⟩
  · intro hy
    have hf := radial_future N o hC q y (hpos.mp hy)
    have hc : c < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) (sq_pos_of_ne_zero (hneg (hpos.mp hy)).ne)
    obtain ⟨a, hpair, hfuture, hpast, _, _⟩ := Geo0702.Causal.ConeAlgebra.adaptedCoordinates o y
    have hP := (hfuture P).mp hf
    have hG : gradient N L q y ∈ o.past y := by
      rw [hgrad (hpos.mp hy), hpast, map_smul]
      change c * (a P).1 < -‖c • (a P).2‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg hc, neg_mul, neg_neg]
      exact mul_lt_mul_of_neg_left hP hc
    refine ⟨hG, ?_⟩
    have hcoord := (hpast _).mp hG
    refine ⟨?_, ?_⟩
    · intro hzero
      change gradient N L q y = 0 at hzero
      rw [hzero, a.map_zero] at hcoord
      simp at hcoord
    · change g.form y (gradient N L q y) (gradient N L q y) < 0
      rw [hpair, real_inner_self_eq_norm_sq]
      have hlt : ‖(a (gradient N L q y)).2‖ < -(a (gradient N L q y)).1 := by linarith
      have hs := (sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hlt.le)).mpr hlt
      nlinarith
  · intro d hd hy
    let D := (tangentStructure S).fiberCoordinates.equiv d hd y hy
    let f := fun x : Euclidean n => cutoff N L q (d.symm ⟨x, mem_univ x⟩)
    let e := fun x : Euclidean n => N.logEnergy g q (d.symm ⟨x, mem_univ x⟩)
    let x₀ := (d y).val
    have he : e x₀ = E := by
      change N.logEnergy g q (d.symm ⟨(d y).val, mem_univ _⟩) = E
      rw [show (⟨(d y).val, mem_univ _⟩ : ModelSpace n .euclidean) = d y from Subtype.ext rfl,
        d.left_inv hy]
    obtain ⟨hs, hflat, heq⟩ := chart_cutoff N L q y d hd hy
    refine ⟨hs, hflat, ?_⟩
    by_cases h : y ∈ N.futureTimelikeLog o q
    · have hE := (Geo0702.Causal.PseudoGauss.energy g hC N q y).2 d hd hy
      have hInv : HasDerivAt (fun x : ℝ => x⁻¹) (-(E ^ 2)⁻¹) (e x₀) := by
        rw [he]
        exact hasDerivAt_inv (hneg h).ne
      have hdiff := hInv.exp.comp_hasFDerivAt x₀ hE
      rw [he] at hdiff
      have hh : (fun x : Euclidean n => Real.exp ((e x)⁻¹)) =ᶠ[𝓝 x₀] f := by
        simpa only [one_div] using (heq h).symm
      have hdiff' := hdiff.congr_of_eventuallyEq hh.symm
      convert hdiff' using 1
      ext v
      simp only [smul_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.comp_apply, hgrad h, map_smul, LinearMap.smul_apply, smul_eq_mul]
      dsimp [c]
      rw [one_div, div_eq_mul_inv]
      ring
    · have hZ : gradient N L q y = 0 := by
        change (if y ∈ N.futureTimelikeLog o q then c • P else 0) = _
        exact ite_eq_right h
      have hder : fderiv ℝ f x₀ = 0 := by
        ext v
        have hz := congrArg (fun A : Euclidean n [×1]→L[ℝ] ℝ => A (fun _ => v)) (hflat h 1)
        simpa [iteratedFDeriv_one_apply] using hz
      have hf := (hs.differentiableAt (by simp)).hasFDerivAt
      rw [hder] at hf
      simpa [hZ] using hf

theorem center_flatness : CenterFlatness.{u} := by
  intro n M _ S C F U N L q d hd hq k
  have hlog := (Geo0702.Causal.PseudoGauss.log_differential_at_center N q d hd hq).1
  have hn : q ∉ N.futureTimelikeLog L.timeOrientation q := fun h =>
    (future_timelike L.timeOrientation h).1 hlog
  exact (chart_cutoff N L q q d hd hq).2.1 hn k

end Geo0702.Causal.ConeCutoff
