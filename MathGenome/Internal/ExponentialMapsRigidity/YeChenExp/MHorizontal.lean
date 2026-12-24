import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MHorizontal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Geometry
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ElementaryMaps
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.FinCases

noncomputable section

open Complex Set Function MeasureTheory Filter
open scoped ENNReal Topology

namespace YeChenExp

abbrev leftHalfPlane := Specs.YeChenExp.MHorizontal.leftHalfPlane
abbrev horizontalStretch := Specs.YeChenExp.MHorizontal.horizontalStretch
abbrev horizontalChartDomain := Specs.YeChenExp.MHorizontal.horizontalChartDomain
abbrev HorizontalChart := Specs.YeChenExp.MHorizontal.HorizontalChart
abbrev HorizontalChart.w := @Specs.YeChenExp.MHorizontal.HorizontalChart.w
abbrev HorizontalChart.B := @Specs.YeChenExp.MHorizontal.HorizontalChart.B

theorem horizontalStretch_coordinates :
    Specs.YeChenExp.MHorizontal.horizontalStretch_coordinates_type := by
  intro h N w
  change (horizontalStretch h N w).re = _ ∧ (horizontalStretch h N w).im = _
  simp [Specs.YeChenExp.MHorizontal.horizontalStretch, Complex.mul_re, Complex.mul_im]

theorem horizontalStretch_fixed :
    Specs.YeChenExp.MHorizontal.horizontalStretch_fixed_type := by
  intro h N w hw
  obtain ⟨hre, him⟩ := horizontalStretch_coordinates h N w
  exact Complex.ext (by simpa [hw] using hre) him

private theorem leftHalfPlane_open : IsOpen leftHalfPlane :=
  isOpen_lt Complex.continuous_re continuous_const

private theorem unitDisk_open : IsOpen unitDisk := Metric.isOpen_ball

private theorem zero_mem_unitDisk : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one

private theorem planeCharts_iff {U : Set ℂ} {g : ℂ → ℂ} :
    HolomorphicInChartsOn planeCharts planeCharts U g ↔ D12Complex.HolomorphicOn U g := by
  constructor
  · rintro ⟨hU, _, H⟩
    refine ⟨hU, fun z hz => ?_⟩
    obtain ⟨c, hc, d, hd, _, _, W, hW, _, _, _, hh⟩ := H z hz
    have hc' : c = PartialEquiv.refl ℂ := hc
    have hd' : d = PartialEquiv.refl ℂ := hd
    subst c
    subst d
    exact hh.2 z hW
  · intro H
    refine ⟨H.1, fun z hz => (H.2 z hz).continuousAt.continuousWithinAt, ?_⟩
    intro z hz
    exact ⟨PartialEquiv.refl ℂ, rfl, PartialEquiv.refl ℂ, rfl, mem_univ _, mem_univ _,
      U, hz, (fun y hy => ⟨hy, mem_univ _⟩), subset_univ _,
      (fun y _ => mem_univ _), H⟩

private theorem pair_cover {U V : Set ℂ} {p q : ℂ → ℂ}
    (H : D12Complex.BiholomorphicPair U V p q) : PlaneHolomorphicCover U V p := by
  obtain ⟨hp, hq, hmap, hback, hleft, hright⟩ := H
  have hpC : ContinuousOn p U := fun z hz => (hp.2 z hz).continuousAt.continuousWithinAt
  have hqC : ContinuousOn q V := fun z hz => (hq.2 z hz).continuousAt.continuousWithinAt
  let e : U ≃ₜ V :=
    { toFun := hmap.restrict p U V
      invFun := hback.restrict q V U
      left_inv := fun y => Subtype.ext (hleft y.property)
      right_inv := fun y => Subtype.ext (hright y.property)
      continuous_toFun := hpC.mapsToRestrict hmap
      continuous_invFun := hqC.mapsToRestrict hback }
  refine ⟨hq.1, planeCharts_iff.mpr hp, ⟨hmap, e.surjective, ?_⟩, ?_⟩
  · change IsCoveringMap e
    have hid : IsCoveringMap (id : V → V) := by
      intro y
      apply IsEvenlyCovered.to_isEvenlyCovered_preimage
        (I := PUnit.{1})
      refine ⟨inferInstance, univ, mem_univ _, isOpen_univ, by simp, ?_⟩
      exact ⟨(Homeomorph.setCongr (preimage_univ (f := (id : V → V)))).trans
        (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩
    exact hid.comp_homeomorph e
  · intro z hz
    exact ⟨U, V, q, hz, hp.1, Subset.rfl, Subset.rfl, hmap, hback, hleft, hright,
      planeCharts_iff.mpr hq⟩

private theorem leftHalfPlane_pair (x : ℂ) (hx : x ∈ leftHalfPlane) :
    ∃ p q, D12Complex.BiholomorphicPair unitDisk leftHalfPlane p q ∧
      p 0 = x ∧ ‖deriv p 0‖ = 2 * (-x.re) := by
  have hx' : x.re < 0 := hx
  let d : ℝ := -x.re
  have hd : 0 < d := neg_pos.mpr hx'
  have hdC : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  let v : ℂ := (x.im : ℂ) * I
  let L : ℂ → ℂ := fun u => v + (d : ℂ) * I * u
  let A : ℂ → ℂ := fun z => -I * (z - v) / (d : ℂ)
  have hLA (z : ℂ) : L (A z) = z := by
    dsimp only [L, A]
    rw [← mul_div_assoc]
    have he : (d : ℂ) * I * (-I * (z - v)) = (d : ℂ) * (z - v) := by
      linear_combination (-(d : ℂ) * (z - v)) * Complex.I_sq
    rw [he, mul_div_cancel_left₀ _ hdC]
    ring
  have hAL (u : ℂ) : A (L u) = u := by
    dsimp [L, A]
    field_simp
    linear_combination (-(d : ℂ) * u) * Complex.I_sq
  have hL : MapsTo L D12Complex.upperHalfPlane leftHalfPlane := by
    intro u hu
    change 0 < u.im at hu
    change (L u).re < 0
    simpa [L, v, Complex.mul_re, Complex.mul_im] using mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd) hu
  have hA : MapsTo A leftHalfPlane D12Complex.upperHalfPlane := by
    intro z hz
    change z.re < 0 at hz
    change 0 < (A z).im
    simpa [A, v, Complex.div_ofReal, Complex.mul_im] using div_pos (neg_pos.mpr hz) hd
  have hLd (u : ℂ) : HasDerivAt L ((d : ℂ) * I) u := by
    simpa [L] using ((hasDerivAt_id u).const_mul ((d : ℂ) * I)).const_add v
  have hAd (z : ℂ) : DifferentiableAt ℂ A z :=
    ((differentiableAt_id.sub_const v).const_mul (-I)).div_const _
  have hcay := D12Complex.ElementaryMaps.cayley_biholomorphicPair
  change D12Complex.BiholomorphicPair D12Complex.upperHalfPlane D12Complex.unitDisk
    D12Complex.cayley D12Complex.cayleyInverse at hcay
  have hUD : D12Complex.unitDisk = unitDisk := by
    ext z
    change ‖z‖ < 1 ↔ z ∈ Metric.ball (0 : ℂ) 1
    simp [Metric.mem_ball, dist_zero_right]
  rw [hUD] at hcay
  obtain ⟨hc, hc', hcm, hc'm, hcl, hcr⟩ := hcay
  refine ⟨L ∘ D12Complex.cayleyInverse, D12Complex.cayley ∘ A,
    ⟨⟨unitDisk_open, fun z hz => (hLd _).differentiableAt.comp z (hc'.2 z hz)⟩,
     ⟨leftHalfPlane_open, fun z hz => (hc.2 _ (hA hz)).comp z (hAd z)⟩,
     hL.comp hc'm, hcm.comp hA, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    change D12Complex.cayley (A (L (D12Complex.cayleyInverse z))) = z
    rw [hAL]
    exact hcr hz
  · intro z hz
    change L (D12Complex.cayleyInverse (D12Complex.cayley (A z))) = z
    rw [hcl (hA hz), hLA]
  · change L (D12Complex.cayleyInverse 0) = x
    apply Complex.ext <;> simp [D12Complex.cayleyInverse, L, v, d, Complex.mul_re, Complex.mul_im]
  · have hci : HasDerivAt D12Complex.cayleyInverse (2 * I) 0 := by
      convert ((hasDerivAt_id (0 : ℂ)).const_add 1 |>.const_mul I).div
        ((hasDerivAt_id (0 : ℂ)).const_sub 1) (by simp) using 1
      · funext z
        simp [D12Complex.cayleyInverse, mul_add]
      · simp
        ring
    rw [((hLd _).comp 0 hci).deriv]
    simp [d, abs_of_neg hx']
    ring


private theorem leftHalfPlane_convex : Convex ℝ leftHalfPlane :=
  convex_halfSpace_lt Complex.reLm.isLinear 0

private theorem pointed_cover_inverse {x : ℂ} (hx : x ∈ leftHalfPlane) {p : ℂ → ℂ}
    (hp : PointedDiskCover planeCharts leftHalfPlane x p) :
    ∃ q, D12Complex.HolomorphicOn leftHalfPlane q ∧ MapsTo q leftHalfPlane unitDisk ∧
      q x = 0 ∧ RightInvOn q p leftHalfPlane := by
  classical
  obtain ⟨⟨_, _, ⟨hpMap, _, cov⟩, hlocal⟩, hp0⟩ := hp
  let π := hpMap.restrict p unitDisk leftHalfPlane
  let a : leftHalfPlane := ⟨x, hx⟩
  let o : unitDisk := ⟨0, zero_mem_unitDisk⟩
  have hπ : π o = a := Subtype.ext hp0
  let : ContractibleSpace leftHalfPlane := leftHalfPlane_convex.contractibleSpace ⟨x, hx⟩
  let : LocallyPathConnectedSpace leftHalfPlane := leftHalfPlane_open.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, _⟩ :=
    cov.existsUnique_continuousMap_lifts (ContinuousMap.id leftHalfPlane) a o hπ
  have hcomp (z : leftHalfPlane) : π (F z) = z := congrFun hF z
  let : ContractibleSpace unitDisk :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, zero_mem_unitDisk⟩
  have hinv : (F : leftHalfPlane → unitDisk) ∘ π = id := by
    apply cov.eq_of_comp_eq (F.continuous.comp cov.continuous) continuous_id _ o
    · change F (π o) = o
      rwa [hπ]
    · funext z
      exact hcomp (π z)
  have hinj : InjOn p unitDisk := by
    intro z hz w hw eq
    have he : π ⟨z, hz⟩ = π ⟨w, hw⟩ := Subtype.ext eq
    have hleft : LeftInverse F π := congrFun hinv
    exact congrArg Subtype.val (hleft.injective he)
  let q : ℂ → ℂ := fun z => if hz : z ∈ leftHalfPlane then (F ⟨z, hz⟩ : ℂ) else 0
  have hqMap : MapsTo q leftHalfPlane unitDisk := by
    intro z hz
    simp [q, hz]
  have hqInv : RightInvOn q p leftHalfPlane := by
    intro z hz
    rw [show q z = (F ⟨z, hz⟩ : ℂ) by simp [q, hz]]
    exact congrArg Subtype.val (hcomp ⟨z, hz⟩)
  refine ⟨q, ⟨leftHalfPlane_open, ?_⟩, hqMap, ?_, hqInv⟩
  · intro z hz
    obtain ⟨W, Z, g, hW, _, hWU, hZV, hpW, hgZ, _, hgp, hg⟩ :=
      hlocal (q z) (hqMap hz)
    have hzZ : z ∈ Z := hqInv hz ▸ hpW hW
    have hg' := planeCharts_iff.mp hg
    apply (hg'.2 z hzZ).congr_of_eventuallyEq
    filter_upwards [hg'.1.mem_nhds hzZ] with w hw
    exact hinj (hqMap (hZV hw)) (hWU (hgZ hw)) ((hqInv (hZV hw)).trans (hgp hw).symm)
  · simpa [q, hx] using congrArg Subtype.val hF0

/-- The explicit pointed disk chart bounds the density used in the shared path metric. -/
private theorem leftHalfPlane_density_le {x : ℂ} (hx : x ∈ leftHalfPlane) :
    hyperbolicDensity leftHalfPlane x ≤ 1 / (-x.re) := by
  classical
  have hx' : x.re < 0 := hx
  have hcomponent : connectedComponentIn leftHalfPlane x = leftHalfPlane :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (leftHalfPlane_convex.isPreconnected.subset_connectedComponentIn hx Subset.rfl)
  obtain ⟨p, q, hpair, hp0, hpder⟩ := leftHalfPlane_pair x hx
  have hex : ∃ g, IsOpen leftHalfPlane ∧
      PointedDiskCover planeCharts (connectedComponentIn leftHalfPlane x) x g := by
    rw [hcomponent]
    exact ⟨p, leftHalfPlane_open, pair_cover hpair, hp0⟩
  let g := pointedDiskCover leftHalfPlane x
  have hg : PointedDiskCover planeCharts leftHalfPlane x g := by
    have h : PointedDiskCover planeCharts (connectedComponentIn leftHalfPlane x) x g := by
      change PointedDiskCover planeCharts (connectedComponentIn leftHalfPlane x) x
        (if h : ∃ p, IsOpen leftHalfPlane ∧
          PointedDiskCover planeCharts (connectedComponentIn leftHalfPlane x) x p
          then Classical.choose h else 0)
      rw [dite_eq_left hex]
      exact (Classical.choose_spec hex).2
    rwa [hcomponent] at h
  obtain ⟨r, hr, hrMap, hr0, hrInv⟩ := pointed_cover_inverse hx hg
  have hrp0 : (r ∘ p) 0 = 0 := by simp [hp0, hr0]
  have hrpDer : DifferentiableOn ℂ (r ∘ p) unitDisk :=
    fun z hz => ((hr.2 _ (hpair.2.2.1 hz)).comp z (hpair.1.2 z hz)).differentiableWithinAt
  have hSchwarz : ‖deriv (r ∘ p) 0‖ ≤ 1 := by
    apply Complex.norm_deriv_le_one_of_mapsTo_ball (R := 1) hrpDer _ zero_lt_one
    rw [hrp0]
    exact fun z hz => Metric.ball_subset_closedBall ((hrMap.comp hpair.2.2.1) hz)
  have hgDer := (planeCharts_iff.mp hg.1.2.1).2 0 zero_mem_unitDisk
  have hrpDer0 := hrpDer 0 zero_mem_unitDisk
  have hEq : g ∘ (r ∘ p) =ᶠ[𝓝 (0 : ℂ)] p := by
    filter_upwards [unitDisk_open.mem_nhds zero_mem_unitDisk] with z hz
    exact hrInv (hpair.2.2.1 hz)
  have hgDer' : DifferentiableAt ℂ g ((r ∘ p) 0) := hrp0.symm ▸ hgDer
  have hchain := hgDer'.hasDerivAt.comp 0
    (hrpDer0.differentiableAt (unitDisk_open.mem_nhds zero_mem_unitDisk)).hasDerivAt
  rw [hrp0] at hchain
  have hnorm : ‖deriv p 0‖ = ‖deriv g 0‖ * ‖deriv (r ∘ p) 0‖ := by
    rw [← hEq.deriv_eq, hchain.deriv, norm_mul]
  have hbound : 2 * (-x.re) ≤ ‖deriv g 0‖ := by
    rw [← hpder, hnorm]
    exact mul_le_of_le_one_right (norm_nonneg _) hSchwarz
  have hgpos : 0 < ‖deriv g 0‖ := (mul_pos (by norm_num) (neg_pos.mpr hx')).trans_le hbound
  change 2 / ‖deriv g 0‖ ≤ 1 / (-x.re)
  apply (div_le_div_iff₀ hgpos (neg_pos.mpr hx')).2
  simpa using hbound


set_option maxHeartbeats 450000 in
private theorem leftHalfPlane_distance_neg_le {N : ℝ} (hN : 1 ≤ N) :
    hyperbolicDistance leftHalfPlane (-1) (-(N : ℂ)) ≤ ENNReal.ofReal (Real.log N) := by
  let u : ℝ → ℝ := fun t => 1 + (N - 1) * t
  let v : ℝ → ℂ := fun t => -((u t : ℝ) : ℂ)
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, 0 < u t := fun t ht =>
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hN) ht.1)
  let γ : Path (-1 : ℂ) (-(N : ℂ)) :=
    { toFun := fun t => v t
      continuous_toFun := by dsimp [v, u]; fun_prop
      source' := by simp [v, u]
      target' := by simp [v, u]; ring }
  have heq : EqOn γ.extend v (Icc (0 : ℝ) 1) := by
    intro t ht
    rw [γ.extend_apply ht]
    rfl
  have hγ : PiecewiseC1 γ := by
    refine ⟨1, (fun i => (i.val : ℝ)), ?_, by simp, by simp, ?_⟩
    · intro i j hij
      exact Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    · intro i
      fin_cases i
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.zero_add, Nat.cast_zero, Nat.cast_one]
      rw [contDiffOn_congr heq]
      have huSmooth : ContDiff ℝ 1 u := by dsimp [u]; fun_prop
      have hv : ContDiff ℝ 1 v := (Complex.ofRealCLM.contDiff.comp huSmooth).neg
      exact hv.contDiffOn
  have hrange : range γ ⊆ leftHalfPlane := by
    rintro z ⟨t, rfl⟩
    change (v t).re < 0
    simpa [v] using neg_lt_zero.mpr (hu (t : ℝ) t.property)
  have huder (t : ℝ) : HasDerivAt u (N - 1) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (N - 1)).const_add 1
  have hvder (t : ℝ) : HasDerivAt v (-((N - 1 : ℝ) : ℂ)) t :=
    (huder t).ofReal_comp.neg
  let speed : ℝ → ℝ := fun t => (N - 1) / u t
  have hspeed : ContinuousOn speed (Icc (0 : ℝ) 1) :=
    continuousOn_const.div (by dsimp [u]; fun_prop) (fun t ht => (hu t ht).ne')
  have hlength : hyperbolicLength leftHalfPlane γ ≤
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (speed t) := by
    change (∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (hyperbolicDensity leftHalfPlane (γ.extend t) * ‖deriv γ.extend t‖)) ≤ _
    rw [← restrict_Ioo_eq_restrict_Icc]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    have he : γ.extend =ᶠ[𝓝 t] v := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz using heq (Ioo_subset_Icc_self hz)
    have hm : v t ∈ leftHalfPlane := by simpa [v, leftHalfPlane,
      Specs.YeChenExp.MHorizontal.leftHalfPlane] using neg_lt_zero.mpr (hu t ht')
    have hnorm : ‖-((N - 1 : ℝ) : ℂ)‖ = N - 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hN)]
    apply ENNReal.ofReal_le_ofReal
    rw [heq ht', he.deriv_eq, (hvder t).deriv, hnorm]
    calc
      _ ≤ (1 / (-(v t).re)) * (N - 1) :=
        mul_le_mul_of_nonneg_right (leftHalfPlane_density_le hm) (sub_nonneg.mpr hN)
      _ = speed t := by simp [v, speed, div_eq_mul_inv, mul_comm]
  have hint : IntervalIntegrable speed volume 0 1 :=
    hspeed.intervalIntegrable_of_Icc zero_le_one
  have hFTC : (∫ t in (0 : ℝ)..1, speed t) = Real.log N := by
    have hd (t) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (Real.log ∘ u) (speed t) t := by
      rw [uIcc_of_le zero_le_one] at ht
      convert (Real.hasDerivAt_log (hu t ht).ne').comp t
        (huder t) using 1
      simp [speed, div_eq_mul_inv, mul_comm]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp [u]
  have hIntegral : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (speed t)) =
      ENNReal.ofReal (Real.log N) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hspeed.integrableOn_Icc]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hFTC]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact div_nonneg (sub_nonneg.mpr hN) (hu t ht).le
  have hdist : hyperbolicDistance leftHalfPlane (-1) (-(N : ℂ)) ≤
      hyperbolicLength leftHalfPlane γ := by
    unfold hyperbolicDistance Specs.YeChenExp.Geometry.hyperbolicDistance
    let paths := {p : Path (-1 : ℂ) (-(N : ℂ)) // PiecewiseC1 p ∧ range p ⊆ leftHalfPlane}
    exact iInf_le (fun p : paths => hyperbolicLength leftHalfPlane p.val) ⟨γ, hγ, hrange⟩
  exact hdist.trans (hlength.trans_eq hIntegral)

theorem horizontalChartDomain_neg_mem :
    Specs.YeChenExp.MHorizontal.horizontalChartDomain_neg_mem_type := by
  intro S N hN hS
  exact (leftHalfPlane_distance_neg_le hN).trans_lt hS

theorem HorizontalChart.stretch_lift :
    Specs.YeChenExp.MHorizontal.HorizontalChart.stretch_lift_type := by
  intro c x A N hN hS
  have hm := horizontalChartDomain_neg_mem A.S N hN.le hS
  refine ⟨hm, (A.lift_eq (-(N : ℂ)) hm).trans ?_⟩
  simp only [Specs.YeChenExp.MHorizontal.horizontalStretch,
    Specs.YeChenExp.MHorizontal.HorizontalChart.w, ofReal_add, ofReal_mul, ofReal_sub]
  ring

end YeChenExp
