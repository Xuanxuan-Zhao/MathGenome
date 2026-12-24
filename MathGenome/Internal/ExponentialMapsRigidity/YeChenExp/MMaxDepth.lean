import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MMaxDepth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDepth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFullness
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MOverlap
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRecordAnnulus
noncomputable section

open Set Filter Metric Function
open scoped Topology Function ENNReal

namespace YeChenExp

open Specs.YeChenExp.MMaxDepth
open Specs.YeChenExp.Limits
open Specs.YeChenExp.MCompactSetup
open Specs.YeChenExp.MRecordAnnulus
open Specs.YeChenExp.Exp (f)
open YeChenExp.MOverlap (bounded_charts overlap_translation)

private theorem ball_boundaryDist_subset {D : Set ℂ} {z : ℂ}
    (ho : IsOpen D) (hproper : D ≠ univ) (hz : z ∈ D) :
    ball z (infDist z (frontier D)) ⊆ D := by
  obtain ⟨y, hy, hd⟩ := exists_mem_frontier_infDist_compl_eq_dist hz hproper
  have hsub : frontier D ⊆ Dᶜ := by
    rw [frontier, ho.interior_eq]
    exact sdiff_subset_compl _ _
  have heq : infDist z (frontier D) = infDist z Dᶜ :=
    le_antisymm ((infDist_le_dist_of_mem hy).trans_eq hd.symm)
      (infDist_le_infDist_of_subset hsub ⟨y, hy⟩)
  rw [heq]
  exact ball_infDist_compl_subset

private theorem boundaryDist_tendsto_zero {l : Ultrafilter ℕ} {K : Set ℂ}
    (hK : IsCompact K) (hKne : K.Nonempty) (hEmpty : interior K = ∅)
    {D : ℕ → Set ℂ} {z : ℕ → ℂ}
    (hD : ∀ᶠ n in l.toFilter, IsOpen (D n) ∧ D n ≠ univ ∧ z n ∈ D n)
    (hnear : ∀ ε > (0 : ℝ), ∀ᶠ n in l.toFilter, ∀ y ∈ closure (D n), infDist y K < ε) :
    Tendsto (fun n => infDist (z n) (frontier (D n))) l.toFilter (𝓝 0) := by
  let R n := infDist (z n) (frontier (D n))
  obtain ⟨S, hS⟩ := (isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
  have hbound : ∀ᶠ n in l.toFilter, z n ∈ closedBall (0 : ℂ) (S + 1) := by
    filter_upwards [hD, hnear 1 zero_lt_one] with n hn hnear'
    obtain ⟨w, hw, hd⟩ := (infDist_lt_iff hKne).mp (hnear' _ (subset_closure hn.2.2))
    exact mem_closedBall.mpr ((dist_triangle _ w _).trans (by linarith [mem_closedBall.mp (hS hw)]))
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall (0 : ℂ) (S + 1)).ultrafilter_le_nhds (l.map z)
    (le_principal_iff.mpr hbound)
  have hy' : Tendsto z l.toFilter (𝓝 y) := hy
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le infDist_nonneg, ?_⟩
  intro a ha
  have ha' : 0 < a / 2 := by positivity
  have hout : ∃ w ∈ ball y (a / 2), w ∉ K := by
    by_contra! hall
    have hm := interior_maximal (show ball y (a / 2) ⊆ K from hall) isOpen_ball (mem_ball_self ha')
    rwa [hEmpty] at hm
  obtain ⟨w, hw, hwK⟩ := hout
  have hd : 0 < infDist w K := (hK.isClosed.notMem_iff_infDist_pos hKne).mp hwK
  filter_upwards [hD, hnear _ hd, (Metric.tendsto_nhds.mp hy') _ ha'] with n hn hnear' hyn
  by_contra! hR
  have hdist : dist w (z n) < a := by
    linarith [dist_triangle w y (z n), mem_ball.mp hw, dist_comm y (z n)]
  have hwD : w ∈ D n := ball_boundaryDist_subset hn.1 hn.2.1 hn.2.2
    (mem_ball.mpr (hdist.trans_le hR))
  exact (lt_irrefl _) (hnear' w (subset_closure hwD))

private theorem record_inward_ball {c : ℂ} {μ : ℂ → ℂ}
    (d : CompactData c μ) (p : ℕ → ℕ) {n : ℕ}
    {D : Set ℂ} {σ A : ℝ} (hσ : σ = 1 ∨ σ = -1) (hA : 0 < A)
    (he : 0 < ‖recordDisplacement d p n‖)
    (hin : ∀ Z ∈ closedBall (0 : ℂ) (2 * A),
      A / 4 ≤ σ * Z.re → recordChart d p n Z ∈ D) :
    ball (recordChart d p n (σ * A : ℝ)) (3 * A * ‖recordDisplacement d p n‖ / 4) ⊆ D := by
  let a := recordDisplacement d p n * Complex.I
  have ha : ‖a‖ = ‖recordDisplacement d p n‖ := by simp [a]
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha ▸ he)
  intro w hw
  let Z : ℂ := (w - d.x) / a
  have heq : recordChart d p n Z = w := by
    change d.x + a * ((w - d.x) / a) = w
    field_simp
    ring
  have habs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hnorm : ‖((σ * A : ℝ) : ℂ)‖ = A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, habs, abs_of_pos hA, one_mul]
  have hdist : ‖Z - ((σ * A : ℝ) : ℂ)‖ < 3 * A / 4 := by
    rw [mem_ball, ← heq, dist_eq_norm] at hw
    change ‖(d.x + a * Z) - (d.x + a * ((σ * A : ℝ) : ℂ))‖ < _ at hw
    rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, ha] at hw
    apply lt_of_mul_lt_mul_left (a := ‖recordDisplacement d p n‖) _ (norm_nonneg _)
    linarith only [hw]
  have hZ : Z ∈ closedBall (0 : ℂ) (2 * A) := by
    rw [mem_closedBall_zero_iff]
    have ht := norm_add_le (Z - ((σ * A : ℝ) : ℂ)) ((σ * A : ℝ) : ℂ)
    rw [sub_add_cancel, hnorm] at ht
    linarith
  have hre := (Complex.abs_re_le_norm (Z - ((σ * A : ℝ) : ℂ))).trans hdist.le
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  have hmargin : A / 4 ≤ σ * Z.re := by
    rcases hσ with h | h
    · rw [h] at hre ⊢
      linarith [(abs_le.mp hre).1]
    · rw [h] at hre ⊢
      linarith [(abs_le.mp hre).2]
  exact heq ▸ hin Z hZ hmargin

private theorem maximizing_mark {l : Filter ℕ} {D : ℕ → Set ℂ} {e : ℕ → ℝ} {x : ℂ}
    (hD : ∀ᶠ n in l, IsOpen (D n) ∧ IsCompact (closure (D n)) ∧ x ∈ frontier (D n))
    (he : ∀ᶠ n in l, 0 < e n)
    (hin : ∀ A > (0 : ℝ), ∀ᶠ n in l, ∃ y : ℂ,
      dist y x = A * e n ∧ ball y (3 * A * e n / 4) ⊆ D n) :
    ∃ z : ℕ → ℂ,
      let R := fun n => infDist (z n) (frontier (D n))
      (∀ᶠ n in l, z n ∈ D n ∧ 0 < R n ∧ dist (z n) x ≤ 2 * R n ∧
        ∀ w ∈ closure (D n), depthObjective (D n) x w ≤ depthObjective (D n) x (z n)) ∧
      e =o[l] R := by
  classical
  have hex : ∀ᶠ n in l, ∃ z ∈ closure (D n),
      ∀ w ∈ closure (D n), depthObjective (D n) x w ≤ depthObjective (D n) x z := by
    filter_upwards [hD] with n hn
    exact hn.2.1.exists_isMaxOn ⟨x, frontier_subset_closure hn.2.2⟩
      ((continuous_infDist_pt _).sub ((continuous_id.dist continuous_const).div_const _)).continuousOn
  let z n := if h : ∃ z ∈ closure (D n),
      ∀ w ∈ closure (D n), depthObjective (D n) x w ≤ depthObjective (D n) x z
      then h.choose else x
  have hz : ∀ᶠ n in l, z n ∈ closure (D n) ∧
      ∀ w ∈ closure (D n), depthObjective (D n) x w ≤ depthObjective (D n) x (z n) := by
    filter_upwards [hex] with n hn
    simpa only [z, dite_eq_left hn] using hn.choose_spec
  have hlarge (A : ℝ) (hA : 0 < A) :
      ∀ᶠ n in l, A * e n / 4 ≤ depthObjective (D n) x (z n) := by
    filter_upwards [hin A hA, hz, hD, he] with n hIn hzn hDn hen
    obtain ⟨y, hyd, hball⟩ := hIn
    have hpos : 0 < 3 * A * e n / 4 := by positivity
    have hy := hball (mem_ball_self hpos)
    have hr : 3 * A * e n / 4 ≤ infDist y (frontier (D n)) := by
      refine (le_infDist ⟨x, hDn.2.2⟩).mpr fun w hw => le_of_not_gt fun hw' => ?_
      have hwd := hball (mem_ball'.mpr hw')
      exact hw.2 (hDn.1.interior_eq.symm ▸ hwd)
    have hm := hzn.2 y (subset_closure hy)
    unfold depthObjective at hm ⊢
    rw [hyd] at hm
    linarith
  refine ⟨z, ?_, ?_⟩
  · filter_upwards [hlarge 1 zero_lt_one, hD, hz, he] with n hn hDn hzn hen
    unfold depthObjective at hn
    have hR : 0 < infDist (z n) (frontier (D n)) := by
      linarith [dist_nonneg (x := z n) (y := x)]
    have hzD : z n ∈ D n := by
      by_contra hnD
      have hf : z n ∈ frontier (D n) := ⟨hzn.1, fun hi => hnD (interior_subset hi)⟩
      rw [infDist_zero_of_mem hf] at hR
      exact (lt_irrefl _) hR
    exact ⟨hzD, hR, by linarith, hzn.2⟩
  · refine Asymptotics.isLittleO_iff.mpr fun C hC => ?_
    filter_upwards [hlarge (4 / C) (by positivity), he] with n hn hen
    have hm : e n / C ≤ infDist (z n) (frontier (D n)) := by
      unfold depthObjective at hn
      have heq : 4 / C * e n / 4 = e n / C := by ring
      rw [heq] at hn
      linarith [dist_nonneg (x := z n) (y := x)]
    simp only [Real.norm_eq_abs, abs_of_pos hen, abs_of_nonneg infDist_nonneg]
    exact (div_le_iff₀ hC).mp hm |>.trans_eq (mul_comm _ _)


open private phi_univalent return_deriv from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MOverlap
open private signed_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAffineTimes

private theorem bounded_slice_radius {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (P : ℕ → ℤ)
    (hPpos : ∀ᶠ n in freeFilter ultra, 0 < P n)
    {b : ℂ} (hP : HasAffineLimit d s P 1 b)
    (j : ℕ → ℤ) (hj : HasAffineLimit d s j 1 1) {D : ℕ → Set ℂ}
    (B : ℝ) (hB : 0 < B) :
    ∀ᶠ n in freeFilter ultra, ∀ (t : ℤ) (Z z : ℂ),
      |(t : ℝ)| ≤ (P n : ℝ) → Z ∈ closedBall 0 B →
      phi d s n t Z = z → phi d s n t 0 ∈ frontier (D n) →
      dist z d.x ≤ 2 * infDist z (frontier (D n)) →
      infDist z (frontier (D n)) ≤ (2 * (B + 1)) * ‖s.eta n‖ := by
  let S := 16 * (B + 1) + 1
  let L := S + B + 1
  have hS : 0 < S := by dsimp [S]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hBL : B ≤ L := by dsimp [L]; linarith
  have hBP := bounded_charts d s P 1 b hPpos hP 1 L (1 / 2) hL (by norm_num)
  have hOverlap := overlap_translation d s P 1 b hPpos hP j 1 hj one_ne_zero
    1 L 1 1 zero_lt_one
  filter_upwards [hBP, hOverlap, hPpos] with n hbn hon hpn t Z z ht hZ hval hfront hx
  have ht' : |(t : ℝ)| ≤ 1 * (P n : ℝ) := by simpa using ht
  obtain ⟨hdomain, _, hder0, hclose⟩ := hbn t ht'
  let F := phi d s n t
  let a := deriv F 0
  have ha : a ≠ 0 := hder0
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hZL := closedBall_subset_closedBall hBL hZ
  have hZnorm := mem_closedBall_zero_iff.mp hZ
  obtain ⟨hpos, hder⟩ := hclose Z hZL
  have hfa : ‖(F Z - F 0) / a‖ ≤ B + 1 := by
    change ‖(F Z - F 0) / a - Z‖ < 1 / 2 at hpos
    calc
      ‖(F Z - F 0) / a‖ ≤ ‖(F Z - F 0) / a - Z‖ + ‖Z‖ := by
        have ht := norm_add_le ((F Z - F 0) / a - Z) Z
        rwa [sub_add_cancel] at ht
      _ ≤ B + 1 := by linarith
  have hR : infDist z (frontier (D n)) ≤ (B + 1) * ‖a‖ := by
    apply (infDist_le_dist_of_mem hfront).trans
    change dist z (F 0) ≤ _
    rw [← hval, dist_eq_norm]
    rw [norm_div, div_le_iff₀ ha'] at hfa
    exact hfa
  have hderZ : ‖a‖ / 2 ≤ ‖deriv F Z‖ := by
    change ‖deriv F Z / a - 1‖ < 1 / 2 at hder
    have htri : 1 ≤ ‖deriv F Z / a‖ + ‖deriv F Z / a - 1‖ := by
      have ht := norm_sub_le (deriv F Z / a) (deriv F Z / a - 1)
      rw [sub_sub_cancel, norm_one] at ht
      exact ht
    have hhalf : 1 / 2 ≤ ‖deriv F Z / a‖ := by linarith
    rw [norm_div, le_div_iff₀ ha'] at hhalf
    linarith
  have hU : Specs.YeChenExp.Base.UnivalentOn (ball Z S) F := by
    have hsub : ball Z S ⊆ ball 0 L := by
      intro w hw
      rw [mem_ball] at hw ⊢
      have hZ0 := mem_closedBall.mp hZ
      dsimp [L]
      linarith [dist_triangle w Z 0]
    have hf := phi_univalent d s n t (ball_subset_closedBall.trans hdomain)
    exact ⟨⟨isOpen_ball, fun w hw => hf.1.2 _ (hsub hw)⟩, hf.2.mono hsub⟩
  have hcover : d.x ∈ ball (F Z) (S * ‖deriv F Z‖ / 4) := by
    change F Z = z at hval
    rw [mem_ball, hval, dist_comm]
    have hm := mul_le_mul_of_nonneg_left hderZ hS.le
    have hs : S * (‖a‖ / 2) = (8 * (B + 1) + 1 / 2) * ‖a‖ := by
      dsimp [S]
      ring
    rw [hs] at hm
    linarith
  obtain ⟨W, hW, hWval⟩ := quarter F Z S hS hU hcover
  have hWL : W ∈ closedBall 0 L := by
    have hWZ := mem_ball.mp hW
    have hZ0 := mem_closedBall.mp hZ
    apply mem_closedBall.mpr
    dsimp [L]
    linarith [dist_triangle W Z 0]
  have hzero : phi d s n 0 0 = d.x := by simp [phi, signed_zero, tau]
  have hn0 : |((0 : ℤ) : ℝ)| ≤ 1 * (P n : ℝ) := by simp [hpn.le]
  obtain ⟨hdom, _, hderret⟩ :=
    hon t 0 W 0 ht' hn0 hWL (mem_closedBall_self hL.le) (hWval.trans hzero.symm)
  have hg := (hderret 0 (mem_closedBall_self zero_le_one)).2
  rw [sub_zero, return_deriv d s n t 0 (hdomain (mem_closedBall_self hL.le))] at hg
  change ‖a / s.eta n - 1‖ < 1 at hg
  have haBound : ‖a‖ ≤ 2 * ‖s.eta n‖ := by
    have hh : ‖a / s.eta n‖ ≤ 2 := by
      calc
        ‖a / s.eta n‖ ≤ ‖a / s.eta n - 1‖ + ‖(1 : ℂ)‖ := by
          have ht := norm_add_le (a / s.eta n - 1) (1 : ℂ)
          rwa [sub_add_cancel] at ht
        _ ≤ 2 := by simpa using (show ‖a / s.eta n - 1‖ + 1 ≤ 2 by linarith)
    rw [norm_div] at hh
    simpa [mul_comm] using (div_le_iff₀ (norm_pos_iff.mpr (s.eta_ne_zero n))).mp hh
  exact hR.trans ((mul_le_mul_of_nonneg_left haBound (by positivity)).trans_eq (by ring))


open Specs.YeChenExp.CReturnDef Specs.YeChenExp.CAnnulusDef Specs.YeChenExp.CNesting
open Specs.YeChenExp.CDepth Specs.YeChenExp.CDepthDef
open private projectedReturnData projected_annulus_agrees eventual_rect_transitions
  annulusNestingOn_congr_sections crossSection_slice_point slice_coordinate_error_le
  annulusPhi_half_open from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private section_sides from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

private theorem forward_chart_eq {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    {d : CompactData c μ} {s : Rescaling ultra} {p : ℕ → ℕ}
    (heta : s.eta = recordDisplacement d p) (n t : ℕ) (Z : ℂ) :
    ((Specs.YeChenExp.Exp.f c)^[t]) (recordChart d p n Z) = phi d s n (-(t : ℤ)) (Complex.I * Z) := by
  have hchart : recordChart d p n Z = tau d.x s n (Complex.I * Z) := by
    simp only [recordChart, tau, heta, mul_assoc]
  rw [hchart]
  rcases t with _ | t
  · simp [phi, signed_zero]
  · have ht : ¬ (0 : ℤ) ≤ -((t + 1 : ℕ) : ℤ) := by omega
    have hto : (- -((t + 1 : ℕ) : ℤ)).toNat = t + 1 := by simp
    simp only [phi, comp_apply, signedIterate, ite_eq_right ht, hto]

private theorem annulus_band_slice {f χ : ℂ → ℂ} {U : Set ℂ} {p q : ℕ}
    {a b α γ B : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hbound : ∀ y ∈ Icc α γ, |y| + max a b + 1 ≤ B)
    (hT : ∀ y ∈ Icc α γ, ∀ j : ℤ,
      ‖annulusTransition f χ U U p q j y -
        ((y : ℂ) + (annulusSliceHeight p q a b j : ℂ) * Complex.I)‖ < 1) :
    ∀ y ∈ Icc α γ, ∀ z ∈ annulusCrossSection (annulusPhi f χ U U p q a b) y,
      ∃ j : ℕ, j < returnSliceCount p q ∧
        ∃ Z ∈ closedBall (0 : ℂ) B, annulusIterateChart f χ p q j Z = z := by
  intro y hy z hz
  obtain ⟨j, v, hj, hv, heq⟩ := crossSection_slice_point hp hq ha hb hz
  let Z := annulusSliceCoordinate f χ U U p q a b j y v
  have hh : 0 < annulusSliceHeight p q a b j := by
    unfold annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
    split <;> assumption
  have hh' : annulusSliceHeight p q a b j ≤ max a b := by
    unfold annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
    split
    · exact le_max_left ..
    · exact le_max_right ..
  have hz1 := (slice_coordinate_error_le (U := U) (V := U) (f := f) (chart := χ)
    (p := p) (q := q) (y := y) hh ⟨hv.1, hv.2.le⟩).trans_lt (hT y hy j)
  have hv' : ‖(v : ℂ) * Complex.I‖ = v := by
    simp [Real.norm_eq_abs, abs_of_nonneg hv.1]
  have hz' : ‖Z‖ ≤ B := by
    have hsum := norm_add_le (y : ℂ) ((v : ℂ) * Complex.I)
    rw [hv', Complex.norm_real, Real.norm_eq_abs] at hsum
    have hins := norm_add_le (Z - ((y : ℂ) + (v : ℂ) * Complex.I)) ((y : ℂ) + (v : ℂ) * Complex.I)
    rw [sub_add_cancel] at hins
    change ‖Z - ((y : ℂ) + (v : ℂ) * Complex.I)‖ < 1 at hz1
    linarith [hbound y hy, hv.2]
  exact ⟨j, hj, Z, mem_closedBall_zero_iff.mpr hz', heq.symm⟩

private theorem slice_origin_on_section {f χ : ℂ → ℂ} {U V : Set ℂ} {p q : ℕ}
    {a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (k : ℕ) (hk : k < returnSliceCount p q) :
    annulusIterateChart f χ p q (k : ℤ) 0 ∈
      annulusCrossSection (annulusPhi f χ U V p q a b) 0 := by
  have hv : (0 : ℝ) ∈ Ico 0 (annulusSliceHeight p q a b (k : ℤ)) := by
    constructor
    · rfl
    · unfold annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
      split <;> assumption
  refine ⟨↑(annulusBaseHeight p q a b (k : ℤ) + 0), ?_⟩
  rw [annulusPhi_half_open hp hq ha hb hk hv]
  simp [annulusSliceMap, Specs.YeChenExp.CAnnulusDef.annulusSliceMap,
    Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate]

/-- The scale of the maximizing mark in the zero section of the record annulus. -/
theorem recordMaxDepth_conditional (hreturn : record_return_data_type) :
    recordMaxDepth_type := by
  intro c μ d ultra p T hrecords hp
  classical
  obtain ⟨s, β, heta, hβ, hβ', hap, haT, _, _, _, hdata⟩ := hreturn d ultra p T hrecords hp
  let f := Specs.YeChenExp.Exp.f c
  let q n := T n - p n
  let χ := recordChart d p
  let e n := ‖recordDisplacement d p n‖
  have he : ∀ n, 0 < e n := fun n => norm_pos_iff.mpr (by simpa only [← congrFun heta n] using s.eta_ne_zero n)
  have hpos : ∀ᶠ n in freeFilter ultra, 0 < p n ∧ 0 < q n :=
    Eventually.of_forall fun n => ⟨(hrecords n).1.1, Nat.sub_pos_of_lt (hrecords n).2.2.1⟩
  have hTq (n : ℕ) : returnTime (p n) (q n) = T n :=
    Nat.add_sub_of_le (hrecords n).2.2.1.le
  have hpT : ∀ᶠ n in freeFilter ultra, 0 < (T n : ℤ) :=
    Eventually.of_forall fun n => by have := (hrecords n).2.1.1; omega
  have h : ReturnData ultra.1 f univ χ p q 1 (1 + β) :=
    hdata univ isOpen_univ univ_nonempty ordConnected_univ
  obtain ⟨U, ρ, hρ, hex, hcont, hpData⟩ := projectedReturnData h
  let χ' n := χ n ∘ ρ n
  let H n := returnHeight (p n) (q n) 1 (1 + β)
  let Φ n := annulusPhi f (χ n) (U n) (U n) (p n) (q n) 1 (1 + β)
  let D n := annulusInnerDisk (Φ n) 0
  have hb : 0 < 1 + β := by linarith
  have hI (a b : ℝ) (hab : a ≤ b) : IsAnnulusInterval univ a b := ⟨hab, subset_univ _⟩
  have hT (a b : ℝ) (hab : a ≤ b) :=
    eventual_rect_transitions h (hI a b hab) hex (hcont.mono fun _ hi => hi.2) 1 zero_lt_one
  have hagree (V W : ℕ → Set ℂ) (a b : ℝ) (hab : a ≤ b) (σ : ℝ)
      (hn : ∀ᶠ n in freeFilter ultra,
        AnnulusNestingOn (annulusPhi f (χ' n) (V n) (W n) (p n) (q n) 1 (1 + β))
          id a b σ) :
      ∀ᶠ n in freeFilter ultra,
        EqOn (annulusPhi f (χ' n) (V n) (W n) (p n) (q n) 1 (1 + β)) (Φ n) (Icc a b) := by
    filter_upwards [hpos, hcont, hn, hT a b hab] with n hpq hc hn' ht
    exact projected_annulus_agrees hpq.1 hpq.2 zero_lt_one hb (hρ n).1 (hρ n).2.1
      (hρ n).2.2.1 (hρ n).2.2.2 hc.2 h.1.continuous hc.1 hn'.1.continuous
      (fun y hy j => ⟨(ht y hy j).1, (ht y hy j).2.1, (ht y hy j).2.2.1⟩)
  obtain ⟨V, W, σ, center, hσ, hnest', hcenter', hdepth⟩ :=
    annulusDepthRotations hpData (mem_univ (0 : ℝ))
  let Φ' n := annulusPhi f (χ' n) (V n) (W n) (p n) (q n) 1 (1 + β)
  have hnest (a b : ℝ) (hab : a ≤ b) : ∀ᶠ n in freeFilter ultra,
      AnnulusNestingOn (Φ n) id a b σ := by
    filter_upwards [hagree V W a b hab σ (hnest' a b (hI a b hab)),
      hnest' a b (hI a b hab)] with n heq hn
    exact annulusNestingOn_congr_sections heq hn
  have hD' (y : ℝ) : ∀ᶠ n in freeFilter ultra, annulusInnerDisk (Φ' n) y = annulusInnerDisk (Φ n) y := by
    filter_upwards [hagree V W y y le_rfl σ (hnest' y y (hI _ _ le_rfl))] with n heq
    exact congrArg (fun g => {z ∈ (range g)ᶜ |
      Bornology.IsBounded (connectedComponentIn (range g)ᶜ z)}) (heq ⟨le_rfl, le_rfl⟩)
  obtain ⟨hH, hHpos, ⟨ψ, φ, hpair⟩, hdepth'⟩ := hdepth (fun _ _ => mem_univ _)
  obtain ⟨_, hsections, hrot⟩ := hdepth' ψ φ hpair
  have hsides : ∀ᶠ n in freeFilter ultra,
      ∃ E, Specs.YeChenExp.Jordan.JordanBoundarySides (annulusCrossSection (Φ n) 0) (D n) E := by
    filter_upwards [hHpos, hnest 0 0 le_rfl] with n hh hn
    obtain ⟨κ, hκ⟩ := hn.2.1 0 ⟨le_rfl, le_rfl⟩
    obtain ⟨heq, E, sides⟩ := section_sides hh hκ
    exact ⟨E, ⟨sides.open_inside, sides.open_outside, sides.connected_inside, sides.connected_outside,
      sides.bounded_inside, sides.unbounded_outside, sides.disjoint, by simpa only [heq, annulusCrossSection, Specs.YeChenExp.CAnnulusDef.annulusCrossSection] using sides.union_eq,
      sides.frontier_inside.trans heq, sides.frontier_outside.trans heq⟩⟩
  have hslice (L : ℝ) (hL : 0 ≤ L) : ∀ᶠ n in freeFilter ultra,
      ∀ y ∈ Icc (-L) L, ∀ z ∈ annulusCrossSection (Φ n) y,
        ∃ j : ℕ, j < returnSliceCount (p n) (q n) ∧
          ∃ Z ∈ closedBall (0 : ℂ) (L + 3), annulusIterateChart f (χ n) (p n) (q n) j Z = z := by
    filter_upwards [hpos, hT (-L) L (by linarith)] with n hpq ht
    apply annulus_band_slice hpq.1 hpq.2 zero_lt_one hb
    · intro y hy
      have habs := abs_le.mpr hy
      have hm : max 1 (1 + β) ≤ 2 := max_le (by norm_num) (by linarith)
      linarith
    · exact fun y hy j => (ht y hy j).2.2.2
  have hgeo : ∀ᶠ n in freeFilter ultra,
      IsOpen (D n) ∧ IsCompact (closure (D n)) ∧ d.x ∈ frontier (D n) ∧
      frontier (D n) = annulusCrossSection (Φ n) 0 := by
    filter_upwards [hsides, hpos] with n ⟨E, hs⟩ hpq
    have hN : 0 < returnSliceCount (p n) (q n) := by
      apply Nat.div_pos
      · exact Nat.gcd_le_right _ (by exact Nat.add_pos_left hpq.1 _)
      · exact Nat.gcd_pos_of_pos_left _ hpq.1
    have hx := slice_origin_on_section (f := f) (χ := χ n) (U := U n) (V := U n)
      hpq.1 hpq.2 zero_lt_one hb 0 hN
    refine ⟨hs.open_inside, hs.bounded_inside.isCompact_closure, ?_, hs.frontier_inside⟩
    rw [hs.frontier_inside]
    simpa [Φ, annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart,
      annulusTime, Specs.YeChenExp.CAnnulusDef.annulusTime, χ, recordChart] using hx
  have hnear : ∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter ultra, ∀ z ∈ closure (D n), infDist z d.K < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hfill⟩ :=
      MFullness.jordanFillNear d.K d.isCompact_K ⟨d.x, d.x_mem_K⟩ d.connected_compl_K ε hε
    filter_upwards [hsides, hslice 0 le_rfl,
      bounded_charts d s (fun n => (T n : ℤ)) 1 (-(β : ℂ)) hpT haT 1 3 δ (by norm_num) hδ]
      with n ⟨E, hs⟩ hsl hbound
    apply hfill _ _ E hs
    intro z hz
    obtain ⟨j, _, Z, hZ, heq⟩ := hsl 0 (by simp) z hz
    let t := annulusTime (p n) (q n) (j : ℤ)
    have ht : t < T n := by
      rw [← hTq n]
      exact annulusTime_lt (Nat.add_pos_left (hrecords n).1.1 (q n)) j
    have hbnd : |((-(t : ℤ)) : ℝ)| ≤ 1 * (((T n : ℕ) : ℤ) : ℝ) := by
      simp only [Int.cast_natCast, abs_neg, Nat.abs_cast, one_mul]
      exact_mod_cast ht.le
    have htime : -(t : ℤ) ∈ intermediateTimes (-(t : ℤ)) := by
      exact ⟨min_le_right .., le_max_right ..⟩
    have hZ' : Complex.I * Z ∈ closedBall (0 : ℂ) 3 := by
      simpa [mem_closedBall_zero_iff, norm_mul] using hZ
    have hn := (hbound (-(t : ℤ)) (by simpa only [Int.cast_neg] using hbnd)).2.1 _ htime _ hZ'
    rwa [← forward_chart_eq heta, show (f^[t]) (χ n Z) = z from heq] at hn
  have hin : ∀ A > (0 : ℝ), ∀ᶠ n in freeFilter ultra, ∃ y : ℂ,
      dist y d.x = A * e n ∧ ball y (3 * A * e n / 4) ⊆ D n := by
    intro A hA
    let L := 2 * A + 1
    have hL : 0 < L := by dsimp [L]; positivity
    have hJ : IsAnnulusInterval univ (-L) L := hI _ _ (by linarith)
    obtain ⟨V₁, W₁, σ₁, _, hnest₁, hchart₁, _, _⟩ := annulus hpData hJ
    have hn₁ : ∀ᶠ n in freeFilter ultra,
        AnnulusNestingOn (annulusPhi f (χ' n) (V₁ n) (W₁ n) (p n) (q n) 1 (1 + β))
          id (-L) L σ₁ := by
      filter_upwards [hnest₁ 1 zero_lt_one] with n hn
      simpa using hn 0 (by simp)
    have hc₁ := hchart₁ (-L) L Subset.rfl 0 (show (0 : ℝ) ∈ Ioo (-L) L from
      ⟨by linarith, hL⟩) 1 zero_lt_one (-2 * A) (2 * A)
      (by dsimp [L]; linarith) (by linarith) (by dsimp [L]; linarith)
      (2 * A) (by positivity) (A / 8) (by positivity)
    filter_upwards [hc₁, hagree V₁ W₁ (-L) L (by linarith) σ₁ hn₁,
      hnest (-L) L (by linarith), hHpos, hex (closedBall (0 : ℂ) (2 * A))
        (isCompact_closedBall ..) (fun _ _ => mem_univ _)] with n hc ha hn hh hexc
    refine ⟨χ n (σ * A : ℝ), ?_, record_inward_ball d p hσ hA (he n) ?_⟩
    · rw [dist_eq_norm]
      have hσA : ‖((σ * A : ℝ) : ℂ)‖ = A := by
        rcases hσ with h | h <;> rw [h] <;>
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
      change ‖(d.x + (recordDisplacement d p n * Complex.I) * ((σ * A : ℝ) : ℂ)) - d.x‖ = A * e n
      rw [add_sub_cancel_left, norm_mul, hσA, norm_mul, Complex.norm_I, mul_one, mul_comm]
    intro Z hZ hmargin
    have hZnorm := mem_closedBall_zero_iff.mp hZ
    have hre := abs_le.mp ((Complex.abs_re_le_norm Z).trans hZnorm)
    have him := abs_le.mp ((Complex.abs_im_le_norm Z).trans hZnorm)
    have hrect : Z ∈ returnRectangle (-2 * A) (2 * A) (-(2 * A)) (2 * A) :=
      ⟨⟨by linarith [hre.1], hre.2⟩, him⟩
    have hc' := hc 0 (by simp) 0
    obtain ⟨X, Y, hX, hXclose, _, heq⟩ := hc'.1 Z hrect
    have hxZ : 0 < σ * X := by
      rcases hσ with hs | hs <;> rw [hs] at hmargin ⊢ <;>
        linarith [(abs_lt.mp hXclose).1, (abs_lt.mp hXclose).2]
    have hchi : χ' n Z = χ n Z := by
      change χ n (ρ n Z) = χ n Z
      rw [(hρ n).2.2.1 (interior_subset (hexc hZ))]
      rfl
    have hEq : Φ n X (↑(annulusBaseHeight (p n) (q n) 1 (1 + β) 0 + Y)) = χ n Z := by
      have hleft := congrFun (ha (Ioo_subset_Icc_self hX)) (↑(annulusBaseHeight (p n) (q n) 1 (1 + β) 0 + Y))
      rw [← hleft]
      have hrhs : annulusIterateChart f (χ' n) (p n) (q n) 0 Z = χ n Z := by
        simpa [annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart,
          annulusTime, Specs.YeChenExp.CAnnulusDef.annulusTime] using hchi
      change annulusPhi f (χ' n) (V₁ n) (W₁ n) (p n) (q n) 1 (1 + β) X
        (↑(annulusBaseHeight (p n) (q n) 1 (1 + β) 0 + Y)) =
          annulusIterateChart f (χ' n) (p n) (q n) 0 Z at heq
      exact heq.trans hrhs
    have h0 : (0 : ℝ) ∈ Icc (-L) L := ⟨by linarith, hL.le⟩
    have hN := (hn.2.2.2 (-L) ⟨le_rfl, by linarith⟩ L ⟨by linarith, le_rfl⟩ (by linarith)).1.2
      0 h0 X (Ioo_subset_Icc_self hX) (by simpa using hxZ)
    obtain ⟨κ, hκ⟩ := hn.2.1 X (Ioo_subset_Icc_self hX)
    obtain ⟨hk, E, hside⟩ := section_sides hh hκ
    apply hN
    apply frontier_subset_closure
    rw [hside.frontier_inside, hk]
    exact ⟨_, hEq⟩
  obtain ⟨z, hz, heR⟩ := maximizing_mark
    (hgeo.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩)
    (Eventually.of_forall he) hin
  let R n := infDist (z n) (frontier (D n))
  have hR0 : Tendsto R (freeFilter ultra) (𝓝 0) := by
    apply boundaryDist_tendsto_zero d.isCompact_K ⟨d.x, d.x_mem_K⟩ d.interior_K _ hnear
    filter_upwards [hgeo, hz] with n hg hzn
    refine ⟨hg.1, ?_, hzn.1⟩
    intro hd
    have hn := hg.2.2.1
    rw [hd, frontier_univ] at hn
    exact hn
  have hdeep (A : ℝ) (hA : 0 < A) :
      ∀ᶠ n in freeFilter ultra, z n ∈ closure (annulusInnerDisk (Φ n) (σ * A)) := by
    let B := A + 3
    have hB : 0 < B := by dsimp [B]; positivity
    have hC : 0 < 2 * (B + 1) := by positivity
    have hsmall := heR.bound (show 0 < 1 / (4 * (B + 1)) by positivity)
    filter_upwards [hgeo, hz, hpos, hnest (-A) A (by linarith), hslice A hA.le,
      bounded_slice_radius d s (fun n => (T n : ℤ)) hpT haT (fun n => (p n : ℤ)) hap B hB, hsmall]
      with n hg hzn hpq hn hsl hrad hsmall'
    by_contra hnz
    have hrep : ∃ y ∈ Icc (-A) A, z n ∈ annulusCrossSection (Φ n) y := by
      rcases hσ with hs | hs
      · have hr := (hn.2.2.2 0 ⟨by linarith, hA.le⟩ A ⟨by linarith, le_rfl⟩ hA.le).2.2
        simp only [id_eq, hs, ite_true, one_mul] at hr hnz
        have hm : z n ∈ D n \ closure (annulusInnerDisk (Φ n) A) := ⟨hzn.1, hnz⟩
        obtain ⟨⟨y, w⟩, heq⟩ := hr ▸ hm
        exact ⟨y, ⟨by linarith [y.2.1], y.2.2.le⟩, w, heq⟩
      · have hr := (hn.2.2.2 (-A) ⟨le_rfl, by linarith⟩ 0 ⟨by linarith, hA.le⟩ (by linarith)).2.2
        simp only [id_eq, hs, show (-1 : ℝ) ≠ 1 by norm_num, ite_false, neg_one_mul] at hr hnz
        have hm : z n ∈ D n \ closure (annulusInnerDisk (Φ n) (-A)) := ⟨hzn.1, hnz⟩
        obtain ⟨⟨y, w⟩, heq⟩ := hr ▸ hm
        exact ⟨y, ⟨y.2.1.le, by linarith [y.2.2]⟩, w, heq⟩
    obtain ⟨y, hy, hyz⟩ := hrep
    obtain ⟨j, hj, Z, hZ, heq⟩ := hsl y hy _ hyz
    let t := annulusTime (p n) (q n) j
    have ht : t < T n := by
      rw [← hTq n]
      exact annulusTime_lt (by exact Nat.add_pos_left hpq.1 _) j
    have ht' : |((-(t : ℤ)) : ℝ)| ≤ (((T n : ℕ) : ℤ) : ℝ) := by
      simp only [Int.cast_natCast, abs_neg, Nat.abs_cast]
      exact_mod_cast ht.le
    have hZ' : Complex.I * Z ∈ closedBall (0 : ℂ) B := by
      simpa [B, mem_closedBall_zero_iff, norm_mul] using hZ
    have h0 := slice_origin_on_section (f := f) (χ := χ n) (U := U n) (V := U n)
      hpq.1 hpq.2 zero_lt_one hb j hj
    rw [← hg.2.2.2] at h0
    have hval : phi d s n (-(t : ℤ)) (Complex.I * Z) = z n :=
      (forward_chart_eq heta n t Z).symm.trans heq
    have hfront : phi d s n (-(t : ℤ)) 0 ∈ frontier (D n) := by
      have heq₀ := forward_chart_eq heta n t 0
      rw [mul_zero] at heq₀
      exact heq₀ ▸ h0
    have hr := hrad (-(t : ℤ)) _ _ (by simpa only [Int.cast_neg] using ht') hZ' hval hfront hzn.2.2.1
    have hs : e n ≤ (1 / (4 * (B + 1))) * R n := by
      simpa only [Real.norm_eq_abs, abs_of_pos (he n), abs_of_nonneg infDist_nonneg] using hsmall'
    have hs' := (le_div_iff₀ (show 0 < 4 * (B + 1) by positivity)).mp
      (by simpa only [one_div, inv_mul_eq_div] using hs : e n ≤ R n / (4 * (B + 1)))
    change R n ≤ (2 * (B + 1)) * ‖s.eta n‖ at hr
    rw [heta] at hr
    change R n ≤ (2 * (B + 1)) * e n at hr
    linarith [hzn.2.1]
  have hDeepLimit : Tendsto (markedDepth D φ H z) (freeFilter ultra) (𝓝 ⊤) := by
    apply ENNReal.tendsto_nhds_top
    intro k
    let A := (k : ℝ) + 2
    have hA : 0 < A := by dsimp [A]; positivity
    have hA' : 0 < A + 1 := by linarith
    have hcoord : σ * (σ * A - 0) = A := by rcases hσ with hs | hs <;> rw [hs] <;> ring
    have hNestBound := hnest (-(A + 1)) (A + 1) (by linarith)
    filter_upwards [hdeep (A + 1) hA', hNestBound,
      hsections (σ * A) (mem_univ _) (hcoord.symm ▸ hA) 1 zero_lt_one,
      hD' 0, hD' (σ * A)] with n hzcl hn hsec hzero hAeq
    have hIn (r : ℝ) (h₁ : 0 ≤ r) (h₂ : r ≤ A + 1) :
        σ * r ∈ Icc (-(A + 1)) (A + 1) := by
      rcases hσ with hs | hs <;> rw [hs] <;> constructor <;> linarith
    have hstrict : 0 < σ * (σ * (A + 1) - σ * A) := by
      rcases hσ with hs | hs <;> rw [hs] <;> ring_nf <;> norm_num
    have hn' := (hn.2.2.2 (-(A + 1)) ⟨le_rfl, by linarith⟩ (A + 1)
      ⟨by linarith, le_rfl⟩ (by linarith)).1.2 _ (hIn _ hA.le (by linarith)) _
      (hIn _ hA'.le le_rfl) hstrict
    have hzin : z n ∈ annulusInnerDisk (Φ' n) (σ * A) := hAeq.symm ▸ hn' hzcl
    have hm := hsec.2.1 (z n) hzin
    change ENNReal.ofReal (σ * (σ * A - 0) - 1) ≤
      depth (annulusInnerDisk (Φ' n) 0) (φ n) (H n) (z n) at hm
    rw [hzero, hcoord] at hm
    apply lt_of_lt_of_le _ hm
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) k])).mpr
      (by dsimp [A]; linarith)
  refine ⟨β, σ, U, U, center, z, ψ, φ, hβ, hβ', hσ, h, ?_, hz, hR0, heR, hH, hDeepLimit, ?_⟩
  · filter_upwards [hgeo, hD' 0, hcenter' 0 (mem_univ _) (by simp), hpair] with n hg hd hc hp
    have hcD : center n ∈ annulusInnerDisk (Φ n) 0 := by
      rw [← hd]
      exact hc.1
    have hpairD : D12Complex.BiholomorphicPair Specs.YeChenExp.Base.unitDisk
        (annulusInnerDisk (Φ n) 0) (ψ n) (φ n) := by
      rw [← hd]
      exact hp.1
    exact ⟨hg.2.2.1, hg.2.2.2, hcD, hc.2.1, hpairD, hp.2⟩
  · intro b₀ hb₀
    obtain ⟨hm, hr⟩ := hrot b₀ hb₀
    refine ⟨?_, ?_⟩
    · filter_upwards [hm, hD' 0] with n hm' hd
      intro y hy
      have hy' : ENNReal.ofReal b₀ ≤ depth (annulusInnerDisk (Φ' n) 0) (φ n) (H n) y := by rwa [hd]
      obtain ⟨h₁, h₂⟩ := hm' y hy'
      change (f^[p n]) y ∈ annulusInnerDisk (Φ n) 0 ∧ (f^[q n]) y ∈ annulusInnerDisk (Φ n) 0
      rw [← hd]
      exact ⟨h₁, h₂⟩
    · intro ε hε
      filter_upwards [hr ε hε, hD' 0] with n hr' hd
      intro y hy
      have hy' : ENNReal.ofReal b₀ ≤ depth (annulusInnerDisk (Φ' n) 0) (φ n) (H n) y := by rwa [hd]
      exact hr' y hy'

end YeChenExp

theorem _root_.«YeChenExp».«recordMaxDepth» : _root_.«Specs».«YeChenExp».«MMaxDepth».«recordMaxDepth_type» :=
  @_root_.«YeChenExp».«recordMaxDepth_conditional» (@_root_.«YeChenExp».«record_return_data»)
