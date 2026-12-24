import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtMinimum
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtOppData
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFiniteTimes
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section

namespace YeChenII

open Filter Set
open scoped Topology NNReal
open RtMinimumSpec

private theorem norm_lt_of_mem_disk {z c : ℂ} {r : ℝ} (h : z ∈ disk c r) :
    ‖z - c‖ < r :=
  by simpa only [dist_eq_norm] using (Metric.mem_ball.mp h)

private theorem mark_coordinates {z : ℂ} (h : ‖z - Complex.I‖ ≤ 1 / 50) :
    |z.re| ≤ 1 / 50 ∧ 49 / 50 ≤ z.im ∧ z.im ≤ 51 / 50 := by
  have hre := (Complex.abs_re_le_norm (z - Complex.I)).trans h
  have him := (Complex.abs_im_le_norm (z - Complex.I)).trans h
  simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero] at hre him
  exact ⟨hre, by linarith [(abs_le.mp him).1], by linarith [(abs_le.mp him).2]⟩

private theorem lower_mark_coordinates {z : ℂ} (h : ‖z - (-Complex.I)‖ ≤ 1 / 50) :
    |z.re| ≤ 1 / 50 ∧ -(51 / 50) ≤ z.im ∧ z.im ≤ -(49 / 50) := by
  obtain ⟨hre, hlo, hhi⟩ := mark_coordinates (z := -z) (by
    rw [show -z - Complex.I = -(z - (-Complex.I)) by ring, norm_neg]
    exact h)
  simp only [Complex.neg_re, Complex.neg_im, abs_neg] at hre hlo hhi
  exact ⟨hre, by linarith, by linarith⟩

private theorem rectangle_mono {A : OppositeChoice} {s t : ℝ} (h : s ≤ t) :
    oppositeRectangle A t ⊆ oppositeRectangle A s := by
  rintro z ⟨h₁, h₂, h₃⟩
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem rectangle_geometry (A : OppositeChoice) (ha : 0 < A.a)
    (ha' : A.a ≤ 1 / 800) (hb : A.b ≤ 1 / 100)
    (hm : ‖A.zMinus - (-Complex.I)‖ ≤ 1 / 50)
    (hp : ‖A.zPlus - Complex.I‖ ≤ 1 / 50) :
    A.zMinus ∈ oppositeRectangle A 0 ∧ A.zPlus ∈ oppositeRectangle A 0 ∧
    Metric.closedBall 0 (3 / 4) ⊆ oppositeRectangle A 0 ∧
    oppositeRectangle A (-(8 * A.b + 5 * Real.sqrt A.a)) ⊆ closedCoordinateSquare (7 / 2) := by
  have hr := Real.sqrt_pos.2 ha
  have hr' : Real.sqrt A.a ≤ 1 / 20 := by
    apply (Real.sqrt_le_iff).2
    constructor <;> linarith
  obtain ⟨hmr, hml, hmu⟩ := lower_mark_coordinates hm
  obtain ⟨hpr, hpl, hpu⟩ := mark_coordinates hp
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · intro z hz
    have hn : ‖z‖ ≤ 3 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hre := (Complex.abs_re_le_norm z).trans hn
    have him := abs_le.mp ((Complex.abs_im_le_norm z).trans hn)
    exact ⟨by linarith, by linarith [him.1], by linarith [him.2]⟩
  · rintro z ⟨hre, hlo, hhi⟩
    exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem identityOppositeChoice : identityOppositeChoice_type := by
  intro d f μ ν I hI hb
  rcases hI with ⟨_, ha, hab, _, hs, hj, hk, ⟨δ, hδ, hT⟩, hB, _, _, _, _, _, hm, hp, _, _⟩
  let A : OppositeChoice :=
    { a := I.a₀, b := I.b₀, sign := I.sign, changeDomain := univ, change := id,
      zMinus := I.cMinus, zPlus := I.cPlus, exactTime := I.exactTime,
      oppositeTime := I.oppositeTime }
  change IsOppositeChoice f I A
  have ha' : I.a₀ ≤ 1 / 800 := by linarith
  obtain ⟨hzM, hzP, _, hU⟩ := rectangle_geometry A ha ha' hb
    (le_trans (norm_lt_of_mem_disk hm.1).le (by norm_num))
    (le_trans (norm_lt_of_mem_disk hp.1).le (by norm_num))
  let V := oppositeRectangle A (-(6 * A.b + 4 * Real.sqrt A.a))
  have hV : V ⊆ closedCoordinateSquare 4 := by
    have hVU : V ⊆ oppositeRectangle A (-(8 * A.b + 5 * Real.sqrt A.a)) := by
      apply rectangle_mono
      have hb' : 0 ≤ A.b := by change 0 ≤ I.b₀; linarith
      linarith [Real.sqrt_nonneg A.a]
    intro z hz
    obtain ⟨hx, hy⟩ := hU (hVU hz)
    exact ⟨by linarith, by linarith⟩
  have hV₅ : V ⊆ RtRectangleDefSpec.trimmedRectangle 5 5 (-δ) := by
    intro z hz
    obtain ⟨hx, hy⟩ := hV hz
    exact ⟨by linarith, by linarith⟩
  have hD : oppositeChartDomain I A = I.domain := by
    change univ ∩ id ⁻¹' I.domain = I.domain
    simp
  have hC : oppositeChart I A = I.chart := rfl
  refine ⟨ha, le_rfl, hab, le_rfl, hs, hj, hk, ⟨⟨isOpen_univ, ?_⟩, Function.injective_id.injOn⟩,
    subset_univ _, hzM, hzP, rfl, rfl, ?_, ?_, ?_⟩
  · exact fun z _ => differentiableAt_id
  · intro z hz
    change max ‖id z - z‖ ‖deriv id z - 1‖ ≤ I.a₀ - I.a₀
    simp
  · change ChartPowerOn f I.exactTime (oppositeChartDomain I A) (oppositeChart I A) V
      (fun z => z + (I.sign * I.a₀ : ℝ))
    rw [hD, hC]
    exact ⟨hV₅.trans hT.1, hT.2.1.mono_left hV₅, fun z hz => hT.2.2 z (hV₅ hz)⟩
  · change ChartPowerNearTranslation f I.oppositeTime (oppositeChartDomain I A)
      (oppositeChart I A) V (-(I.sign * I.b₀ : ℝ) : ℂ) (I.η * I.b₀)
    rw [hD, hC]
    exact ⟨hV.trans hB.1, fun z hz => hB.2 z (hV hz)⟩

private theorem choice_geometry {d : ℕ} {f : Rat d} {μ : CoefficientSpec.SphereCoefficient univ}
    {ν : UnitPhase} {I : OppositeInitialData} (hI : IsOppositeInitialData f μ ν I)
    (hb : I.b₀ ≤ 1 / 100) {A : OppositeChoice} (hA : IsOppositeChoice f I A) :
    I.a₀ ≤ 1 / 800 ∧
    Metric.closedBall 0 (3 / 4) ⊆ oppositeRectangle A 0 ∧
    oppositeRectangle A (-(8 * A.b + 5 * Real.sqrt A.a)) ⊆ oppositeChartDomain I A := by
  rcases hI with ⟨_, _, h₀, _, _, _, _, _, hB, _, _, _, _, _, hm, hp, _, _⟩
  rcases hA with ⟨ha, ha₀, hab, hb₀, _, _, _, _, hU, hzM, hzP, hCM, hCP, hbudget, _, _⟩
  have ha' : I.a₀ ≤ 1 / 800 := by linarith
  have hnonneg : 0 ≤ 8 * A.b + 5 * Real.sqrt A.a := by
    linarith [Real.sqrt_nonneg A.a]
  have hRU : oppositeRectangle A 0 ⊆ oppositeRectangle A (-(8 * A.b + 5 * Real.sqrt A.a)) :=
    rectangle_mono (by linarith)
  have hclose z hz := (le_max_left _ _).trans (hbudget z hz)
  have mark {z c w : ℂ} (hz : z ∈ oppositeRectangle A 0) (hc : A.change z = c)
      (hw : c ∈ disk w (1 / 100)) : ‖z - w‖ ≤ 1 / 50 := by
    have hn := hclose z (hRU hz)
    rw [hc, norm_sub_rev] at hn
    have ht := norm_add_le (z - c) (c - w)
    rw [show (z - c) + (c - w) = z - w by ring] at ht
    linarith [norm_lt_of_mem_disk hw]
  obtain ⟨_, _, hball, hrect⟩ := rectangle_geometry A ha (ha₀.trans ha') (hb₀.trans hb)
    (mark hzM hCM hm.1) (mark hzP hCP hp.1)
  refine ⟨ha', hball, fun z hz => ⟨hU hz, hB.1 ?_⟩⟩
  obtain ⟨hre, him⟩ := hrect hz
  have hn := hclose z hz
  have hre' := Complex.abs_re_le_norm (A.change z - z)
  have him' := Complex.abs_im_le_norm (A.change z - z)
  simp only [Complex.sub_re, Complex.sub_im] at hre' him'
  exact ⟨by linarith [abs_sub_abs_le_abs_sub (A.change z).re z.re],
    by linarith [abs_sub_abs_le_abs_sub (A.change z).im z.im]⟩

private theorem change_sub_id_bound {d : ℕ} {f : Rat d} {I : OppositeInitialData}
    {A : OppositeChoice} (hA : IsOppositeChoice f I A)
    (hball : Metric.closedBall (0 : ℂ) (3 / 4) ⊆ oppositeRectangle A 0) :
    ∀ x ∈ Metric.closedBall (0 : ℂ) (3 / 4), ∀ y ∈ Metric.closedBall (0 : ℂ) (3 / 4),
      ‖(A.change y - y) - (A.change x - x)‖ ≤ (I.a₀ - A.a) * ‖y - x‖ := by
  rcases hA with ⟨ha, _, hab, _, _, _, _, hC, hU, _, _, _, _, hbudget, _, _⟩
  have hBU : Metric.closedBall (0 : ℂ) (3 / 4) ⊆
      oppositeRectangle A (-(8 * A.b + 5 * Real.sqrt A.a)) :=
    hball.trans (rectangle_mono (by linarith [Real.sqrt_nonneg A.a]))
  intro x hx y hy
  apply (convex_closedBall (0 : ℂ) (3 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun z => deriv A.change z - 1) _ _ hx hy
  · intro z hz
    exact ((hC.1.2 z (hU (hBU hz))).hasDerivAt.sub (hasDerivAt_id z)).hasDerivWithinAt
  · intro z hz
    exact (le_max_right _ _).trans (hbudget z (hBU hz))

theorem oppositeChoiceMargins : oppositeChoiceMargins_type := by
  intro d f μ ν I hI hb A hA
  obtain ⟨ha₀, hball, hdomain⟩ := choice_geometry hI hb hA
  have hbound := change_sub_id_bound hA hball
  rcases hA with ⟨ha, _, hab, _, _, _, _, _, _, _, _, _, _, hbudget, _, _⟩
  let D := Metric.closedBall (0 : ℂ) (1 / 2)
  have hD : D ⊆ Metric.closedBall (0 : ℂ) (3 / 4) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hDU := (hD.trans hball).trans (rectangle_mono
    (A := A) (s := -(8 * A.b + 5 * Real.sqrt A.a)) (t := 0)
    (by linarith [Real.sqrt_nonneg A.a]))
  refine ⟨hdomain, hD.trans hball, ?_⟩
  intro w hw
  have hwn : ‖w‖ ≤ 1 / 3 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  -- A fixed point of this map is a preimage of w under the chart change.
  let F : ℂ → ℂ := fun z => w - (A.change z - z)
  have hmaps : MapsTo F D D := by
    intro z hz
    have hn := (le_max_left _ _).trans (hbudget z (hDU hz))
    have ht := norm_sub_le w (A.change z - z)
    change dist (F z) 0 ≤ 1 / 2
    rw [dist_zero_right]
    change ‖w - (A.change z - z)‖ ≤ 1 / 2
    linarith
  have hcontract : ContractingWith (1 / 2) (hmaps.restrict F D D) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (F x) (F y) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (x : ℂ) (y : ℂ)
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, F]
    rw [show w - (A.change x - x) - (w - (A.change y - y)) =
      (A.change y - y) - (A.change x - x) by ring, norm_sub_rev (x : ℂ) (y : ℂ)]
    exact (hbound x (hD x.2) y (hD y.2)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨z, hz, hfixed, _, _⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps hcontract
    (Metric.mem_closedBall_self (x := (0 : ℂ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))) (edist_ne_top _ _)
  change w - (A.change z - z) = z at hfixed
  exact ⟨z, hz, by linear_combination -hfixed⟩

theorem markedDisplacementBounds : markedDisplacementBounds_type := by
  intro d f μ ν I hI hb A hA
  obtain ⟨ha₀, hball, _⟩ := choice_geometry hI hb hA
  obtain ⟨_, _, hcover⟩ := oppositeChoiceMargins f μ ν I hI hb A hA
  have hbound := change_sub_id_bound hA hball
  obtain ⟨hchart, _, _, _, _, _, _, _, _, _, _, _, _, hstar, _, _, _, _⟩ := hI
  rcases hA with ⟨ha, haI, hab, _, hs, _, _, _, _, _, _, _, _, _, hT, _⟩
  have hc : I.cStar ∈ Metric.closedBall (0 : ℂ) (1 / 3) := by
    have hn := norm_lt_of_mem_disk hstar.1
    rw [sub_zero] at hn
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  obtain ⟨z, hz, hzC⟩ := hcover hc
  let v : ℂ := (A.sign * A.a : ℝ)
  have hv : ‖v‖ = A.a := by
    change ‖((A.sign * A.a : ℝ) : ℂ)‖ = A.a
    rcases hs with hs | hs <;>
      simp [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hz₀ : ‖z‖ ≤ 1 / 2 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hzB : z ∈ Metric.closedBall (0 : ℂ) (3 / 4) :=
    Metric.closedBall_subset_closedBall (by norm_num) hz
  have hwB : z + v ∈ Metric.closedBall (0 : ℂ) (3 / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_add_le z v]
  have hzV : z ∈ oppositeRectangle A (-(6 * A.b + 4 * Real.sqrt A.a)) :=
    rectangle_mono (by linarith [Real.sqrt_nonneg A.a]) (hball hzB)
  have hzDom := hT.1 hzV
  have hwDom : z + v ∈ oppositeChartDomain I A := hT.2.1 hzV
  have horbit : ratIterate f A.exactTime (I.chart I.cStar) = I.chart (A.change (z + v)) := by
    rw [← hzC]
    exact hT.2.2 z hzV
  have hzIn : I.cStar ∈ I.domain := hzC ▸ hzDom.2
  have hwIn : A.change (z + v) ∈ I.domain := hwDom.2
  have hreturn : I.cStar ∈ chartReturnDomain f A.exactTime I.domain I.chart :=
    ⟨hzIn, ⟨_, hwIn, horbit.symm⟩⟩
  have hInv : LimitSpec.chartInverse I.domain I.chart
      (ratIterate f A.exactTime (I.chart I.cStar)) = A.change (z + v) := by
    rw [horbit]
    exact hchart.2.leftInvOn_invFunOn hwIn
  refine ⟨hreturn, ?_⟩
  change A.a / 2 ≤ ‖LimitSpec.chartInverse I.domain I.chart
      (ratIterate f A.exactTime (I.chart I.cStar)) - I.cStar‖ ∧
    ‖LimitSpec.chartInverse I.domain I.chart
      (ratIterate f A.exactTime (I.chart I.cStar)) - I.cStar‖ ≤ 2 * A.a
  rw [hInv, ← hzC]
  let Δ := A.change (z + v) - A.change z
  have herr := hbound z hzB (z + v) hwB
  change ‖(A.change (z + v) - (z + v)) - (A.change z - z)‖ ≤ _ at herr
  rw [show (A.change (z + v) - (z + v)) - (A.change z - z) = Δ - v by dsimp [Δ]; ring,
    add_sub_cancel_left, hv] at herr
  have hlo := norm_sub_norm_le v Δ
  have hhi := norm_sub_norm_le Δ v
  rw [hv, norm_sub_rev v Δ] at hlo
  rw [hv] at hhi
  have he : ‖Δ - v‖ ≤ A.a / 2 :=
    herr.trans (by nlinarith [mul_le_mul_of_nonneg_right (show I.a₀ - A.a ≤ 1 / 2 by linarith) ha.le])
  change A.a / 2 ≤ ‖Δ‖ ∧ ‖Δ‖ ≤ 2 * A.a
  constructor <;> linarith

theorem existsMarkedDisplacementMinimum : existsMarkedDisplacementMinimum_type := by
  classical
  intro d f hd μ ν I hI hb hJ
  let D := disk (0 : ℂ) (1 / 4)
  let times : Set ℕ := {j | ∃ A : OppositeChoice, IsOppositeChoice f I A ∧ A.exactTime = j}
  have hI' := hI
  obtain ⟨hchart, _, _, _, _, _, _, _, hB, _, _, _, _, hstar, _, _, _, _⟩ := hI'
  have hD : D ⊆ I.domain := by
    intro z hz
    have hn := norm_lt_of_mem_disk hz
    rw [sub_zero] at hn
    exact hB.1 ⟨(Complex.abs_re_le_norm z).trans (by linarith),
      (Complex.abs_im_le_norm z).trans (by linarith)⟩
  have hstarD : I.cStar ∈ D := Metric.ball_subset_ball (by norm_num) hstar.1
  have hfin : times.Finite := by
    apply (finiteUnivalentIterateTimes_subdisk f hd I.chart I.domain 0 (1 / 4)
      (by norm_num) hD hchart ⟨_, mem_image_of_mem _ hstarD, hJ⟩).subset
    rintro j ⟨A, hA, rfl⟩
    obtain ⟨_, hhalf, hcover⟩ := oppositeChoiceMargins f μ ν I hI hb A hA
    rcases hA with ⟨ha, _, hab, _, _, hj, _, hC, _, _, _, _, _, _, hT, _⟩
    have hsmall : D ⊆ Metric.closedBall (0 : ℂ) (1 / 3) :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
    have hV : Metric.closedBall (0 : ℂ) (1 / 2) ⊆
        oppositeRectangle A (-(6 * A.b + 4 * Real.sqrt A.a)) :=
      hhalf.trans (rectangle_mono (by linarith [Real.sqrt_nonneg A.a]))
    refine ⟨hj, ?_⟩
    intro x hx y hy he
    obtain ⟨z, hz, hzC⟩ := hcover (hsmall hx)
    obtain ⟨w, hw, hwC⟩ := hcover (hsmall hy)
    simp only [Function.comp_apply, ← hzC, ← hwC] at he
    have htZ := hT.2.2 z (hV hz)
    have htW := hT.2.2 w (hV hw)
    change ratIterate f A.exactTime (I.chart (A.change z)) =
      I.chart (A.change (z + (A.sign * A.a : ℝ))) at htZ
    change ratIterate f A.exactTime (I.chart (A.change w)) =
      I.chart (A.change (w + (A.sign * A.a : ℝ))) at htW
    have hZ := hT.2.1 (hV hz)
    have hW := hT.2.1 (hV hw)
    have he' := hC.2 hZ.1 hW.1 (hchart.2 hZ.2 hW.2 (htZ.symm.trans (he.trans htW)))
    exact hzC.symm.trans ((congrArg A.change (add_right_cancel he')).trans hwC)
  have hne : times.Nonempty := ⟨I.exactTime, _, identityOppositeChoice f μ ν I hI hb, rfl⟩
  -- This value depends only on the exact time in the original chart.
  let value : ℕ → ℝ := fun j =>
    ‖LimitSpec.chartInverse I.domain I.chart (ratIterate f j (I.chart I.cStar)) - I.cStar‖
  obtain ⟨j, ⟨A, hA, hAj⟩, hj⟩ := times.exists_min_image value hfin hne
  subst j
  obtain ⟨hret, _, _⟩ := markedDisplacementBounds f μ ν I hI hb A hA
  refine ⟨hfin, A, hA, hret, fun B hB' => ?_⟩
  obtain ⟨hretB, _, _⟩ := markedDisplacementBounds f μ ν I hI hb B hB'
  exact ⟨hretB, hj B.exactTime ⟨B, hB', rfl⟩⟩

theorem eventuallyMarkedDisplacementMinimum : eventuallyMarkedDisplacementMinimum_type := by
  intro d f hd μ l ν data hseq
  have hsmall : ∀ᶠ n in l, (data n).b₀ ≤ 1 / 100 :=
    (hseq.2.2.2.1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))).mono
      (fun _ h => h.le)
  filter_upwards [hseq.2.2.1, hsmall] with n hI hb
  have hI' := hI
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hgood, hstar, _, _, _, _⟩ := hI'
  have hJ := (hgood _ hstar.2).2.1
  obtain ⟨_, A, hA⟩ := existsMarkedDisplacementMinimum f hd μ ν (data n) hI hb hJ
  exact ⟨A, hA, markedDisplacementBounds f μ ν (data n) hI hb A hA.1⟩

end YeChenII
