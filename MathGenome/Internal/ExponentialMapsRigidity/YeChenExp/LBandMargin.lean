import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LBandMargin
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real

noncomputable section

open Complex Filter Metric Set
open scoped Topology

namespace YeChenExp

private abbrev rightOf (u : ℝ) : Set ℂ := {z | u < z.re}

private theorem rightOf_open (u : ℝ) : IsOpen (rightOf u) :=
  isOpen_lt continuous_const continuous_re

private theorem rightOf_domain (u : ℝ) : D12Complex.IsDomain (rightOf u) :=
  ⟨⟨(↑(u + 1) : ℂ), by change u < (↑(u + 1) : ℂ).re; simp⟩,
    rightOf_open u, (convex_halfSpace_re_gt u).isPreconnected⟩

private theorem univalent_image_open {F : ℂ → ℂ} {u : ℝ}
    (hF : UnivalentOn (rightOf u) F) : IsOpen (F '' rightOf u) :=
  D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_image_open
    _ _ (rightOf_domain u) hF.1 hF.2

private theorem koebe_bound {F : ℂ → ℂ} (hF : UnivalentOn unitDisk F) :
    ∀ q ∈ unitDisk,
      ‖F q‖ ≤ ‖F 0‖ + ‖deriv F 0‖ * (‖q‖ / (1 - ‖q‖) ^ 2) := by
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hD : D12Complex.IsDomain unitDisk :=
    ⟨⟨0, h0⟩, isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  have hn := D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
    _ _ hD hF.1 hF.2 0 h0
  let f : ℂ → ℂ := fun q => (F q - F 0) / deriv F 0
  have hd {q : ℂ} (hq : q ∈ unitDisk) :
      HasDerivAt f (deriv F q / deriv F 0) q :=
    (((hF.1.2 q hq).hasDerivAt).sub_const _).div_const _
  have hf : UnivalentOn unitDisk f := by
    refine ⟨⟨isOpen_ball, fun q hq => (hd hq).differentiableAt⟩, ?_⟩
    intro x hx y hy hxy
    apply hF.2 hx hy
    exact sub_left_injective ((div_left_inj' hn).mp hxy)
  have h1 : deriv f 0 = 1 := by rw [(hd h0).deriv, div_self hn]
  intro q hq
  have hg := (koebe_growth f hf (by simp [f]) h1 q hq).2
  have heq : F q = F 0 + deriv F 0 * f q := by
    dsimp [f]
    field_simp
    ring
  nth_rw 1 [heq]
  exact (norm_add_le _ _).trans (by
    rw [norm_mul]
    gcongr)

private theorem halfPlane_growth {F : ℂ → ℂ} (hF : UnivalentOn (rightOf 0) F)
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, u ≤ z.re → ‖F z‖ ≤ C * (1 + ‖z‖) ^ 4 := by
  let ψ : ℂ → ℂ := fun q => (1 + q) / (1 - q)
  have ψden {q : ℂ} (hq : q ∈ unitDisk) : 1 - q ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    have hh := mem_ball_zero_iff.mp hq
    simp at hh
  have ψmaps {q : ℂ} (hq : q ∈ unitDisk) : ψ q ∈ rightOf 0 := by
    have hq' : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    change 0 < (ψ q).re
    simp only [ψ, div_re, add_re, one_re, sub_re, sub_im, add_im, one_im, zero_sub, zero_add]
    rw [← add_div]
    have hd : 0 < normSq (1 - q) := normSq_pos.mpr (ψden hq)
    simp only [normSq_apply, sub_re, sub_im, one_re, one_im] at hd
    apply div_pos _ hd
    have hs : ‖q‖ ^ 2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr hq') (show 0 < 1 + ‖q‖ by positivity)]
    rw [Complex.sq_norm, normSq_apply] at hs
    nlinarith
  have hψ : UnivalentOn unitDisk (F ∘ ψ) := by
    refine ⟨⟨isOpen_ball, ?_⟩, ?_⟩
    · intro q hq
      exact (hF.1.2 _ (ψmaps hq)).comp q
        (((differentiableAt_const _).add differentiableAt_id).div
          ((differentiableAt_const _).sub differentiableAt_id) (ψden hq))
    · intro v hv w hw he
      have hp := hF.2 (ψmaps hv) (ψmaps hw) he
      change (1 + v) / (1 - v) = (1 + w) / (1 - w) at hp
      have hcross := (div_eq_div_iff (ψden hv) (ψden hw)).mp hp
      linear_combination hcross / 2
  let A := ‖(F ∘ ψ) 0‖
  let B := ‖deriv (F ∘ ψ) 0‖
  refine ⟨A + B / (2 * u) ^ 2, by dsimp [A, B]; positivity, ?_⟩
  intro z hz
  let q := (z - 1) / (z + 1)
  have hd : z + 1 ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp at hre
    linarith
  have hsq : ‖z + 1‖ ^ 2 - ‖z - 1‖ ^ 2 = 4 * z.re := by
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im]
    ring
  have hlt : ‖z - 1‖ < ‖z + 1‖ := by
    nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
  have hqnorm : ‖q‖ = ‖z - 1‖ / ‖z + 1‖ := norm_div _ _
  have hq : q ∈ unitDisk := mem_ball_zero_iff.mpr (by
    rw [hqnorm, div_lt_one (norm_pos_iff.mpr hd)]
    exact hlt)
  have hψq : ψ q = z := by
    dsimp [ψ, q]
    have hqden : 1 - (z - 1) / (z + 1) ≠ 0 := ψden hq
    apply (div_eq_iff hqden).mpr
    field_simp
    ring
  have hn : ‖z + 1‖ ≤ 1 + ‖z‖ := by simpa [add_comm] using norm_add_le z 1
  have hprod : (1 - ‖q‖) * ‖z + 1‖ ^ 2 ≥ 2 * u := by
    have he : (1 - ‖q‖) * ‖z + 1‖ = ‖z + 1‖ - ‖z - 1‖ := by
      rw [hqnorm, sub_mul, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
    have hgap := sub_nonneg.mpr hlt.le
    have hgap2 := sq_nonneg (‖z + 1‖ - ‖z - 1‖)
    rw [pow_two, ← mul_assoc, he]
    nlinarith
  have hq' : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
  have hpos : 0 < 1 - ‖q‖ := sub_pos.mpr hq'
  have hinv : 1 / (1 - ‖q‖) ≤ (1 + ‖z‖) ^ 2 / (2 * u) := by
    apply (div_le_div_iff₀ hpos (by positivity)).mpr
    rw [one_mul, mul_comm ((1 + ‖z‖) ^ 2)]
    exact hprod.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hn 2) hpos.le)
  have hrat : ‖q‖ / (1 - ‖q‖) ^ 2 ≤ (1 + ‖z‖) ^ 4 / (2 * u) ^ 2 := by
    calc
      _ ≤ 1 / (1 - ‖q‖) ^ 2 := div_le_div_of_nonneg_right hq'.le (sq_nonneg _)
      _ = (1 / (1 - ‖q‖)) ^ 2 := by rw [div_pow, one_pow]
      _ ≤ ((1 + ‖z‖) ^ 2 / (2 * u)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv 2
      _ = _ := by rw [div_pow]; ring
  have hone : 1 ≤ (1 + ‖z‖) ^ 4 := one_le_pow₀ (by simp)
  have hb := koebe_bound hψ q hq
  change ‖F (ψ q)‖ ≤ A + B * (‖q‖ / (1 - ‖q‖) ^ 2) at hb
  rw [hψq] at hb
  calc
    _ ≤ A + B * (‖q‖ / (1 - ‖q‖) ^ 2) := hb
    _ ≤ A * (1 + ‖z‖) ^ 4 + B * ((1 + ‖z‖) ^ 4 / (2 * u) ^ 2) :=
      add_le_add (le_mul_of_one_le_right (norm_nonneg _) hone)
        (mul_le_mul_of_nonneg_left hrat (norm_nonneg _))
    _ = _ := by ring

/-- A polynomial growth bound suffices to apply the half-plane maximum principle. -/
private theorem norm_le_one_of_vertical_boundary {F : ℂ → ℂ} {u C : ℝ}
    (hu : 0 < u) (hC : 0 ≤ C)
    (hF : ∀ z ∈ rightOf 0, DifferentiableAt ℂ F z)
    (hg : ∀ z : ℂ, u ≤ z.re → ‖F z‖ ≤ C * (1 + ‖z‖) ^ 4)
    (hb : ∀ z : ℂ, z.re = u → ‖F z‖ ≤ 1)
    {z : ℂ} (hz : u < z.re) : ‖F z‖ ≤ 1 := by
  have hevery (ε : ℝ) (hε : 0 < ε) : ‖F z‖ ≤ ‖1 + (ε : ℂ) * z‖ ^ 5 := by
    let d : ℂ → ℂ := fun v => 1 + (ε : ℂ) * v
    let G : ℂ → ℂ := fun v => F v / d v ^ 5
    have hdre (v : ℂ) (hv : u ≤ v.re) : 1 ≤ (d v).re := by
      simp only [d, add_re, one_re, re_ofReal_mul]
      linarith [mul_nonneg hε.le (hu.le.trans hv)]
    have hd₁ (v : ℂ) (hv : u ≤ v.re) : 1 ≤ ‖d v‖ :=
      (hdre v hv).trans (le_abs_self _ |>.trans (abs_re_le_norm _))
    have hdn (v : ℂ) (hv : u ≤ v.re) : d v ≠ 0 :=
      norm_pos_iff.mp (zero_lt_one.trans_le (hd₁ v hv))
    have hdlarge (v : ℂ) (hv : u ≤ v.re) : ε * ‖v‖ ≤ ‖d v‖ := by
      have ha : ‖(ε : ℂ) * v‖ ≤ ‖d v‖ := by
        have he : ‖d v‖ ^ 2 = ‖(ε : ℂ) * v‖ ^ 2 + 1 + 2 * (ε * v.re) := by
          simp only [Complex.sq_norm, d, normSq_apply, add_re, add_im, one_re, one_im,
            zero_add, re_ofReal_mul, im_ofReal_mul]
          ring
        nlinarith [norm_nonneg (d v), norm_nonneg ((ε : ℂ) * v),
          mul_nonneg hε.le (hu.le.trans hv)]
      simpa [norm_mul, abs_of_pos hε] using ha
    let R : ℝ := ‖z‖ + 1 + 16 * C / ε ^ 5
    let V : Set ℂ := rightOf u ∩ ball 0 R
    have hopen : IsOpen V := (rightOf_open u).inter isOpen_ball
    have hvbound : closure V ⊆ {v : ℂ | u ≤ v.re} ∩ closedBall 0 R :=
      closure_minimal (fun v hv => ⟨(show u < v.re from hv.1).le, ball_subset_closedBall hv.2⟩)
        ((isClosed_le continuous_const continuous_re).inter isClosed_closedBall)
    have hdiff (v : ℂ) (hv : v ∈ closure V) : DifferentiableAt ℂ G v := by
      have hv' : u ≤ v.re := (hvbound hv).1
      exact (hF v (hu.trans_le hv')).div
        (((differentiableAt_const _).add (differentiableAt_id.const_mul _)).pow 5)
        (pow_ne_zero _ (hdn v hv'))
    have hdc : DiffContOnCl ℂ G V :=
      ⟨fun v hv => (hdiff v (subset_closure hv)).differentiableWithinAt,
        fun v hv => (hdiff v hv).continuousAt.continuousWithinAt⟩
    have hRz : ‖z‖ < R := by
      dsimp [R]
      linarith [show 0 ≤ 16 * C / ε ^ 5 by positivity]
    have hvz : z ∈ V := ⟨hz, mem_ball_zero_iff.mpr hRz⟩
    have hboundary : ∀ v ∈ frontier V, ‖G v‖ ≤ 1 := by
      intro v hv
      have hcl := hvbound hv.1
      have hvre : u ≤ v.re := hcl.1
      have hvR : ‖v‖ ≤ R := mem_closedBall_zero_iff.mp hcl.2
      have hnot : v ∉ V := by
        simpa only [hopen.interior_eq] using hv.2
      have hcases : v.re = u ∨ R = ‖v‖ := by
        by_contra! hc
        exact hnot ⟨lt_of_le_of_ne hvre (Ne.symm hc.1),
          mem_ball_zero_iff.mpr (lt_of_le_of_ne hvR (Ne.symm hc.2))⟩
      change ‖F v / d v ^ 5‖ ≤ 1
      rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.mpr (hdn v hvre)) _)]
      rcases hcases with hl | hr
      · exact (hb v hl).trans (one_le_pow₀ (hd₁ v hvre))
      · have hlarge : 1 ≤ ‖v‖ := by
          rw [← hr]
          dsimp [R]
          linarith [norm_nonneg z, show 0 ≤ 16 * C / ε ^ 5 by positivity]
        have hRlarge : 16 * C ≤ ε ^ 5 * ‖v‖ := by
          rw [mul_comm (ε ^ 5), ← div_le_iff₀ (show 0 < ε ^ 5 by positivity), ← hr]
          dsimp [R]
          linarith [norm_nonneg z]
        calc
          ‖F v‖ ≤ C * (1 + ‖v‖) ^ 4 := hg v hvre
          _ ≤ C * (2 * ‖v‖) ^ 4 := by gcongr; linarith
          _ = (16 * C) * ‖v‖ ^ 4 := by ring
          _ ≤ (ε ^ 5 * ‖v‖) * ‖v‖ ^ 4 :=
            mul_le_mul_of_nonneg_right hRlarge (by positivity)
          _ = (ε * ‖v‖) ^ 5 := by ring
          _ ≤ ‖d v‖ ^ 5 := pow_le_pow_left₀ (by positivity) (hdlarge v hvre) _
    have hG := norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_ball.subset (inter_subset_right : V ⊆ ball 0 R))
      hdc hboundary (subset_closure hvz)
    change ‖F z / d z ^ 5‖ ≤ 1 at hG
    rwa [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.mpr (hdn z hz.le)) _)] at hG
  have hcont : Continuous (fun ε : ℝ => ‖1 + (ε : ℂ) * z‖ ^ 5) := by fun_prop
  have ht : Tendsto (fun ε : ℝ => ‖1 + (ε : ℂ) * z‖ ^ 5) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    (hcont.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hevery ε hε

private theorem vertical_smaller {P : ℂ → ℂ} (hP : UnivalentOn (rightOf 0) P)
    (hn : ∀ z : ℂ, 0 < z.re → P z ≠ 0) {z₀ : ℂ} {u : ℝ}
    (hu : 0 < u) (hu₀ : u < z₀.re) :
    ∃ Y : ℝ, ‖P ((u : ℂ) + (Y : ℂ) * I)‖ < ‖P z₀‖ := by
  let F : ℂ → ℂ := fun z => P z₀ * (P z)⁻¹
  have hn₀ := hn z₀ (hu.trans hu₀)
  have hF : UnivalentOn (rightOf 0) F := by
    refine ⟨⟨rightOf_open 0, fun z hz =>
      ((hP.1.2 z hz).inv (hn z hz)).const_mul _⟩, ?_⟩
    intro v hv w hw he
    apply hP.2 hv hw
    exact inv_injective (mul_left_cancel₀ hn₀ he)
  obtain ⟨C, hC, hg⟩ := halfPlane_growth hF hu
  by_contra! hbad
  have hb (z : ℂ) (hz : z.re = u) : ‖F z‖ ≤ 1 := by
    have he : z = (u : ℂ) + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hz]
    have hp : 0 < ‖P z‖ := norm_pos_iff.mpr (hn z (hz ▸ hu))
    have hh : ‖P z₀‖ ≤ ‖P z‖ := by
      rw [he]
      exact hbad z.im
    change ‖P z₀ * (P z)⁻¹‖ ≤ 1
    rwa [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one hp]
  have hsub : F '' rightOf u ⊆ closedBall 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_closedBall_zero_iff.mpr (norm_le_one_of_vertical_boundary hu hC hF.1.2 hg hb hv)
  have hopen : IsOpen (F '' rightOf u) :=
    univalent_image_open ⟨⟨rightOf_open u, fun v hv => hF.1.2 v (hu.trans hv)⟩,
      hF.2.mono (fun _ hv => hu.trans hv)⟩
  have h₁ : (1 : ℂ) ∈ F '' rightOf u := ⟨z₀, hu₀, mul_inv_cancel₀ hn₀⟩
  have hi : (1 : ℂ) ∈ interior (closedBall 0 1 : Set ℂ) :=
    (interior_maximal hsub hopen) h₁
  simp [interior_closedBall (0 : ℂ) one_ne_zero] at hi

theorem band_margin : Specs.YeChenExp.LBandMargin.band_margin_type := by
  classical
  intro P hP hn z₀ Xminus X Xplus hminus hmx hxp hpz _
  let K := Icc Xminus Xplus
  have hK₀ : Xminus ∈ K := ⟨le_rfl, hmx.le.trans hxp.le⟩
  have hZ : 0 < z₀.re := by linarith
  let R := ‖P z₀‖
  have hR : 0 < R := norm_pos_iff.mpr (hn z₀ hZ)
  have hl (u : K) : ∃ Y : ℝ, ‖P ((u : ℝ) + (Y : ℂ) * I)‖ < R := by
    exact vertical_smaller hP hn (hminus.trans_le u.property.1) (u.property.2.trans_lt hpz)
  choose Y hY using hl
  let M : K → ℝ := fun u => (R - ‖P ((u : ℝ) + (Y u : ℂ) * I)‖) / 4
  have hM (u : K) : 0 < M u := div_pos (sub_pos.mpr (hY u)) (by norm_num)
  let L (u : K) (x : ℝ) : ℝ := ‖P ((x : ℂ) + (Y u : ℂ) * I)‖
  let V (u : K) := Ioi (0 : ℝ) ∩ L u ⁻¹' Iio (R - 2 * M u)
  have hv (u : K) : IsOpen (V u) := by
    have hcont : ContinuousOn (L u) (Ioi (0 : ℝ)) := by
      intro x hx
      have ht : ContinuousAt (fun t : ℝ => (t : ℂ) + (Y u : ℂ) * I) x := by fun_prop
      have hPcont : ContinuousAt P ((x : ℂ) + (Y u : ℂ) * I) :=
        (hP.1.2 _ (by change 0 < ((x : ℂ) + (Y u : ℂ) * I).re; simpa using hx)).continuousAt
      have hc : ContinuousAt (P ∘ fun t : ℝ => (t : ℂ) + (Y u : ℂ) * I) x :=
        ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (Y u : ℂ) * I) hPcont ht
      exact hc.norm.continuousWithinAt
    exact hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Iio
  have hcover : K ⊆ ⋃ u, V u := by
    intro x hx
    let u : K := ⟨x, hx⟩
    refine mem_iUnion.mpr ⟨u, hminus.trans_le hx.1, ?_⟩
    change L u x < R - 2 * M u
    have hh := hY u
    change L u x < R at hh
    change L u x < R - 2 * ((R - L u x) / 4)
    linarith
  obtain ⟨s, hs⟩ := (isCompact_Icc : IsCompact K).elim_finite_subcover V hv hcover
  have hsn : (↑s : Set K).Nonempty := by
    obtain ⟨u, hu, _⟩ := mem_iUnion₂.mp (hs hK₀)
    exact ⟨u, hu⟩
  obtain ⟨a, _, ha⟩ := Set.exists_min_image (↑s : Set K) M s.finite_toSet hsn
  let η := min (R / 2) (M a)
  have hη : 0 < η := lt_min (by positivity) (hM a)
  have hηR : η < R := (min_le_left _ _).trans_lt (by linarith)
  have hreal : ∀ u ∈ K, sInf (range fun y : ℝ => ‖P ((u : ℂ) + (y : ℂ) * I)‖) < R - 2 * η := by
    intro u hu
    obtain ⟨a', ha', hmem⟩ := mem_iUnion₂.mp (hs hu)
    have hbound : L a' u < R - 2 * M a' := hmem.2
    have hm : η ≤ M a' := (min_le_right _ _).trans (ha a' ha')
    have hbdd : BddBelow (range fun y : ℝ => ‖P ((u : ℂ) + (y : ℂ) * I)‖) :=
      ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
    refine (csInf_le hbdd (mem_range_self (Y a'))).trans_lt ?_
    change L a' u < R - 2 * η
    linarith
  have hplus : 0 < Xplus := hminus.trans (hmx.trans hxp)
  have hsubset : rightOf Xplus ⊆ rightOf 0 := fun _ hv => hplus.trans hv
  have hopen : IsOpen (P '' rightOf Xplus) :=
    univalent_image_open ⟨⟨rightOf_open Xplus, fun v hv => hP.1.2 v (hsubset hv)⟩,
      hP.2.mono hsubset⟩
  have hw : P z₀ ∈ P '' rightOf Xplus := mem_image_of_mem P hpz
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen (P z₀) hw
  refine ⟨η, ball (P z₀) (r / 2), hη, hηR, hreal, isOpen_ball, mem_ball_self (by positivity), ?_, ?_⟩
  · exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  · exact closure_ball_subset_closedBall.trans ((closedBall_subset_ball (by linarith)).trans hrsub)

end YeChenExp
