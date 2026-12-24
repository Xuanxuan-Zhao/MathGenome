import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtOrder
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.TermReverse
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCoincidence
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtChooseBasis
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.TermReverse
open Filter Set Function Metric
open scoped Topology

namespace YeChenII
namespace RtOrder

open DiskSpec (S sphereFinite sphereInfty finiteChart)
open QuarterSpec
open RtTranslationsSpec (RecordedTranslation)

open private det_abs_le from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtChooseBasis
open private iterate_eqOn_overlap iterate_add_commute sphereHolomorphic_iterate
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCoincidence
open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

private theorem det_zsmul_add (a m : ℤ) (b c : ℂ) :
    RtTranslationsSpec.translationDet b (a • b + m • c) = (m : ℝ) * RtTranslationsSpec.translationDet b c := by
  simp only [RtTranslationsSpec.translationDet, zsmul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  ring

private theorem independent_of_det_ne {b c : ℂ} (h : RtTranslationsSpec.translationDet b c ≠ 0) :
    RtTranslationsSpec.TranslationDirectionsIndependent b c := by
  unfold RtTranslationsSpec.TranslationDirectionsIndependent
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
  have hre := congrArg Complex.re ha
  have him := congrArg Complex.im ha
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
    zero_mul, add_zero, sub_zero] at hre him
  have h₀ : a 0 * RtTranslationsSpec.translationDet b c = 0 := by
    unfold RtTranslationsSpec.translationDet
    linear_combination c.im * hre - c.re * him
  have h₁ : a 1 * RtTranslationsSpec.translationDet b c = 0 := by
    unfold RtTranslationsSpec.translationDet
    linear_combination b.re * him - b.im * hre
  fin_cases i
  · exact (mul_eq_zero.mp h₀).resolve_right h
  · exact (mul_eq_zero.mp h₁).resolve_right h

/-- In a decomposed pair, the transverse determinant controls the second
integer, even if the first basis vector has vanishing length. -/
private theorem coefficient_bound {κ δ D K : ℝ} {a m : ℤ} {b c w : ℂ}
    (_hκ : 0 < κ) (hδ : 0 < δ) (_hD : 0 < D)
    (hdet : κ * δ * D ≤ |RtTranslationsSpec.translationDet b c|)
    (hw : w = a • b + m • c) (hb : ‖b‖ ≤ K * δ) :
    |(m : ℝ)| * (κ * D) ≤ K * ‖w‖ := by
  have hh : |(m : ℝ)| * (κ * δ * D) ≤ K * δ * ‖w‖ := by
    calc
      _ ≤ |(m : ℝ)| * |RtTranslationsSpec.translationDet b c| :=
        mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
      _ = |RtTranslationsSpec.translationDet b w| := by rw [hw, det_zsmul_add, abs_mul]
      _ ≤ ‖b‖ * ‖w‖ := det_abs_le b w
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  apply (mul_le_mul_iff_left₀ hδ).mp
  convert hh using 1 <;> ring

/-- A proper-time pair of bounded displacement rules out a large time quotient. -/
private theorem proper_pair_bounds_quotient {κ δ D K Q : ℝ} {a m h t j : ℤ}
    {b c w : ℂ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hD : 0 < D)
    (hC : ‖c‖ ≤ D) (hbD : ‖b‖ ≤ D) (hb : ‖b‖ ≤ K * δ)
    (hdet : κ * δ * D ≤ |RtTranslationsSpec.translationDet b c|) (hw : w = a • b + m • c)
    (hw₀ : ‖w‖ ≤ Q * D) (ht : 0 < t) (hj : 0 < j) (hjh : j < h)
    (hjEq : j = a * h + m * t) :
    ((t / h : ℤ) : ℝ) * ‖b‖ ≤ (Q + K * Q / κ + 1) * D := by
  have hh : 0 < h := hj.trans hjh
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left (le_trans (norm_nonneg b) hb) hδ
  have hm₀ : m ≠ 0 := by
    intro he
    simp [he] at hjEq
    by_cases ha : a ≤ 0
    · have := mul_nonpos_of_nonpos_of_nonneg ha hh.le
      omega
    · have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ a) hh.le
      simp only [one_mul] at this
      omega
  have hm : |(m : ℝ)| ≤ K * Q / κ := by
    apply (le_div_iff₀ hκ).mpr
    apply (mul_le_mul_iff_left₀ hD).mp
    calc
      _ = |(m : ℝ)| * (κ * D) := by ring
      _ ≤ K * ‖w‖ := coefficient_bound hκ hδ hD hdet hw hb
      _ ≤ (K * Q) * D := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw₀ hK
  have hab : |(a : ℝ)| * ‖b‖ ≤ (Q + K * Q / κ) * D := by
    have he : a • b = w - m • c := by rw [hw, add_sub_cancel_right]
    calc
      _ = ‖a • b‖ := by rw [norm_zsmul (𝕜 := ℝ), Real.norm_eq_abs]
      _ ≤ ‖w‖ + ‖m • c‖ := by rw [he]; exact norm_sub_le _ _
      _ ≤ Q * D + (K * Q / κ) * D := by
        rw [norm_zsmul (𝕜 := ℝ), Real.norm_eq_abs]
        exact add_le_add hw₀ (mul_le_mul hm hC (norm_nonneg _) ((abs_nonneg _).trans hm))
      _ = _ := by ring
  have htime : t ≤ (|a| + 1) * h := by
    have hmul : t ≤ |m| * t := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (by have := abs_pos.mpr hm₀; omega : (1 : ℤ) ≤ |m|) ht.le
    have he : |m| * t = |j - a * h| := by
      rw [show j - a * h = m * t by rw [hjEq]; ring, abs_mul, abs_of_pos ht]
    calc
      _ ≤ |m| * t := hmul
      _ = |j - a * h| := he
      _ ≤ |j| + |a * h| := abs_sub _ _
      _ ≤ (|a| + 1) * h := by
        rw [abs_of_pos hj, abs_mul, abs_of_pos hh, add_mul, one_mul]
        omega
  have hdiv : t / h ≤ |a| + 1 := by
    have hlt : t / h < (|a| + 1) + 1 := (Int.ediv_lt_iff_lt_mul hh).mpr (by
      rw [add_mul, one_mul]
      omega)
    omega
  have hdiv' : ((t / h : ℤ) : ℝ) ≤ |(a : ℝ)| + 1 := by exact_mod_cast hdiv
  calc
    _ ≤ (|(a : ℝ)| + 1) * ‖b‖ := mul_le_mul_of_nonneg_right hdiv' (norm_nonneg _)
    _ = |(a : ℝ)| * ‖b‖ + ‖b‖ := by ring
    _ ≤ (Q + K * Q / κ) * D + D := add_le_add hab hbD
    _ = _ := by ring

/-- A small reverse translation with sufficiently accurate direction
cannot have a positive time in the recorded lattice. -/
private theorem reverse_pair_not_positive {κ δ D : ℝ} {a m h t j : ℤ}
    {b c w : ℂ} (hκ : 0 < κ) (hδ : 0 < δ) (hD : 0 < D)
    (hdet : κ * δ * D ≤ |RtTranslationsSpec.translationDet b c|)
    (hw : w = a • b + m • c) (hj : j = a * h + m * t)
    (hh : 0 < h) (hjt : 0 < j)
    (hclose : ‖w / (D : ℂ) + b / (‖b‖ : ℂ)‖ < 1)
    (hsmall : |RtTranslationsSpec.translationDet b w| < κ * δ * D) : False := by
  have hm : m = 0 := by
    by_contra hn
    have hm₁ : (1 : ℝ) ≤ |(m : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |m| by have := abs_pos.mpr hn; omega)
    have hcontra : |RtTranslationsSpec.translationDet b c| ≤ |RtTranslationsSpec.translationDet b w| := by
      rw [hw, det_zsmul_add, abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm₁ (abs_nonneg _)
    exact (hsmall.not_ge (hdet.trans hcontra))
  rw [hm, zero_mul, add_zero] at hj
  have ha : 0 < a := by
    by_contra hna
    have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hna) hh.le
    omega
  have hb : b ≠ 0 := by
    rintro rfl
    simp [RtTranslationsSpec.translationDet] at hdet
    exact (mul_pos (mul_pos hκ hδ) hD).not_ge hdet
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  rw [hm, zero_smul, add_zero] at hw
  have he : w / (D : ℂ) + b / (‖b‖ : ℂ) =
      (((a : ℝ) / D + 1 / ‖b‖ : ℝ) : ℂ) * b := by
    rw [hw, zsmul_eq_mul]
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hclose
  have hunit : (1 / ‖b‖) * ‖b‖ = 1 := by field_simp
  rw [add_mul, hunit] at hclose
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha.le
  exact (not_lt_of_ge (le_add_of_nonneg_left
    (mul_nonneg (div_nonneg ha' hD.le) hbn.le))) hclose

/-- An iterate expressed in the chart, uniformly close to a unit translation
on a DiskSpec.disk of radius 20, is itself a translation if the chart has the two
exact positive iterate steps. -/
private theorem exact_reverse_on_disk {f : S → S} {Y : ℂ → S} {F : ℂ → ℂ}
    {r : ℝ} {ξ A B v : ℂ} {h t j : ℕ}
    (hY : InjOn Y (ball 0 r)) (hF : DiskSpec.HolomorphicOn (ball ξ 20) F)
    (hv : ‖v‖ = 1) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hind : RtTranslationsSpec.TranslationDirectionsIndependent A B)
    (hr : ‖ξ‖ + 30 < r)
    (hm : ∀ z ∈ ball ξ 20, f^[j] (Y z) = Y (F z))
    (hc : ∀ z ∈ ball ξ 20, ‖F z - z + v‖ < 1)
    (hs : ∀ z ∈ ball ξ 22,
      f^[h] (Y z) = Y (z + A) ∧ f^[t] (Y z) = Y (z + B)) :
    EqOn F (fun z => z + (F ξ - ξ)) (ball ξ 20) := by
  have hdist {z : ℂ} (hz : z ∈ ball ξ 20) : ‖F z - ξ‖ < 22 := by
    have hz' := mem_ball.mp hz
    rw [dist_eq_norm] at hz'
    have h := norm_sub_le (F z - z + v) v
    rw [add_sub_cancel_right, hv] at h
    have h' := norm_add_le (F z - z) (z - ξ)
    rw [sub_add_sub_cancel] at h'
    linarith [hc z hz]
  have hperiod (s : ℕ) (u : ℂ) (hu : ‖u‖ ≤ 1)
      (hstep : ∀ z ∈ ball ξ 22, f^[s] (Y z) = Y (z + u))
      (z : ℂ) (hz : z ∈ ball ξ 20) (hzu : z + u ∈ ball ξ 20) :
      F (z + u) - (z + u) = F z - z := by
    have hz22 : z ∈ ball ξ 22 := ball_subset_ball (by norm_num) hz
    have hF22 : F z ∈ ball ξ 22 := by simpa only [mem_ball, dist_eq_norm] using hdist hz
    have hmem (x : ℂ) (hx : ‖x - ξ‖ < 23) : x ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]
      have hh := norm_add_le (x - ξ) ξ
      rw [sub_add_cancel] at hh
      linarith
    have hFu : ‖F z + u - ξ‖ < 23 := by
      rw [add_sub_right_comm]
      linarith [norm_add_le (F z - ξ) u, hdist hz]
    have hEq : Y (F (z + u)) = Y (F z + u) := by
      rw [← hm _ hzu, ← hstep z hz22, iterate_add_commute f j s,
        hm z hz, hstep _ hF22]
    have he := hY (hmem _ ((hdist hzu).trans (by norm_num))) (hmem _ hFu) hEq
    rw [he]
    abel
  let P : Set ℂ := {z | ∃ u v : ℝ, u ∈ Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) ∧
    v ∈ Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) ∧ z = ξ + u • A + v • B}
  have hP : P ⊆ ball ξ 20 := by
    rintro _ ⟨u, v', hu, hv', rfl⟩
    rw [mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    have hau : |u| ≤ 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hav : |v'| ≤ 2 := abs_le.mpr ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
    apply (norm_add_le _ _).trans_lt
    simp only [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul hau hA (norm_nonneg A) (by norm_num),
      mul_le_mul hav hB (norm_nonneg B) (by norm_num)]
  have hdom : DiskSpec.IsDomain (ball ξ 20) :=
    ⟨⟨ξ, mem_ball_self (by norm_num)⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩
  have hhol : DiskSpec.HolomorphicOn (ball ξ 20) (fun z => F z - z) :=
    ⟨isOpen_ball, fun z hz => (hF.2 z hz).sub differentiableAt_id⟩
  have he := eqOn_const_of_local_periods (ball ξ 20) (fun z => F z - z) ξ A B (1 / 8)
    hdom hhol hind (by norm_num) (by norm_num) hP
    (fun z hz hza => hperiod h A hA (fun z hz => (hs z hz).1) z (hP hz) (hP hza))
    (fun z hz hzb => hperiod t B hB (fun z hz => (hs z hz).2) z (hP hz) (hP hzb))
  intro z hz
  exact sub_eq_iff_eq_add'.mp (he hz)

private theorem quotient_diverges {U : LimitSpec.FreeUltrafilter} {D : ℕ → ℝ}
    {h t : ℕ → ℤ} {b : ℕ → ℂ}
    (hpos : ∀ᶠ n in LimitSpec.freeFilter U, 0 < D n ∧ 0 < h n ∧ 0 < t n)
    (hn : ¬ LimitSpec.ScaleIsBigO (LimitSpec.freeFilter U)
      (fun n => ((t n / h n : ℤ) : ℝ) * ‖b n‖) D) :
    ∀ L : ℝ, ∀ᶠ n in LimitSpec.freeFilter U,
      L * D n < ((t n / h n : ℤ) : ℝ) * ‖b n‖ := by
  intro L
  change ∀ᶠ n in U.val.toFilter, L * D n < ((t n / h n : ℤ) : ℝ) * ‖b n‖
  simp only [← not_le]
  apply Ultrafilter.eventually_not.mpr
  intro he
  apply hn
  refine ⟨hpos.mono (fun _ hn => hn.1), Asymptotics.isBigO_iff.mpr ⟨L, ?_⟩⟩
  filter_upwards [he, hpos] with n hn hp
  rw [Real.norm_of_nonneg hp.1.le, Real.norm_of_nonneg]
  · exact hn
  · have ht : (0 : ℝ) ≤ ((t n / h n : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_nonneg hp.2.2.le hp.2.1.le
    exact mul_nonneg ht (norm_nonneg _)

private theorem scale_ratio_tendsto_zero {U : LimitSpec.FreeUltrafilter}
    {δ D : ℕ → ℝ} {h t : ℕ → ℤ} {b : ℕ → ℂ}
    (hp : ∀ᶠ n in LimitSpec.freeFilter U, 0 < δ n ∧ δ n ≤ D n ∧ 0 < h n)
    (hord : (∃ L : ℝ, ∀ᶠ n in LimitSpec.freeFilter U, D n ≤ L * δ n) →
      ∀ᶠ n in LimitSpec.freeFilter U, t n < h n)
    (hdiv : ∀ L : ℝ, ∀ᶠ n in LimitSpec.freeFilter U,
      L * D n < ((t n / h n : ℤ) : ℝ) * ‖b n‖) :
    Tendsto (fun n => δ n / D n) (LimitSpec.freeFilter U) (𝓝 0) := by
  have hnot : ¬ ∃ L : ℝ, ∀ᶠ n in LimitSpec.freeFilter U, D n ≤ L * δ n := by
    intro he
    have hh := hord he
    have hfalse : ∀ᶠ n in LimitSpec.freeFilter U, False := by
      filter_upwards [hp, hh, hdiv 0] with n hnp hnh hnd
      have ht : t n / h n < 1 := (Int.ediv_lt_iff_lt_mul hnp.2.2).mpr
        (by simpa using hnh)
      have he' : ((t n / h n : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : t n / h n ≤ 0)
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg he' (norm_nonneg _)))
        (by simpa using hnd)
    exact U.val.neBot.ne (eventually_false_iff_eq_bot.mp hfalse)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact hp.mono fun _ hn => hx.trans_le (div_nonneg hn.1.le (hn.1.le.trans hn.2.1))
  · intro ε hε
    have hl : ∀ᶠ n in LimitSpec.freeFilter U, ¬ D n ≤ (1 / ε) * δ n :=
      Ultrafilter.eventually_not.mpr (fun he => hnot ⟨_, he⟩)
    filter_upwards [hl, hp] with n hn hp
    rw [div_lt_iff₀ (hp.1.trans_le hp.2.1)]
    have hh : δ n / ε < D n := by simpa [div_eq_mul_inv, mul_comm] using lt_of_not_ge hn
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hh

private theorem recorded_of_rescaled_translation {f : S → S} {Y : ℂ → S}
    {D R : ℝ} {z₀ ξ τ : ℂ} {j : ℕ}
    (hD : 0 < D) (hr : ‖z₀‖ + D * (‖ξ‖ + 20 + ‖τ‖) < R)
    (hw : D * ‖τ‖ ≤ Real.sqrt R)
    (he : ∀ z ∈ ball ξ 20,
      f^[j] (Y (z₀ + (D : ℂ) * z)) = Y (z₀ + (D : ℂ) * (z + τ))) :
    RecordedTranslation f R Y (j : ℤ) ((D : ℂ) * τ) := by
  let g (y : ℂ) := (y - z₀) / (D : ℂ)
  let V := g ⁻¹' ball ξ 20
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hg (y : ℂ) : z₀ + (D : ℂ) * g y = y := by
    dsimp [g]
    rw [mul_div_cancel₀ _ hDc, add_sub_cancel]
  have hg' (z : ℂ) : g (z₀ + (D : ℂ) * z) = z := by
    simp [g, hDc]
  have hnorm : ‖(D : ℂ)‖ = D := by simp [abs_of_pos hD]
  refine ⟨by rwa [norm_mul, hnorm], j, Or.inl ⟨rfl, V, ?_, ?_, ?_⟩⟩
  · exact isOpen_ball.preimage ((continuous_id.sub continuous_const).div_const _)
  · refine ⟨z₀ + (D : ℂ) * ξ, ?_⟩
    change g (z₀ + (D : ℂ) * ξ) ∈ ball ξ 20
    rw [hg']
    exact mem_ball_self (by norm_num)
  · intro y hy
    change g y ∈ ball ξ 20 at hy
    have hh := mem_ball.mp hy
    rw [dist_eq_norm] at hh
    have hs : ‖g y‖ ≤ ‖g y - ξ‖ + ‖ξ‖ := by
      simpa only [sub_add_cancel] using norm_add_le (g y - ξ) ξ
    have hc (s : ℂ) (hs' : ‖s‖ ≤ ‖ξ‖ + 20 + ‖τ‖) :
        z₀ + (D : ℂ) * s ∈ DiskSpec.disk 0 R := by
      apply mem_ball_zero_iff.mpr
      calc
        _ ≤ ‖z₀‖ + ‖(D : ℂ) * s‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + D * (‖ξ‖ + 20 + ‖τ‖) := by
          rw [norm_mul, hnorm]
          gcongr
        _ < R := hr
    have hmul : z₀ + (D : ℂ) * (g y + τ) = y + (D : ℂ) * τ := by
      rw [mul_add, ← add_assoc, hg]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hg y]
      exact hc _ (by linarith [norm_nonneg τ])
    · rw [← hmul]
      exact hc _ (by linarith [norm_add_le (g y) τ])
    · simpa only [hg, hmul] using he _ hy

private theorem reverse_pair_det_bound {b w : ℂ} {D : ℝ} (hD : 0 < D) :
    |RtTranslationsSpec.translationDet b w| ≤
      ‖b‖ * D * ‖w / (D : ℂ) + b / (‖b‖ : ℂ)‖ := by
  let x := w / (D : ℂ) + b / (‖b‖ : ℂ)
  have he : (D : ℂ) * x = w + ((D / ‖b‖ : ℝ) : ℂ) * b := by
    dsimp [x]
    push_cast
    rw [mul_add, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hD.ne')]
    ring
  have hd : RtTranslationsSpec.translationDet b ((D : ℂ) * x) = RtTranslationsSpec.translationDet b w := by
    rw [he]
    simp only [RtTranslationsSpec.translationDet, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [← hd]
  simpa [norm_mul, abs_of_pos hD, mul_assoc] using det_abs_le b ((D : ℂ) * x)

private theorem omitted_point_scale_bound {F : ℂ → ℂ} {r : ℝ} {a : ℂ}
    (hr : 0 < r) (hF : DiskSpec.UnivalentOn (ball 0 r) F)
    (ha : a ∉ F '' ball 0 r) :
    ‖deriv F 0‖ ≤ 4 * ‖a - F 0‖ / r := by
  apply (le_div_iff₀ hr).mpr
  have hh : a ∉ ball (F 0) (r * ‖deriv F 0‖ / 4) :=
    fun h => ha (quarter F 0 r hr hF h)
  rw [mem_ball, dist_eq_norm, not_lt] at hh
  linarith

private theorem affine_normalized {F : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hF : DiskSpec.UnivalentOn (ball 0 r) F) :
    let ℓ := deriv F 0
    let U := fun z => (F z - F 0) / ℓ
    ℓ ≠ 0 ∧ DiskSpec.UnivalentOn (ball 0 r) U ∧ U 0 = 0 ∧ deriv U 0 = 1 := by
  dsimp
  have hf := univalent_deriv_ne hr hF (mem_ball_self hr)
  refine ⟨hf, ⟨⟨isOpen_ball, fun z hz => ?_⟩, ?_⟩, by simp, ?_⟩
  · exact ((hF.1.2 z hz).sub_const _).div_const _
  · intro x hx y hy hxy
    apply hF.2 hx hy
    have he := (div_left_inj' hf).mp hxy
    linear_combination he
  · have hh := (((hF.1.2 0 (mem_ball_self hr)).hasDerivAt).sub_const (F 0)).div_const
        (deriv F 0)
    simp [hf]

private theorem affine_normalized_with_inverse {F : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hF : DiskSpec.UnivalentOn (ball 0 r) F) :
    let U := fun z => (F z - F 0) / deriv F 0
    ∃ V : ℂ → ℂ, DiskSpec.HolomorphicOn (ball 0 (r / 16)) V ∧
      MapsTo V (ball 0 (r / 16)) (ball 0 r) ∧
      (∀ z ∈ ball 0 (r / 16), U (V z) = z) ∧
      (∀ z, ‖z‖ ≤ r / 64 → ‖V z‖ ≤ 2 * ‖z‖) := by
  let U := fun z => (F z - F 0) / deriv F 0
  obtain ⟨hℓ, hU, hU0, hU'⟩ := affine_normalized hr hF
  have hi : DiskSpec.UnivalentOn (ball (0 : ℂ) r) (id : ℂ → ℂ) :=
    ⟨⟨isOpen_ball, fun _ _ => differentiableAt_id⟩, injective_id.injOn⟩
  obtain ⟨V, hV, _, hmap, he, hb⟩ := orderedChartTransition r id U hr hi hU
    (by simp [U])
    (by rw [hU']; simp)
  exact ⟨V, hV, hmap, he, hb⟩

private theorem affine_normalized_estimates {C : ℝ}
    (hc : ∀ (F : ℂ → ℂ) (a : ℂ) (R : ℝ), 0 < R →
      DiskSpec.UnivalentOn (DiskSpec.disk a R) F →
      ∀ z ∈ closedBall a (R / 2), ∀ w ∈ closedBall a (R / 2),
        ‖deriv F z / deriv F w - 1‖ ≤ C * (‖z - w‖ / R) ∧
        (z ≠ w →
          ‖((F z - F w) / (z - w)) / deriv F w - 1‖ ≤ C * (‖z - w‖ / R)))
    {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hF : DiskSpec.UnivalentOn (ball 0 r) F)
    {z w : ℂ} (hz : z ∈ closedBall 0 (r / 2)) (hw : w ∈ closedBall 0 (r / 2)) :
    let U := fun z => (F z - F 0) / deriv F 0
    ‖deriv U z - 1‖ ≤ C * (‖z‖ / r) ∧
    ‖U z - U w - (z - w)‖ ≤
      ‖z - w‖ * (C * (‖w‖ / r) +
        (1 + C * (‖w‖ / r)) * (C * (‖z - w‖ / r))) := by
  let U := fun z => (F z - F 0) / deriv F 0
  have hzero : (0 : ℂ) ∈ closedBall 0 (r / 2) := mem_closedBall_self (by positivity)
  have hz' : z ∈ ball (0 : ℂ) r :=
    closedBall_subset_ball (by linarith) hz
  have hw' : w ∈ ball (0 : ℂ) r :=
    closedBall_subset_ball (by linarith) hw
  have hℓ := univalent_deriv_ne hr hF (mem_ball_self hr)
  have hd := univalent_deriv_ne hr hF hw'
  have hu' : deriv U z = deriv F z / deriv F 0 :=
    ((((hF.1.2 z hz').hasDerivAt).sub_const _).div_const _).deriv
  refine ⟨by simpa [hu'] using (hc F 0 r hr hF z hz 0 hzero).1, ?_⟩
  by_cases he : z = w
  · subst w
    simp
  let S := ((F z - F w) / (z - w)) / deriv F w
  let A := deriv F w / deriv F 0
  have hS := (hc F 0 r hr hF z hz w hw).2 he
  have hA : ‖A - 1‖ ≤ C * (‖w‖ / r) := by
    simpa [A] using (hc F 0 r hr hF w hw 0 hzero).1
  have hAn : ‖A‖ ≤ 1 + C * (‖w‖ / r) := by
    have ht := norm_add_le (A - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at ht
    linarith
  have hU : U z - U w - (z - w) = (z - w) * ((A - 1) + A * (S - 1)) := by
    dsimp [U, A, S]
    field_simp [hℓ, hd, sub_ne_zero.mpr he]
    ring
  rw [hU, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ‖A - 1‖ + ‖A * (S - 1)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      exact add_le_add hA (mul_le_mul hAn hS (norm_nonneg _)
        ((norm_nonneg _).trans hAn))

/-- After the affine reverse step has been transferred to the return chart,
the periodicity and lattice bounds force a contradiction at that index. -/
private theorem reverse_step_obstruction {f : S → S} {Y : ℂ → S} {F : ℂ → ℂ}
    {R r D δ C κ : ℝ} {ξ z₀ b c : ℂ} {h t j : ℕ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hD : 0 < D) (hh : 0 < h) (hj : 0 < j)
    (hbδ : δ ≤ ‖b‖) (hbC : ‖b‖ ≤ C * δ) (hbD : ‖b‖ ≤ D) (hcD : ‖c‖ ≤ D)
    (hdet : κ * δ * D ≤ |RtTranslationsSpec.translationDet b c|)
    (hR : ‖z₀‖ + D * (‖ξ‖ + 22) < R)
    (hR' : 2 * D ≤ Real.sqrt R)
    (hr : ‖ξ‖ + 30 < r)
    (hY : InjOn (fun z => Y (z₀ + (D : ℂ) * z)) (ball 0 r))
    (hF : DiskSpec.HolomorphicOn (ball ξ 20) F)
    (hm : ∀ z ∈ ball ξ 20,
      f^[j] (Y (z₀ + (D : ℂ) * z)) = Y (z₀ + (D : ℂ) * F z))
    (hε : ∀ z ∈ ball ξ 20,
      ‖F z - z + b / (‖b‖ : ℂ)‖ < min 1 (κ / (C + 1)))
    (hs : ∀ z ∈ ball ξ 22,
      f^[h] (Y (z₀ + (D : ℂ) * z)) = Y (z₀ + (D : ℂ) * (z + b / (D : ℂ))) ∧
      f^[t] (Y (z₀ + (D : ℂ) * z)) = Y (z₀ + (D : ℂ) * (z + c / (D : ℂ))))
    (hdec : ∀ w, RecordedTranslation f R Y (j : ℤ) w → ‖w‖ ≤ 2 * D →
      ∃ a m : ℤ, w = a • b + m • c ∧ (j : ℤ) = a * (h : ℤ) + m * (t : ℤ)) :
    False := by
  have hb : 0 < ‖b‖ := hδ.trans_le hbδ
  have hC : 0 < C := by
    by_contra! hn
    exact (mul_nonpos_of_nonpos_of_nonneg hn hδ.le).not_gt (hb.trans_le hbC)
  have hnormD : ‖(D : ℂ)‖ = D := by simp [abs_of_pos hD]
  have hbn : ‖b / (‖b‖ : ℂ)‖ = 1 := by simp [hb.ne']
  have hind : RtTranslationsSpec.TranslationDirectionsIndependent (b / (D : ℂ)) (c / (D : ℂ)) := by
    apply independent_of_det_ne
    have he : RtTranslationsSpec.translationDet (b / (D : ℂ)) (c / (D : ℂ)) =
        (1 / D) ^ 2 * RtTranslationsSpec.translationDet b c := by
      simp only [div_eq_mul_inv, ← Complex.ofReal_inv, RtTranslationsSpec.translationDet,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [he]
    exact mul_ne_zero (by positivity) (abs_pos.mp ((mul_pos (mul_pos hκ hδ) hD).trans_le hdet))
  have hnormb : ‖b / (D : ℂ)‖ ≤ 1 := by rw [norm_div, hnormD]; exact (div_le_one hD).mpr hbD
  have hnormc : ‖c / (D : ℂ)‖ ≤ 1 := by rw [norm_div, hnormD]; exact (div_le_one hD).mpr hcD
  have he := exact_reverse_on_disk hY hF hbn hnormb hnormc hind hr hm
    (fun z hz => (hε z hz).trans_le (min_le_left ..)) hs
  let τ := F ξ - ξ
  let w := (D : ℂ) * τ
  have hξ : ξ ∈ ball ξ 20 := mem_ball_self (by norm_num)
  have hτ₁ : ‖τ + b / (‖b‖ : ℂ)‖ < min 1 (κ / (C + 1)) := hε ξ hξ
  have hτ₂ : ‖τ‖ < 2 := by
    have ht := norm_sub_le (τ + b / (‖b‖ : ℂ)) (b / (‖b‖ : ℂ))
    rw [add_sub_cancel_right, hbn] at ht
    linarith [hτ₁.trans_le (min_le_left ..)]
  have hw₀ : ‖w‖ ≤ 2 * D := by
    simp only [w, norm_mul, hnormD]
    linarith [mul_le_mul_of_nonneg_left hτ₂.le hD.le]
  have hrec : RecordedTranslation f R Y (j : ℤ) w := by
    refine recorded_of_rescaled_translation (ξ := ξ) (z₀ := z₀) hD ?_ ?_ ?_
    · apply lt_of_le_of_lt _ hR
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (show ‖ξ‖ + 20 + ‖τ‖ ≤ ‖ξ‖ + 22 by linarith) hD.le) _
    · linarith [mul_le_mul_of_nonneg_left hτ₂.le hD.le]
    · intro z hz
      simpa only [he hz] using hm z hz
  obtain ⟨a, m, hw, hjt⟩ := hdec w hrec hw₀
  have hew : w / (D : ℂ) = τ := by
    dsimp [w]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hD.ne')
  have hwdet := reverse_pair_det_bound (b := b) (w := w) hD
  rw [hew] at hwdet
  have hsmall : |RtTranslationsSpec.translationDet b w| < κ * δ * D := by
    have hτ := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp
      (hτ₁.trans_le (min_le_right ..))
    have hτ' : C * ‖τ + b / (‖b‖ : ℂ)‖ < κ := by
      linarith [norm_nonneg (τ + b / (‖b‖ : ℂ))]
    have hp := mul_lt_mul_of_pos_right hτ' (mul_pos hδ hD)
    calc
      _ ≤ ‖b‖ * D * ‖τ + b / (‖b‖ : ℂ)‖ := hwdet
      _ ≤ C * δ * D * ‖τ + b / (‖b‖ : ℂ)‖ := by gcongr
      _ < _ := by convert hp using 1 <;> ring
  exact reverse_pair_not_positive hκ hδ hD hdet hw hjt (by exact_mod_cast hh)
    (by exact_mod_cast hj) (by rw [hew]; exact hτ₁.trans_le (min_le_left ..)) hsmall

private theorem transfer_reverse_step {d : ℕ} (f : RatdefsSpec.Rat d)
    {Y : ℂ → S} {U V : ℂ → ℂ} {ξ x ℓ v : ℂ} {ε : ℝ} {j : ℕ}
    (hℓ : ℓ ≠ 0) (hε₁ : ε ≤ 1) (hv : ‖v‖ = 1)
    (hU : DiskSpec.HolomorphicOn (ball ξ 20) U)
    (hV : DiskSpec.HolomorphicOn (ball ξ 30) V)
    (h₁ : ∀ z ∈ ball ξ 20, ‖U z - z‖ < ε / 3)
    (h₂ : ∀ z ∈ ball ξ 30, ‖V z - z‖ < ε / 3 ∧ U (V z) = z)
    (hY₁ : ∀ z ∈ ball ξ 20, Y z = sphereFinite (x + ℓ * U z))
    (hY₂ : ∀ z ∈ ball ξ 30, Y (V z) = sphereFinite (x + ℓ * U (V z)))
    (hstep : ∀ z ∈ closedBall ξ 40, ∃ w : ℂ,
      (f.val^[j]) (sphereFinite (x + ℓ * z)) = sphereFinite (x + ℓ * w) ∧
        ‖w - z + v‖ < ε / 3) :
    ∃ F : ℂ → ℂ, DiskSpec.HolomorphicOn (ball ξ 20) F ∧
      ∀ z ∈ ball ξ 20, (f.val^[j]) (Y z) = Y (F z) ∧ ‖F z - z + v‖ < ε := by
  let G := RtShiftSpec.smallReturnAffineConjugate f j x ℓ
  have hG {z : ℂ} (hz : z ∈ closedBall ξ 40) :
      (f.val^[j]) (sphereFinite (x + ℓ * z)) = sphereFinite (x + ℓ * G z) ∧
      ‖G z - z + v‖ < ε / 3 := by
    obtain ⟨w, hw, hwr⟩ := hstep z hz
    have hEq : G z = w := by
      simp only [G, RtShiftSpec.smallReturnAffineConjugate, RatdefsSpec.ratIterate,
        RtShiftSpec.smallReturnAffineChart, hw]
      change (D12Complex.finiteCoordinate (D12Complex.sphereFinite (x + ℓ * w)) - x) / ℓ = w
      rw [D12Complex.finiteCoordinate_sphereFinite, add_sub_cancel_left,
        mul_div_cancel_left₀ _ hℓ]
    rw [hEq]
    exact ⟨hw, hwr⟩
  have hU40 : MapsTo U (ball ξ 20) (ball ξ 40) := by
    intro z hz
    have h := norm_add_le (U z - z) (z - ξ)
    rw [sub_add_sub_cancel] at h
    have hu := h₁ z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    linarith
  have hGU : MapsTo (G ∘ U) (ball ξ 20) (ball ξ 30) := by
    intro z hz
    have hAz := (hG (ball_subset_closedBall (hU40 hz))).2
    have hT := norm_sub_le (G (U z) - U z + v) v
    rw [add_sub_cancel_right, hv] at hT
    have hS := norm_add_le (G (U z) - U z) (U z - z)
    rw [sub_add_sub_cancel] at hS
    have hL := norm_add_le (G (U z) - z) (z - ξ)
    rw [sub_add_sub_cancel] at hL
    have hz' : ‖z - ξ‖ < 20 := by simpa only [mem_ball, dist_eq_norm] using hz
    rw [mem_ball, dist_eq_norm, comp_apply]
    linarith [h₁ z hz]
  have hGh : DiskSpec.HolomorphicOn (ball ξ 40) G := by
    refine ⟨isOpen_ball, fun z hz => ?_⟩
    let p := sphereFinite (x + ℓ * z)
    have hin : p ∈ finiteChart.source := OnePoint.coe_ne_infty _
    have hout : (f.val^[j]) p ∈ finiteChart.source := by
      have heq := (hG (ball_subset_closedBall hz)).1
      change (f.val^[j]) (sphereFinite (x + ℓ * z)) ∈ finiteChart.source
      rw [heq]
      exact OnePoint.coe_ne_infty _
    obtain ⟨W, hzW, hW⟩ := ((Germs.holomorphic_iff
      (M := .sphere) (N := .sphere) univ (f.val^[j])).mp
      (sphereHolomorphic_iterate f j)).2 p (mem_univ _) |>.2
        .finite .finite hin hout
    have hD := hW.2 _ hzW
    change DifferentiableAt ℂ (finiteChart ∘ f.val^[j] ∘ sphereFinite) (x + ℓ * z) at hD
    have ha : DifferentiableAt ℂ (fun u : ℂ => x + ℓ * u) z :=
      (differentiableAt_id.const_mul ℓ).const_add x
    exact (((hD.comp z ha).sub_const x).div_const ℓ)
  let F := V ∘ G ∘ U
  refine ⟨F, ⟨isOpen_ball, fun z hz => (hV.2 _ (hGU hz)).comp z
    ((hGh.2 _ (hU40 hz)).comp z (hU.2 _ hz))⟩, ?_⟩
  intro z hz
  have hm := hGU hz
  obtain ⟨hstep', herr⟩ := hG (ball_subset_closedBall (hU40 hz))
  change G (U z) ∈ ball ξ 30 at hm
  have he := h₂ _ hm
  refine ⟨?_, ?_⟩
  · change (f.val^[j]) (Y z) = Y (V (G (U z)))
    rw [hY₁ z hz, hY₂ _ hm, he.2]
    exact hstep'
  · have h1 := norm_add_le (F z - G (U z)) (G (U z) - U z + v)
    have h2 := norm_add_le ((F z - G (U z)) + (G (U z) - U z + v)) (U z - z)
    have h3 : ((F z - G (U z)) + (G (U z) - U z + v)) + (U z - z) = F z - z + v := by abel
    rw [h3] at h2
    linarith [he.1, h₁ z hz, show ‖F z - G (U z)‖ < ε / 3 from he.1]

private theorem no_proper_recorded {U : LimitSpec.FreeUltrafilter} {f : S → S}
    {R δ D : ℕ → ℝ} {Y : ℕ → ℂ → S} {b c : ℕ → ℂ} {h t : ℕ → ℤ}
    {M C κ : ℝ} (hκ : 0 < κ)
    (hdata : ∀ᶠ n in LimitSpec.freeFilter U,
      0 < t n ∧ 0 < δ n ∧ δ n ≤ D n ∧ D n ≤ M ∧ ‖b n‖ ≤ C * δ n ∧
      ‖b n‖ ≤ D n ∧ ‖c n‖ ≤ D n ∧
      κ * δ n * D n ≤ |RtTranslationsSpec.translationDet (b n) (c n)|)
    (hdec : ∀ K ≥ (0 : ℝ), ∀ᶠ n in LimitSpec.freeFilter U, ∀ (j : ℤ) (w : ℂ),
      RecordedTranslation f (R n) (Y n) j w → ‖w‖ ≤ K →
      ∃ a m : ℤ, w = a • b n + m • c n ∧ j = a * h n + m * t n)
    (hdiv : ∀ L : ℝ, ∀ᶠ n in LimitSpec.freeFilter U,
      L * D n < ((t n / h n : ℤ) : ℝ) * ‖b n‖) :
    ∀ K ≥ (0 : ℝ), ∀ᶠ n in LimitSpec.freeFilter U, ∀ (j : ℤ) (w : ℂ),
      0 < j → j < h n → ‖w‖ ≤ K * D n → ¬ RecordedTranslation f (R n) (Y n) j w := by
  intro K hK
  filter_upwards [hdata, hdec (max (K * M) 0) (le_max_right ..), hdiv (K + C * K / κ + 1)]
    with n hdata hn hl j w hj hjh hw hr
  obtain ⟨ht, hδ, hδD, hDM, hbC, hbD, hcD, hdet⟩ := hdata
  have hwM : ‖w‖ ≤ max (K * M) 0 :=
    (hw.trans (mul_le_mul_of_nonneg_left hDM hK)).trans (le_max_left ..)
  obtain ⟨a, m, hwEq, hjEq⟩ := hn j w hr hwM
  exact (not_lt_of_ge (proper_pair_bounds_quotient hκ hδ (hδ.trans_le hδD)
    hcD hbD hbC hdet hwEq hw ht hj hjh hjEq)) hl

private theorem no_proper_chart_hits {d : ℕ} {f : RatdefsSpec.Rat d} (hd : 2 ≤ d)
    {l : Filter ℕ} {R D : ℕ → ℝ} {Y : ℕ → ℂ → S} {b z₀ A B : ℕ → ℂ}
    {h : ℕ → ℤ} {p q : ℕ → ℕ} {M : ℝ}
    (hR : Tendsto R l atTop)
    (hy : ∀ᶠ n in l, DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 (R n)) (Y n) ∧
      0 < p n ∧ 0 < q n ∧ ‖A n‖ ≤ M ∧ ‖B n‖ ≤ M ∧
      RtTranslationsSpec.translationDet (A n) (B n) ≠ 0 ∧
      RecordedTranslation f.val (R n) (Y n) (p n : ℤ) (A n) ∧
      RecordedTranslation f.val (R n) (Y n) (q n : ℤ) (B n) ∧
      0 < h n ∧ RecordedTranslation f.val (R n) (Y n) (h n) (b n) ∧
      0 < D n ∧ D n ≤ M ∧ ‖b n‖ ≤ D n ∧ ‖z₀ n‖ ≤ 1)
    (hn : ∀ K ≥ (0 : ℝ), ∀ᶠ n in l, ∀ (j : ℤ) (w : ℂ),
      0 < j → j < h n → ‖w‖ ≤ K * D n → ¬ RecordedTranslation f.val (R n) (Y n) j w) :
    ∀ K ≥ (0 : ℝ), ∀ᶠ n in l, ∀ (j : ℕ) (z : ℂ), 0 < j → j < (h n).toNat →
      ‖z‖ ≤ K → RatdefsSpec.ratIterate f j (Y n (z₀ n)) ≠ Y n (z₀ n + (D n : ℂ) * z) := by
  intro K hK
  have hco := recordedTranslation_of_coincidence f hd l R Y p q A B M hR
    (hy.mono (fun n ⟨hY, hp, hq, hA, hB, hind, hrA, hrB, _⟩ =>
      ⟨hY, hp, hq, hA, hB, independent_of_det_ne hind,
        iterate_eqOn_overlap hp hY.1 hrA, iterate_eqOn_overlap hq hY.1 hrB⟩))
    (max M (1 + M * K))
  filter_upwards [hco, hy, hn K hK] with n ho hy hn j z hj hjh hz he
  obtain ⟨_, _, _, _, _, _, _, _, hpos, hrec, hD, hDM, hbD, hz₀⟩ := hy
  have hcast : ((h n).toNat : ℤ) = h n := Int.toNat_of_nonneg hpos.le
  have hnormD : ‖(D n : ℂ)‖ = D n := by simp [abs_of_pos hD]
  have hnorm : ‖(D n : ℂ) * z‖ ≤ D n * K := by
    rw [norm_mul, hnormD]
    gcongr
  have hM : 0 ≤ M := hD.le.trans hDM
  have hnorm₂ : ‖z₀ n + (D n : ℂ) * z‖ ≤ max M (1 + M * K) := by
    calc
      _ ≤ ‖z₀ n‖ + ‖(D n : ℂ) * z‖ := norm_add_le _ _
      _ ≤ 1 + M * K := add_le_add hz₀ (hnorm.trans (mul_le_mul_of_nonneg_right hDM hK))
      _ ≤ _ := le_max_right ..
  have hr := ho (h n).toNat j (b n) (z₀ n) (z₀ n + (D n : ℂ) * z)
    ((hbD.trans hDM).trans (le_max_left ..))
    (hz₀.trans ((by linarith [mul_nonneg hM hK] : 1 ≤ 1 + M * K).trans (le_max_right ..)))
    hnorm₂ (hcast.symm ▸ hrec) hj hjh he
  rw [add_sub_cancel_left] at hr
  exact hn (j : ℤ) ((D n : ℂ) * z) (by exact_mod_cast hj)
    (hcast ▸ (by exact_mod_cast hjh : (j : ℤ) < ((h n).toNat : ℤ)))
    (by simpa only [mul_comm] using hnorm) hr

/-- Estimates for both affine transition maps on fixed compact disks.
The inverse is only used in its guaranteed DiskSpec.disk of definition. -/
private theorem affine_normalization_limits {l : Filter ℕ} {r : ℕ → ℝ} {F : ℕ → ℂ → ℂ}
    {a : ℂ} {M : ℝ}
    (hr : Tendsto r l atTop)
    (hF : ∀ᶠ n in l, 0 < r n ∧ DiskSpec.UnivalentOn (ball 0 (r n)) (F n) ∧
      a ∉ F n '' ball 0 (r n) ∧ ‖F n 0‖ ≤ M) :
    let U := fun n z => (F n z - F n 0) / deriv (F n) 0
    Tendsto (fun n => ‖deriv (F n) 0‖) l (𝓝 0) ∧
    ∃ V : ℕ → ℂ → ℂ,
      (∀ᶠ n in l, deriv (F n) 0 ≠ 0 ∧ DiskSpec.UnivalentOn (ball 0 (r n)) (U n) ∧
        DiskSpec.UnivalentOn (ball 0 (r n / 16)) (V n) ∧
        MapsTo (V n) (ball 0 (r n / 16)) (ball 0 (r n)) ∧
        (∀ z ∈ ball 0 (r n / 16), U n (V n z) = z) ∧
        ∀ z, ‖z‖ ≤ r n / 64 → ‖V n z‖ ≤ 2 * ‖z‖) ∧
      ∀ K ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ z, ‖z‖ ≤ K →
        ‖U n z - z‖ < ε ∧ ‖V n z - z‖ < ε ∧
        ‖deriv (U n) z - 1‖ < ε := by
  intro U
  classical
  have hs : Tendsto (fun n => ‖deriv (F n) 0‖) l (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun x hx => Eventually.of_forall (fun _ => hx.trans_le (norm_nonneg _)), ?_⟩
    intro x hx
    filter_upwards [hF, hr.eventually_gt_atTop (4 * (‖a‖ + M) / x)] with n hn hrn
    obtain ⟨hr₀, hf, ha, hcen⟩ := hn
    have h₁ := omitted_point_scale_bound hr₀ hf ha
    have h₂ : ‖a - F n 0‖ ≤ ‖a‖ + M :=
      (norm_sub_le _ _).trans (add_le_add_right hcen _)
    apply h₁.trans_lt
    exact (div_lt_iff₀ hr₀).mpr (by linarith [(div_lt_iff₀ hx).mp hrn])
  have hinv (n : ℕ) (hn : 0 < r n ∧ DiskSpec.UnivalentOn (ball 0 (r n)) (F n) ∧
      a ∉ F n '' ball 0 (r n) ∧ ‖F n 0‖ ≤ M) :=
    affine_normalized_with_inverse hn.1 hn.2.1
  let V (n : ℕ) : ℂ → ℂ := if hn : 0 < r n ∧ DiskSpec.UnivalentOn (ball 0 (r n)) (F n) ∧
      a ∉ F n '' ball 0 (r n) ∧ ‖F n 0‖ ≤ M then (hinv n hn).choose else id
  have hV : ∀ᶠ n in l, deriv (F n) 0 ≠ 0 ∧ DiskSpec.UnivalentOn (ball 0 (r n)) (U n) ∧
        DiskSpec.UnivalentOn (ball 0 (r n / 16)) (V n) ∧
        MapsTo (V n) (ball 0 (r n / 16)) (ball 0 (r n)) ∧
        (∀ z ∈ ball 0 (r n / 16), U n (V n z) = z) ∧
        ∀ z, ‖z‖ ≤ r n / 64 → ‖V n z‖ ≤ 2 * ‖z‖ := by
    filter_upwards [hF] with n hn
    obtain ⟨hℓ, hU, _, _⟩ := affine_normalized hn.1 hn.2.1
    obtain ⟨hVh, hVm, hVU, hVb⟩ := (hinv n hn).choose_spec
    simp only [V, dite_eq_left hn]
    refine ⟨hℓ, hU, ⟨hVh, ?_⟩, hVm, hVU, hVb⟩
    intro z hz w hw he
    exact (hVU z hz).symm.trans ((congrArg (U n) he).trans (hVU w hw))
  refine ⟨hs, V, hV, ?_⟩
  intro K hK ε hε
  obtain ⟨C, hC, hCest⟩ := koebeHalfDiskQuotients
  filter_upwards [hF, hV, hr.eventually_gt_atTop
    (max (64 * K) (max (C * (2 * K) / ε) (C * (2 * K)^2 / ε)))] with n hn hv hrn z hz
  have hr₀ := hn.1
  have hK₂ : 2 * K ≤ r n / 2 := by linarith [(le_max_left _ _).trans_lt hrn]
  have hK₆₄ : K < r n / 64 := by linarith [(le_max_left _ _).trans_lt hrn]
  have hEst (w : ℂ) (hw : ‖w‖ ≤ 2 * K) : ‖U n w - w‖ < ε := by
    have hw₀ : w ∈ closedBall (0 : ℂ) (r n / 2) :=
      mem_closedBall_zero_iff.mpr (hw.trans hK₂)
    have hh := (affine_normalized_estimates hCest hr₀ hn.2.1 hw₀
      (mem_closedBall_self (by positivity : 0 ≤ r n / 2))).2
    have hU₀ : U n 0 = 0 := by simp [U]
    change ‖U n w - U n 0 - (w - 0)‖ ≤ _ at hh
    simp only [hU₀, sub_zero, norm_zero, zero_div, mul_zero, zero_add, add_zero, one_mul] at hh
    apply hh.trans_lt
    have he₁ : ‖w‖ * (C * (‖w‖ / r n)) ≤ C * (2 * K)^2 / r n := by
      rw [← mul_div_assoc, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hr₀.le
      calc
        ‖w‖ * (C * ‖w‖) = C * (‖w‖ * ‖w‖) := by ring
        _ ≤ _ := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hw hw (norm_nonneg _) (by positivity)) hC.le
    refine he₁.trans_lt ((div_lt_iff₀ hr₀).mpr ?_)
    have he₃ : C * (2 * K)^2 / ε < r n :=
      (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hrn)
    linarith [(div_lt_iff₀ hε).mp he₃]
  have hzz : z ∈ ball (0 : ℂ) (r n / 16) :=
    mem_ball_zero_iff.mpr (hz.trans_lt (by linarith))
  refine ⟨hEst z (by linarith), ?_, ?_⟩
  · have hVz : ‖V n z‖ ≤ 2 * K :=
      (hv.2.2.2.2.2 z (hz.trans hK₆₄.le)).trans (by gcongr)
    have hh := hEst (V n z) hVz
    rw [hv.2.2.2.2.1 z hzz, norm_sub_rev] at hh
    exact hh
  · have hz₀ : z ∈ closedBall (0 : ℂ) (r n / 2) :=
      mem_closedBall_zero_iff.mpr (by linarith)
    apply ((affine_normalized_estimates hCest hr₀ hn.2.1 hz₀
      (mem_closedBall_self (by positivity : 0 ≤ r n / 2))).1).trans_lt
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hr₀).mpr
    have he₂ : C * (2 * K) / ε < r n :=
      (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hrn)
    linarith [(div_lt_iff₀ hε).mp he₂, mul_le_mul_of_nonneg_left hz hC.le,
      mul_nonneg hC.le hK]

private theorem affine_separation {d : ℕ} {l : Filter ℕ} {f : RatdefsSpec.Rat d}
    {Z : ℕ → ℂ → S} {x ℓ : ℕ → ℂ} {V : ℕ → ℂ → ℂ} {h : ℕ → ℕ}
    (hcenter : ∀ᶠ n in l, Z n 0 = sphereFinite (x n) ∧ ℓ n ≠ 0)
    (hV : ∀ K > (0 : ℝ), ∀ᶠ n in l, ∀ w : ℂ, ‖w‖ < K →
      ‖V n w‖ ≤ 2 * K ∧ Z n (V n w) = sphereFinite (x n + ℓ n * w))
    (hsep : ∀ K ≥ (0 : ℝ), ∀ᶠ n in l, ∀ (j : ℕ) (z : ℂ),
      0 < j → j < h n → ‖z‖ ≤ K → RatdefsSpec.ratIterate f j (Z n 0) ≠ Z n z) :
    RtShiftSpec.SmallReturnSeparation l f x ℓ h := by
  intro K hK
  filter_upwards [hcenter, hV K hK, hsep (2 * K) (by positivity)]
    with n hn hv hs j hj hjh he
  obtain ⟨p, hp, hpe⟩ := he
  let w := (p - x n) / ℓ n
  have hw : ‖w‖ < K := by
    have hp' : ‖p - x n‖ < K * ‖ℓ n‖ := by
      simpa only [DiskSpec.disk, mem_ball, dist_eq_norm] using hp
    simp only [w, norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hn.2)).mpr hp'
  obtain ⟨hb, hh⟩ := hv w hw
  have hnorm : x n + ℓ n * w = p := by
    simp [w, mul_div_cancel₀ _ hn.2]
  apply hs j (V n w) hj hjh hb
  rw [hn.1, hh, hnorm]
  exact hpe.symm

/-- The small shift after the affine change uses the secant of the
normalized chart. No division by a raw approximation error is involved. -/
private theorem affine_shift_error {d : ℕ} {f : RatdefsSpec.Rat d}
    {Z : ℂ → S} {U V : ℂ → ℂ} {x ℓ a z v : ℂ} {h : ℕ} {η ε : ℝ}
    (hℓ : ℓ ≠ 0) (hη : 0 < η)
    (hU : U (V z) = z)
    (hY : Z (V z) = sphereFinite (x + ℓ * U (V z)))
    (hY' : Z (V z + a) = sphereFinite (x + ℓ * U (V z + a)))
    (hstep : RatdefsSpec.ratIterate f h (Z (V z)) = Z (V z + a))
    (hsec : ‖U (V z + a) - U (V z) - a‖ ≤ η * ε)
    (hv : ‖a / (η : ℂ) - v‖ < ε) :
    z ∈ RtShiftSpec.smallReturnAffineDomain f h x ℓ ∧
    dist ((RtShiftSpec.smallReturnAffineConjugate f h x ℓ z - z) / (η : ℂ)) v < 2 * ε := by
  have he : RatdefsSpec.ratIterate f h (sphereFinite (x + ℓ * z)) =
      sphereFinite (x + ℓ * U (V z + a)) := by
    rwa [hY, hU, hY'] at hstep
  have hf : RtShiftSpec.smallReturnAffineConjugate f h x ℓ z = U (V z + a) := by
    simp only [RtShiftSpec.smallReturnAffineConjugate, RtShiftSpec.smallReturnAffineChart, he]
    change (D12Complex.finiteCoordinate (sphereFinite (x + ℓ * U (V z + a))) - x) / ℓ = _
    rw [D12Complex.finiteCoordinate_sphereFinite, add_sub_cancel_left, mul_div_cancel_left₀ _ hℓ]
  refine ⟨⟨hℓ, ?_⟩, ?_⟩
  · change RatdefsSpec.ratIterate f h (sphereFinite (x + ℓ * z)) ∈ finiteChart.source
    rw [he]
    exact OnePoint.coe_ne_infty _
  · rw [dist_eq_norm, hf]
    have heq : (U (V z + a) - z) / (η : ℂ) - v =
        (U (V z + a) - U (V z) - a) / (η : ℂ) + (a / (η : ℂ) - v) := by
      rw [hU]
      ring
    rw [heq]
    apply (norm_add_le _ _).trans_lt
    have hh : ‖(U (V z + a) - U (V z) - a) / (η : ℂ)‖ ≤ ε := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le]
      exact (div_le_iff₀ hη).mpr (by simpa [mul_comm] using hsec)
    linarith

private theorem reverse_in_return_chart (reverse : TermReverseSpec.termReverse_type)
    {d : ℕ} {f : RatdefsSpec.Rat d} {μ : CoefficientSpec.SphereCoefficient univ}
    {Q : LimitSpec.FreeUltrafilter} {Z : ℕ → ℂ → S} {U V : ℕ → ℂ → ℂ}
    {x ℓ : ℕ → ℂ} {h : ℕ → ℕ} {η : ℕ → ℝ} {v : ℂ}
    (hinput : RtShiftSpec.SmallReturnHypotheses (LimitSpec.freeFilter Q) f μ x ℓ h η v)
    (hsep : RtShiftSpec.SmallReturnSeparation (LimitSpec.freeFilter Q) f x ℓ h)
    (hcharts : ∀ ξ : ℂ, ∀ ε > 0, ∀ᶠ n in LimitSpec.freeFilter Q,
      DiskSpec.HolomorphicOn (ball ξ 20) (U n) ∧
      DiskSpec.HolomorphicOn (ball ξ 30) (V n) ∧
      (∀ z ∈ ball ξ 20, ‖U n z - z‖ < ε ∧ Z n z = sphereFinite (x n + ℓ n * U n z)) ∧
      (∀ z ∈ ball ξ 30, ‖V n z - z‖ < ε ∧ U n (V n z) = z ∧
        Z n (V n z) = sphereFinite (x n + ℓ n * U n (V n z)))) :
    ∃ (ξ : ℂ) (j : ℕ → ℕ) (l' : Filter ℕ),
      l' ≤ LimitSpec.freeFilter Q ∧ l'.NeBot ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in l', 0 < j n ∧
        ∃ F : ℂ → ℂ, DiskSpec.HolomorphicOn (ball ξ 20) F ∧
          ∀ z ∈ ball ξ 20, (f.val^[j n]) (Z n z) = Z n (F z) ∧ ‖F z - z + v‖ < ε := by
  have hv : ‖v‖ = 1 := hinput.2.2.1.2.2.2.2.2.2.1
  obtain ⟨ξ, j, l', hl, hne, hj, hstep⟩ :=
    reverse f μ (some Q) x ℓ h η v 40 hinput hsep (by norm_num)
  refine ⟨ξ, fun n => j n (-1), l', hl, hne, ?_⟩
  intro ε hε
  let ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hneg : |(-1 : ℝ)| < 2 := by norm_num
  filter_upwards [hj, hstep (ε' / 3) (by positivity), (hcharts ξ (ε' / 3) (by positivity)).filter_mono hl]
    with n hj hs hc
  obtain ⟨hU, hV, hU', hV'⟩ := hc
  refine ⟨hj.2 (-1) hneg, ?_⟩
  obtain ⟨F, hF, hFe⟩ := transfer_reverse_step (v := v) f hj.1 (min_le_right ..) hv hU hV
    (fun z hz => (hU' z hz).1) (fun z hz => ⟨(hV' z hz).1, (hV' z hz).2.1⟩)
    (fun z hz => (hU' z hz).2) (fun z hz => (hV' z hz).2.2)
    (fun z hz => by simpa using hs (-1) hneg z hz)
  exact ⟨F, hF, fun z hz => ⟨(hFe z hz).1, (hFe z hz).2.trans_le (min_le_left ..)⟩⟩

private theorem unit_direction_limit (Q : LimitSpec.FreeUltrafilter) {b : ℕ → ℂ}
    (hb : ∀ᶠ n in LimitSpec.freeFilter Q, 0 < ‖b n‖) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ Tendsto (fun n => b n / (‖b n‖ : ℂ)) (LimitSpec.freeFilter Q) (𝓝 v) := by
  let g := fun n => b n / (‖b n‖ : ℂ)
  have hK : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere _ _
  have hg : ↑(Q.val.map g) ≤ 𝓟 (sphere (0 : ℂ) 1) := by
    rw [le_principal_iff]
    change ∀ᶠ n in LimitSpec.freeFilter Q, g n ∈ sphere (0 : ℂ) 1
    filter_upwards [hb] with n hn
    rw [mem_sphere, dist_zero_right]
    simp [g, hn.ne']
  obtain ⟨v, hv, hlim⟩ := hK.ultrafilter_le_nhds (Q.val.map g) hg
  exact ⟨v, by simpa [mem_sphere, dist_zero_right] using hv, hlim⟩

/-- The final obstruction is stable under every nontrivial filter refinement
where a reverse step is available. -/
private theorem no_reverse_step {f : S → S} {l l' : Filter ℕ} [l'.NeBot]
    {R r D δ : ℕ → ℝ} {Y : ℕ → ℂ → S} {z₀ b c : ℕ → ℂ} {h t : ℕ → ℤ}
    {M C κ : ℝ} {ξ v : ℂ} {j : ℕ → ℕ}
    (hl : l' ≤ l) (hκ : 0 < κ) (hR : Tendsto R l atTop) (hr : Tendsto r l atTop)
    (hdata : ∀ᶠ n in l, 0 < δ n ∧ δ n ≤ D n ∧ D n ≤ M ∧ 0 < h n ∧ 0 < t n ∧
      δ n ≤ ‖b n‖ ∧ ‖b n‖ ≤ C * δ n ∧ ‖b n‖ ≤ D n ∧ ‖c n‖ ≤ D n ∧
      κ * δ n * D n ≤ |RtTranslationsSpec.translationDet (b n) (c n)| ∧
      ‖z₀ n‖ ≤ 1 ∧
      InjOn (fun z => Y n (z₀ n + (D n : ℂ) * z)) (ball 0 (r n)))
    (hdec : ∀ K ≥ (0 : ℝ), ∀ᶠ n in l, ∀ (j : ℤ) (w : ℂ),
      RecordedTranslation f (R n) (Y n) j w → ‖w‖ ≤ K →
      ∃ a m : ℤ, w = a • b n + m • c n ∧ j = a * h n + m * t n)
    (hs : ∀ᶠ n in l, ∀ z ∈ ball ξ 22,
      f^[(h n).toNat] (Y n (z₀ n + (D n : ℂ) * z)) =
        Y n (z₀ n + (D n : ℂ) * (z + b n / (D n : ℂ))) ∧
      f^[(t n).toNat] (Y n (z₀ n + (D n : ℂ) * z)) =
        Y n (z₀ n + (D n : ℂ) * (z + c n / (D n : ℂ))))
    (hv : Tendsto (fun n => b n / (‖b n‖ : ℂ)) l (𝓝 v))
    (hrev : ∀ ε > (0 : ℝ), ∀ᶠ n in l', 0 < j n ∧ ∃ F : ℂ → ℂ,
      DiskSpec.HolomorphicOn (ball ξ 20) F ∧ ∀ z ∈ ball ξ 20,
        f^[j n] (Y n (z₀ n + (D n : ℂ) * z)) = Y n (z₀ n + (D n : ℂ) * F z) ∧
          ‖F z - z + v‖ < ε) : False := by
  have hC : 0 < C := by
    obtain ⟨n, hn⟩ := (hdata.filter_mono hl).exists
    by_contra! h
    exact (mul_nonpos_of_nonpos_of_nonneg h hn.1.le).not_gt
      ((hn.1.trans_le hn.2.2.2.2.2.1).trans_le hn.2.2.2.2.2.2.1)
  let ε := min 1 (κ / (C + 1)) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hv' := (Metric.tendsto_nhds.mp (hv.mono_left hl)) ε hε
  have hfalse : ∀ᶠ n in l', False := by
    filter_upwards [(hdata.filter_mono hl),
      ((hR.mono_left hl).eventually_gt_atTop (max (1 + M * (‖ξ‖ + 22)) ((2 * M)^2))),
      ((hr.mono_left hl).eventually_gt_atTop (‖ξ‖ + 30)), hs.filter_mono hl,
      ((hdec (max 0 (2 * M)) (le_max_left ..)).filter_mono hl), hrev ε hε, hv']
      with n hdata hR hr hsteps hd hj hv'
    obtain ⟨hδ, hδD, hDM, hh, ht, hbδ, hbC, hbD, hcD, hdet, hz₀, hY⟩ := hdata
    obtain ⟨hj, F, hF, hFe⟩ := hj
    have hD := hδ.trans_le hδD
    have hM := hD.le.trans hDM
    have hR₁ : ‖z₀ n‖ + D n * (‖ξ‖ + 22) < R n :=
      (add_le_add hz₀ (mul_le_mul_of_nonneg_right hDM (by positivity))).trans_lt
        ((le_max_left _ _).trans_lt hR)
    have hR₂ : 2 * D n ≤ Real.sqrt (R n) := by
      have hh := (le_max_right _ _).trans_lt hR
      exact (mul_le_mul_of_nonneg_left hDM (by norm_num)).trans
        ((Real.le_sqrt (by positivity) ((sq_nonneg _).trans hh.le)).mpr hh.le)
    have hfε (z : ℂ) (hz : z ∈ ball ξ 20) :
        ‖F z - z + b n / (‖b n‖ : ℂ)‖ < min 1 (κ / (C + 1)) := by
      have ha := norm_add_le (F z - z + v) (b n / (‖b n‖ : ℂ) - v)
      rw [show F z - z + v + (b n / (‖b n‖ : ℂ) - v) = F z - z + b n / (‖b n‖ : ℂ) by abel] at ha
      rw [dist_eq_norm] at hv'
      dsimp [ε] at hv'
      have hFe' := (hFe z hz).2
      dsimp [ε] at hFe'
      linarith
    exact reverse_step_obstruction hκ hδ hD (by omega : 0 < (h n).toNat)
      (by exact hj) hbδ hbC hbD hcD hdet hR₁ hR₂ hr hY hF (fun z hz => (hFe z hz).1)
      hfε hsteps (fun w hw hwb => by
        obtain ⟨a, m, ha, hm⟩ := hd (j n : ℤ) w hw
          (hwb.trans ((mul_le_mul_of_nonneg_left hDM (by norm_num)).trans (le_max_right ..)))
        exact ⟨a, m, ha, by simpa [Int.toNat_of_nonneg hh.le, Int.toNat_of_nonneg ht.le] using hm⟩)
  exact ‹l'.NeBot›.ne (eventually_false_iff_eq_bot.mp hfalse)

open MeasureTheory
open CoefficientSpec (SphereCoefficient PlaneCoefficient
  CoefficientTendstoLocallyL1 SphereRegularPatch)


private theorem affine_sphere_univalent {x ℓ : ℂ} (hℓ : ℓ ≠ 0) :
    DiskSpec.PlaneSphereUnivalentOn univ (fun z => sphereFinite (x + ℓ * z)) := by
  have hlin : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ => x + ℓ * w) z :=
    fun _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  refine ⟨⟨isOpen_univ, fun z _ => ?_⟩, fun a _ b _ he => ?_⟩
  · refine ⟨D12Complex.continuous_sphereFinite.continuousAt.comp (hlin z).continuousAt,
      .finite, OnePoint.coe_ne_infty _, ?_⟩
    simpa only [D12Complex.sphereCoordinate, D12Complex.finiteChart, Function.comp_apply,
      PartialEquiv.coe_mk, D12Complex.finiteCoordinate_sphereFinite] using
      (show D12Complex.HolomorphicGermAt (fun w : ℂ => x + ℓ * w) z from
        ⟨univ, mem_univ _, isOpen_univ, fun w _ => (hlin w).differentiableAt⟩)
  · exact mul_left_cancel₀ hℓ (add_left_cancel (D12Complex.sphereFinite_injective he))

private theorem pull_eqOn_of_eqOn {Y P : ℂ → S} {D : Set ℂ} {μ : S → ℂ}
    (hD : IsOpen D) (he : EqOn Y P D) :
    EqOn (CoefficientSpec.planeSphereBeltramiPull Y μ) (CoefficientSpec.planeSphereBeltramiPull P μ) D := by
  classical
  intro z hz
  have ha : (finiteChart ∘ Y) =ᶠ[𝓝 z] (finiteChart ∘ P) :=
    (show ∀ᶠ w in 𝓝 z, w ∈ D from hD.mem_nhds hz).mono fun w hw => congrArg finiteChart (he hw)
  simp only [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor, he hz,
    ha.deriv_eq]

private theorem regular_patch_of_constant_limit {l : Filter ℕ} {P : ℕ → ℂ → S}
    {μ : SphereCoefficient univ}
    (hP : ∀ᶠ n in l, DiskSpec.PlaneSphereUnivalentOn univ (P n))
    (hv : CoefficientTendstoLocallyL1 l (fun _ => univ)
      (fun n => CoefficientSpec.planeSphereBeltramiPull (P n) μ) univ (fun _ => 1)) :
    SphereRegularPatch l (fun _ => univ) P μ (ball 0 1) := by
  let D := ball (0 : ℂ) 1
  let ν : PlaneCoefficient D := AEEqFun.mk (fun _ => 1) aestronglyMeasurable_const
  have hν : (ν : ℂ → ℂ) =ᵐ[DiskSpec.planeArea.restrict D] fun _ => 1 :=
    AEEqFun.coeFn_mk _ _
  refine ⟨⟨0, 1, zero_lt_one, rfl⟩, hP.mono fun _ h => ⟨h, mapsTo_univ _ _⟩,
    ν, ⟨isOpen_ball, ?_⟩, ?_⟩
  · intro p hp
    refine ⟨D, id, ⟨1, by simp⟩, hp, subset_rfl,
      ⟨⟨isOpen_ball, fun _ _ => differentiableAt_id⟩, injective_id.injOn⟩, ?_⟩
    have heq : CoefficientSpec.planeBeltramiPull id (fun _ => (1 : ℂ)) = (fun _ => 1) := by
      funext z
      simp [CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue]
    simpa only [heq] using hν
  · refine ⟨fun K hK hKD => hv.1 K hK (subset_univ _), fun K hK hKD => ?_⟩
    obtain ⟨hνi, hf, ht⟩ := hv.2 K hK (subset_univ _)
    have he := hν.filter_mono (ae_mono (Measure.restrict_mono hKD le_rfl))
    refine ⟨hνi.congr_fun_ae he.symm, hf, ht.congr' ?_⟩
    apply Eventually.of_forall
    intro n
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]

open private transport_reparametrization from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.LatStraighten

private theorem affine_patch_transport {l : Filter ℕ} [l.NeBot]
    {Y : ℕ → ℂ → S} {V : ℕ → ℂ → ℂ} {r s : ℕ → ℝ} {x ℓ : ℕ → ℂ}
    {μ : SphereCoefficient univ} {J : ℝ}
    (hJ : 0 ≤ J) (hμ : ∀ᵐ x ∂DiskSpec.sphericalArea.restrict univ, ‖μ x‖ ≤ J)
    (hY : ∀ᶠ n in l, ℓ n ≠ 0 ∧ DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 (r n)) (Y n) ∧
      DiskSpec.UnivalentOn (DiskSpec.disk 0 (s n)) (V n) ∧
      MapsTo (V n) (DiskSpec.disk 0 (s n)) (DiskSpec.disk 0 (r n)) ∧
      EqOn (Y n ∘ V n) (fun z => sphereFinite (x n + ℓ n * z)) (DiskSpec.disk 0 (s n)))
    (hV : LimitSpec.TendstoLocallyUniformlyOn l dist (fun n => DiskSpec.disk 0 (s n)) V univ id)
    (hv : CoefficientTendstoLocallyL1 l (fun n => DiskSpec.disk 0 (r n))
      (fun n => CoefficientSpec.planeSphereBeltramiPull (Y n) μ) univ (fun _ => 1)) :
    SphereRegularPatch l (fun _ => univ) (fun n z => sphereFinite (x n + ℓ n * z)) μ (ball 0 1) := by
  classical
  let good (n : ℕ) := ℓ n ≠ 0 ∧ DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 (r n)) (Y n) ∧
    DiskSpec.UnivalentOn (DiskSpec.disk 0 (s n)) (V n) ∧
    MapsTo (V n) (DiskSpec.disk 0 (s n)) (DiskSpec.disk 0 (r n)) ∧
    EqOn (Y n ∘ V n) (fun z => sphereFinite (x n + ℓ n * z)) (DiskSpec.disk 0 (s n))
  let Y' (n : ℕ) := if good n then Y n else sphereFinite
  let V' (n : ℕ) := if good n then V n else id
  let r' (n : ℕ) := if good n then r n else 1
  let s' (n : ℕ) := if good n then s n else 1
  have hgood : ∀ᶠ n in l, good n := hY
  have hY' (n : ℕ) : DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 (r' n)) (Y' n) := by
    by_cases hn : good n
    · simpa [Y', r', hn] using hn.2.1
    · have ha := affine_sphere_univalent (x := 0) (ℓ := 1) one_ne_zero
      have hh : DiskSpec.PlaneSphereUnivalentOn univ sphereFinite := by simpa using ha
      simpa [Y', hn] using
        (show DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 (r' n)) sphereFinite from
          ⟨⟨isOpen_ball, fun _ _ => hh.1.2 _ (mem_univ _)⟩, hh.2.mono (subset_univ _)⟩)
  have hVU (n : ℕ) : DiskSpec.UnivalentOn (DiskSpec.disk 0 (s' n)) (V' n) := by
    by_cases hn : good n
    · simpa [V', s', hn, DiskSpec.disk] using hn.2.2.1
    · simpa [V', s', hn, DiskSpec.disk] using
        (show DiskSpec.UnivalentOn (ball 0 1) (id : ℂ → ℂ) from
          ⟨⟨isOpen_ball, fun _ _ => differentiableAt_id⟩, injective_id.injOn⟩)
  have hmap (n : ℕ) : MapsTo (V' n) (DiskSpec.disk 0 (s' n)) (DiskSpec.disk 0 (r' n)) := by
    by_cases hn : good n
    · simpa [V', s', r', hn] using hn.2.2.2.1
    · simp [V', s', r', hn, mapsTo_id]
  have hlimV : LimitSpec.TendstoLocallyUniformlyOn l dist (fun n => DiskSpec.disk 0 (s' n)) V' univ id := by
    refine ⟨fun K hK hk => ?_, fun K hK hk e he => ?_⟩
    · filter_upwards [hgood, hV.1 K hK hk] with n hn hkn
      simpa [s', hn] using hkn
    · filter_upwards [hgood, hV.2 K hK hk e he] with n hn hkn
      simpa [V', hn] using hkn
  have hlimY : CoefficientTendstoLocallyL1 l (fun n => DiskSpec.disk 0 (r' n))
      (fun n => CoefficientSpec.planeSphereBeltramiPull (Y' n) μ) univ (fun _ => 1) := by
    refine ⟨fun K hK hk => ?_, fun K hK hk => ?_⟩
    · filter_upwards [hgood, hv.1 K hK hk] with n hn hk
      simpa [r', hn] using hk
    · obtain ⟨h₁, h₂, h₃⟩ := hv.2 K hK hk
      refine ⟨h₁, ?_, h₃.congr' ?_⟩
      · filter_upwards [hgood, h₂] with n hn hk
        simpa [Y', hn] using hk
      · filter_upwards [hgood] with n hn
        simp [Y', hn]
  have htrans := transport_reparametrization hJ hμ hY' hVU hmap hlimV hlimY
  apply regular_patch_of_constant_limit (hgood.mono fun _ hn => affine_sphere_univalent hn.1)
  refine ⟨fun _ _ hk => Eventually.of_forall (fun _ => hk), fun K hK hk => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := htrans.2 K hK hk
  have he : ∀ᶠ n in l, CoefficientSpec.planeSphereBeltramiPull (Y' n ∘ V' n) μ =ᵐ[DiskSpec.planeArea.restrict K]
      CoefficientSpec.planeSphereBeltramiPull (fun z => sphereFinite (x n + ℓ n * z)) μ := by
    filter_upwards [hgood, hV.1 K hK hk] with n hn hkn
    have hEq : EqOn (Y' n ∘ V' n) (fun z => sphereFinite (x n + ℓ n * z)) (DiskSpec.disk 0 (s n)) := by
      simpa [Y', V', hn] using hn.2.2.2.2
    exact ((pull_eqOn_of_eqOn isOpen_ball hEq).mono hkn).eventuallyEq_of_mem
      (ae_restrict_mem hK.isClosed.measurableSet)
  refine ⟨h₁, ?_, h₃.congr' ?_⟩
  · filter_upwards [h₂, he] with n hn he
    exact hn.congr_fun_ae he
  · filter_upwards [he] with n hn
    apply integral_congr_ae
    filter_upwards [hn] with z hz
    rw [hz]

private theorem finite_chart_univalent {Z : ℂ → S} {D : Set ℂ}
    (hZ : DiskSpec.PlaneSphereUnivalentOn D Z)
    (hf : MapsTo Z D finiteChart.source) :
    DiskSpec.UnivalentOn D (finiteChart ∘ Z) := by
  have hh := (Germs.holomorphic_iff (M := .plane) (N := .sphere) _ _).mp hZ.1
  refine ⟨⟨hh.1, fun z hz => ((hh.2 z hz).2 () .finite trivial (hf hz)).differentiableAt⟩,
    fun z hz w hw he => hZ.2 hz hw (finiteChart.injOn (hf hz) (hf hw) he)⟩

private theorem eventual_affine_shift {d : ℕ} {l : Filter ℕ} {f : RatdefsSpec.Rat d}
    {Z : ℕ → ℂ → S} {F V : ℕ → ℂ → ℂ} {r : ℕ → ℝ}
    {x ℓ a : ℕ → ℂ} {h : ℕ → ℕ} {η : ℕ → ℝ} {v : ℂ}
    (hr : Tendsto r l atTop)
    (hF : ∀ᶠ n in l, 0 < r n ∧ DiskSpec.UnivalentOn (ball 0 (r n)) (F n) ∧
      x n = F n 0 ∧ ℓ n = deriv (F n) 0 ∧ ℓ n ≠ 0 ∧
      EqOn (Z n) (fun z => sphereFinite (F n z)) (ball 0 (r n)) ∧
      (∀ z, ‖z‖ ≤ r n / 64 →
        ‖V n z‖ ≤ 2 * ‖z‖ ∧ (F n (V n z) - x n) / ℓ n = z))
    (hη : ∀ᶠ n in l, 0 < η n ∧ ‖a n‖ = η n ∧ ‖a n‖ ≤ 1)
    (hv : Tendsto (fun n => a n / (η n : ℂ)) l (𝓝 v))
    (hstep : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K,
      RatdefsSpec.ratIterate f (h n) (Z n z) = Z n (z + a n)) :
    LimitSpec.TendstoLocallyUniformlyOn l dist
      (fun n => RtShiftSpec.smallReturnAffineDomain f (h n) (x n) (ℓ n))
      (fun n z => (RtShiftSpec.smallReturnAffineConjugate f (h n) (x n) (ℓ n) z - z) /
        (η n : ℂ)) univ (fun _ => v) := by
  have hmain (K : Set ℂ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in l, ∀ z ∈ K,
        z ∈ RtShiftSpec.smallReturnAffineDomain f (h n) (x n) (ℓ n) ∧
        dist ((RtShiftSpec.smallReturnAffineConjugate f (h n) (x n) (ℓ n) z - z) /
          (η n : ℂ)) v < ε := by
    obtain ⟨B, hB⟩ := hK.isBounded.subset_ball (0 : ℂ)
    let L := max B 1
    have hL : 1 ≤ L := le_max_right ..
    obtain ⟨C, hC, hCest⟩ := koebeHalfDiskQuotients
    have hcε : 0 < min 1 (ε / 2) := lt_min zero_lt_one (by positivity)
    filter_upwards [hF, hη, Metric.tendsto_nhds.mp hv (ε / 2) (by positivity),
      hr.eventually_gt_atTop (max (64 * (L + 1)) (C * (2 * L + 2) * 3 / min 1 (ε / 2))),
      hstep (closedBall 0 (2 * L)) (isCompact_closedBall ..)] with n hn hη hv hr hs z hz
    obtain ⟨hr₀, hFu, hx, hℓ, hℓne, hZ, hV⟩ := hn
    obtain ⟨hη₀, hηa, ha⟩ := hη
    have hzL : ‖z‖ ≤ L := (mem_ball_zero_iff.mp (hB hz)).le.trans (le_max_left ..)
    have hz₀ : ‖z‖ ≤ r n / 64 := by linarith [(le_max_left _ _).trans_lt hr]
    obtain ⟨hVb, hVU⟩ := hV z hz₀
    have hV₂ : ‖V n z‖ ≤ 2 * L := by linarith
    have hVa : ‖V n z + a n‖ ≤ 2 * L + 1 :=
      (norm_add_le _ _).trans (add_le_add hV₂ ha)
    have hrL : 2 * L + 1 < r n / 2 := by linarith [(le_max_left _ _).trans_lt hr]
    let U := fun w => (F n w - x n) / ℓ n
    have hZY (w : ℂ) (hw : ‖w‖ ≤ 2 * L + 1) :
        Z n w = sphereFinite (x n + ℓ n * U w) := by
      rw [hZ (mem_ball_zero_iff.mpr (by linarith))]
      simp [U, mul_div_cancel₀ _ hℓne]
    have hdw : C * (‖V n z‖ / r n) + (1 + C * (‖V n z‖ / r n)) *
        (C * (‖V n z + a n - V n z‖ / r n)) ≤ ε / 2 := by
      have he : C * (2 * L + 2) / r n < min 1 (ε / 2) / 3 := by
        apply (div_lt_div_iff₀ hr₀ (by norm_num : (0 : ℝ) < 3)).mpr
        have ht : C * (2 * L + 2) * 3 / min 1 (ε / 2) < r n :=
          (le_max_right _ _).trans_lt hr
        linarith [(div_lt_iff₀ hcε).mp ht]
      let A := C * (‖V n z‖ / r n)
      let B := C * (‖V n z + a n - V n z‖ / r n)
      have hA : A ≤ C * (2 * L + 2) / r n := by
        dsimp [A]
        rw [← mul_div_assoc]
        gcongr
        linarith
      have hB : B ≤ C * (2 * L + 2) / r n := by
        dsimp [B]
        rw [add_sub_cancel_left, ← mul_div_assoc]
        gcongr
        linarith
      have hq : A ≤ 1 := by linarith [he, min_le_left (1 : ℝ) (ε / 2)]
      have hB₀ : 0 ≤ B := by dsimp [B]; positivity
      have hprod := mul_le_mul_of_nonneg_right (show 1 + A ≤ 2 by linarith) hB₀
      change A + (1 + A) * B ≤ ε / 2
      linarith [he, min_le_right (1 : ℝ) (ε / 2)]
    have hsec := (affine_normalized_estimates hCest hr₀ hFu
      (mem_closedBall_zero_iff.mpr (hVa.trans hrL.le))
      (mem_closedBall_zero_iff.mpr (by linarith : ‖V n z‖ ≤ r n / 2))).2
    have hsec' : ‖U (V n z + a n) - U (V n z) - a n‖ ≤ η n * (ε / 2) := by
      rw [add_sub_cancel_left] at hsec hdw
      have heq : (fun w => (F n w - F n 0) / deriv (F n) 0) = U := by simp [U, hx, hℓ]
      rw [heq] at hsec
      have hE := hsec.trans (mul_le_mul_of_nonneg_left hdw (norm_nonneg (a n)))
      rwa [hηa] at hE
    have he := affine_shift_error hℓne hη₀ (show U (V n z) = z from hVU)
      (hZY _ (by linarith)) (hZY _ hVa) (hs _ (mem_closedBall_zero_iff.mpr hV₂)) hsec'
      (by simpa only [dist_eq_norm] using hv)
    exact ⟨he.1, by linarith [he.2]⟩
  refine ⟨fun K hK _ => (hmain K hK 1 zero_lt_one).mono (fun _ hn _ hz => (hn _ hz).1),
    fun K hK _ ε hε => (hmain K hK ε hε).mono (fun _ hn z hz => (hn z hz).2)⟩

private theorem reverse_in_critical_infinity_coordinate (reverse : TermReverseSpec.termReverse_type)
    {d : ℕ} {f : RatdefsSpec.Rat d} {hd : 2 ≤ d} {μ : SphereCoefficient univ}
    {Q : LimitSpec.FreeUltrafilter} {Z : ℕ → ℂ → S} {r : ℕ → ℝ}
    {a : ℕ → ℂ} {h : ℕ → ℕ} {v : ℂ} {M : ℝ} {q : ℂ}
    (hf : FieldsSpec.NormalizedJuliaField hd f μ)
    (hi : sphereInfty ∈ DegreeDefsSpec.criticalSet univ f.val)
    (hq : sphereFinite q ∈ DegreeDefsSpec.criticalSet univ f.val)
    (hr : Tendsto r (LimitSpec.freeFilter Q) atTop)
    (hZ : ∀ᶠ n in LimitSpec.freeFilter Q, 0 < r n ∧
      DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 (r n)) (Z n) ∧
      MapsTo (Z n) (DiskSpec.disk 0 (r n)) (DegreeDefsSpec.criticalSet univ f.val)ᶜ ∧
      ‖finiteChart (Z n 0)‖ ≤ M)
    (hvZ : CoefficientTendstoLocallyL1 (LimitSpec.freeFilter Q) (fun n => DiskSpec.disk 0 (r n))
      (fun n => CoefficientSpec.planeSphereBeltramiPull (Z n) μ) univ (fun _ => 1))
    (hpos : ∀ᶠ n in LimitSpec.freeFilter Q, 0 < h n ∧ 0 < ‖a n‖ ∧ ‖a n‖ ≤ 1)
    (ha : Tendsto (fun n => ‖a n‖) (LimitSpec.freeFilter Q) (𝓝 0))
    (hv : ‖v‖ = 1)
    (hav : Tendsto (fun n => a n / (‖a n‖ : ℂ)) (LimitSpec.freeFilter Q) (𝓝 v))
    (hstep : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in LimitSpec.freeFilter Q, ∀ z ∈ K,
      RatdefsSpec.ratIterate f (h n) (Z n z) = Z n (z + a n))
    (hsep : ∀ K ≥ (0 : ℝ), ∀ᶠ n in LimitSpec.freeFilter Q, ∀ (j : ℕ) (z : ℂ),
      0 < j → j < h n → ‖z‖ ≤ K → RatdefsSpec.ratIterate f j (Z n 0) ≠ Z n z) :
    ∃ (ξ : ℂ) (j : ℕ → ℕ) (l' : Filter ℕ),
      l' ≤ LimitSpec.freeFilter Q ∧ l'.NeBot ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in l', 0 < j n ∧
        ∃ F : ℂ → ℂ, DiskSpec.HolomorphicOn (ball ξ 20) F ∧
          ∀ z ∈ ball ξ 20, (f.val^[j n]) (Z n z) = Z n (F z) ∧ ‖F z - z + v‖ < ε := by
  let l := LimitSpec.freeFilter Q
  let inst : l.NeBot := Q.val.neBot
  let F (n : ℕ) := finiteChart ∘ Z n
  let x (n : ℕ) := F n 0
  let ℓ (n : ℕ) := if deriv (F n) 0 = 0 then 1 else deriv (F n) 0
  let h' (n : ℕ) := max 1 (h n)
  let η (n : ℕ) := if ‖a n‖ = 0 then 1 else ‖a n‖
  have hℓ (n : ℕ) : ℓ n ≠ 0 := by
    by_cases hh : deriv (F n) 0 = 0 <;> simp [ℓ, hh]
  have hη (n : ℕ) : 0 < η n := by
    by_cases hh : ‖a n‖ = 0
    · rw [show η n = 1 from ite_eq_left hh]
      exact zero_lt_one
    · rw [show η n = ‖a n‖ from ite_eq_right hh]
      exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh)
  have hηeq : η =ᶠ[l] (fun n => ‖a n‖) :=
    hpos.mono fun n hn => ite_eq_right hn.2.1.ne'
  have hh : h' =ᶠ[l] h := hpos.mono fun n hn => max_eq_right hn.1
  have hp : ∀ᶠ n in l, 0 < r n ∧ DiskSpec.UnivalentOn (ball 0 (r n)) (F n) ∧
      q ∉ F n '' ball 0 (r n) ∧ ‖F n 0‖ ≤ M ∧
      EqOn (Z n) (fun z => sphereFinite (F n z)) (ball 0 (r n)) := by
    filter_upwards [hZ] with n ⟨hr₀, hun, homit, hcen⟩
    have hfin : MapsTo (Z n) (ball 0 (r n)) finiteChart.source :=
      fun z hz he => homit hz (he.symm ▸ hi)
    have he : EqOn (Z n) (fun z => sphereFinite (F n z)) (ball 0 (r n)) :=
      fun z hz => (finiteChart.left_inv (hfin hz)).symm
    exact ⟨hr₀, finite_chart_univalent hun hfin, by
      rintro ⟨z, hz, he'⟩
      apply homit hz
      simpa only [he hz, he'] using hq, hcen, he⟩
  obtain ⟨hshrink, V, hV, hlim⟩ := affine_normalization_limits hr
    (hp.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩)
  let U (n : ℕ) (z : ℂ) := (F n z - x n) / ℓ n
  have hℓeq : ℓ =ᶠ[l] (fun n => deriv (F n) 0) := hV.mono fun _ hn => ite_eq_right hn.1
  have hlimU : ∀ K ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ z, ‖z‖ ≤ K →
      ‖U n z - z‖ < ε ∧ ‖V n z - z‖ < ε := by
    intro K hK ε hε
    filter_upwards [hℓeq, hlim K hK ε hε] with n hn hlim z hz
    exact ⟨by simpa only [U, x, hn] using (hlim z hz).1, (hlim z hz).2.1⟩
  have hVE : ∀ᶠ n in l, ∀ z ∈ ball 0 (r n / 16), U n (V n z) = z :=
    (hV.and hℓeq).mono fun n hn z hz => by simpa only [U, hn.2] using hn.1.2.2.2.2.1 z hz
  have hZY : ∀ᶠ n in l, EqOn (Z n) (fun z => sphereFinite (x n + ℓ n * U n z)) (ball 0 (r n)) := by
    filter_upwards [hp] with n hn z hz
    rw [hn.2.2.2.2 hz]
    simp [U, mul_div_cancel₀ _ (hℓ n)]
  have hlimV : LimitSpec.TendstoLocallyUniformlyOn l dist (fun n => DiskSpec.disk 0 (r n / 16)) V univ id := by
    refine ⟨fun K hK _ => ?_, fun K hK _ ε hε => ?_⟩
    · obtain ⟨B, hB⟩ := hK.isBounded.subset_ball (0 : ℂ)
      filter_upwards [hr.eventually_gt_atTop (16 * B)] with n hn z hz
      exact mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hB hz)])
    · obtain ⟨B, hB⟩ := hK.isBounded.subset_ball (0 : ℂ)
      filter_upwards [hlimU (max 0 B) (le_max_left ..) ε hε] with n hn z hz
      simpa only [dist_eq_norm, id_eq] using
        (hn z ((mem_ball_zero_iff.mp (hB hz)).le.trans (le_max_right ..))).2
  obtain ⟨J, hJ⟩ := hf.1.1
  have hμ : ∀ᵐ z ∂DiskSpec.sphericalArea.restrict univ, ‖μ z‖ ≤ max 0 J := by
    exact (hJ.mono fun _ hn => hn.trans (le_max_right ..)).filter_mono ae_restrict_le
  have hpatch := affine_patch_transport (le_max_left ..) hμ
    (show ∀ᶠ n in l, ℓ n ≠ 0 ∧ DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 (r n)) (Z n) ∧
      DiskSpec.UnivalentOn (DiskSpec.disk 0 (r n / 16)) (V n) ∧
      MapsTo (V n) (DiskSpec.disk 0 (r n / 16)) (DiskSpec.disk 0 (r n)) ∧
      EqOn (Z n ∘ V n) (fun z => sphereFinite (x n + ℓ n * z)) (DiskSpec.disk 0 (r n / 16)) from by
        filter_upwards [hZ, hV, hVE, hZY] with n hz hv he hz'
        refine ⟨hℓ n, hz.2.1, hv.2.2.1, hv.2.2.2.1, fun z hz => ?_⟩
        simpa only [comp_apply, he z hz] using hz' (hv.2.2.2.1 hz))
    hlimV hvZ
  have hshift := eventual_affine_shift (h := h') hr
    (show ∀ᶠ n in l, 0 < r n ∧ DiskSpec.UnivalentOn (ball 0 (r n)) (F n) ∧ x n = F n 0 ∧
      ℓ n = deriv (F n) 0 ∧ ℓ n ≠ 0 ∧
      EqOn (Z n) (fun z => sphereFinite (F n z)) (ball 0 (r n)) ∧
      (∀ z, ‖z‖ ≤ r n / 64 → ‖V n z‖ ≤ 2 * ‖z‖ ∧ (F n (V n z) - x n) / ℓ n = z) from by
      filter_upwards [hp, hV, hVE, hℓeq] with n hp hv he hℓe
      exact ⟨hp.1, hp.2.1, rfl, hℓe, hℓ n, hp.2.2.2.2, fun z hz =>
        ⟨hv.2.2.2.2.2 z hz, he z (mem_ball_zero_iff.mpr (by linarith [hp.1]))⟩⟩)
    (show ∀ᶠ n in l, 0 < η n ∧ ‖a n‖ = η n ∧ ‖a n‖ ≤ 1 from
      (hpos.and hηeq).mono (fun _ hp => ⟨hη _, hp.2.symm, hp.1.2.2⟩))
    (hav.congr' (hηeq.mono (fun n he => congrArg (fun t : ℝ => a n / (t : ℂ)) he.symm)))
    (fun K hK => ((hstep K hK).and hh).mono (fun _ hn => by simpa [hn.2] using hn.1))
  have hin : RtShiftSpec.SmallReturnHypotheses l f μ x ℓ h' η v := by
    refine ⟨⟨hd, hf⟩, hi, ⟨⟨by simp, Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩⟩,
      fun n => norm_pos_iff.mpr (hℓ n), hshrink.congr' (hℓeq.mono (fun _ he => congrArg norm he.symm)),
      fun n => zero_lt_one.trans_le (le_max_left ..), hη, ha.congr' hηeq.symm, hv, hshift⟩,
      ball 0 1, mem_ball_self zero_lt_one, hpatch⟩
    exact (hp.mono (fun _ hn => by simpa [x] using hn.2.2.2.1))
  have hsep' := affine_separation (h := h')
    (show ∀ᶠ n in l, Z n 0 = sphereFinite (x n) ∧ ℓ n ≠ 0 from
      hp.mono (fun _ hn => ⟨hn.2.2.2.2 (mem_ball_self hn.1), hℓ _⟩))
    (fun K hK => by
      filter_upwards [hV, hVE, hZY, hr.eventually_gt_atTop (64 * K)] with n hv he hz hr w hw
      have hw₀ : ‖w‖ ≤ r n / 64 := by linarith
      have hVw := hv.2.2.2.2.2 w hw₀
      have hw₁ : w ∈ ball 0 (r n / 16) := mem_ball_zero_iff.mpr (by linarith)
      exact ⟨hVw.trans (by linarith), by
        rw [hz (mem_ball_zero_iff.mpr (by linarith))]
        simp only [he w hw₁]⟩)
    (fun K hK => ((hsep K hK).and hh).mono (fun _ hn => by simpa [hn.2] using hn.1))
  apply reverse_in_return_chart reverse hin hsep'
  intro ξ ε hε
  let K := ‖ξ‖ + 31
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb (s : ℝ) (hs : s ≤ 30) : ball ξ s ⊆ closedBall 0 K := by
    intro z hz
    apply mem_closedBall_zero_iff.mpr
    have hz₀ := mem_ball.mp hz
    rw [dist_eq_norm] at hz₀
    have he := norm_add_le (z - ξ) ξ
    rw [sub_add_cancel] at he
    dsimp [K]
    linarith
  filter_upwards [hV, hVE, hZY, hℓeq, hp, hlimU K hK ε hε, hr.eventually_gt_atTop (64 * K)]
    with n hv he hz hℓe hp hcl hr
  have hbig : closedBall (0 : ℂ) K ⊆ ball 0 (r n / 16) :=
    closedBall_subset_ball (by linarith)
  have hbig' : ball (0 : ℂ) (r n / 16) ⊆ ball 0 (r n) :=
    ball_subset_ball (by linarith [hp.1])
  have hu : DiskSpec.HolomorphicOn (DiskSpec.disk 0 (r n)) (U n) := by
    simpa only [DiskSpec.disk, U, x, hℓe] using hv.2.1.1
  have left (z : ℂ) (hz : z ∈ ball ξ 20) := mem_closedBall_zero_iff.mp (hb 20 (by norm_num) hz)
  have right (z : ℂ) (hz : z ∈ ball ξ 30) := mem_closedBall_zero_iff.mp (hb 30 (by norm_num) hz)
  exact ⟨⟨isOpen_ball, fun z hz => hu.2 z (hbig' (hbig (hb 20 (by norm_num) hz)))⟩,
    ⟨isOpen_ball, fun z hz => hv.2.2.1.1.2 z (hbig (hb 30 (by norm_num) hz))⟩,
    fun z hz' => ⟨(hcl z (left z hz')).1, hz (hbig' (hbig (hb 20 (by norm_num) hz')))⟩,
    fun z hz' => ⟨(hcl z (right z hz')).2, he z (hbig (hb 30 (by norm_num) hz')),
      hz (hv.2.2.2.1 (hbig (hb 30 (by norm_num) hz')))⟩⟩

open D12Complex.Mobius (Coefficients Regular mobiusMap inverseCoefficients)
open D12Complex.Chordal (chordal chartRotation reciprocal chartRotation_chordal reciprocal_chordal)

private theorem mobius_at_critical (p : S) :
    ∃ M : Coefficients, Regular M ∧ mobiusMap M p = sphereInfty ∧
      ∀ x y, DiskSpec.sphericalDist (mobiusMap M x) (mobiusMap M y) =
        DiskSpec.sphericalDist x y := by
  rcases D12Complex.sphere_eq_infty_or_finite p with rfl | ⟨b, rfl⟩
  · refine ⟨1, by simp [Regular], ?_, ?_⟩ <;> simp [D12Complex.Mobius.mobiusMap_one]
  · let A : Coefficients := !![1, -b; star b, 1]
    let B : Coefficients := !![0, 1; 1, 0]
    have ha : Regular A := by
      intro h
      have he := congrArg Complex.re h
      simp [A, Matrix.det_fin_two, Complex.mul_re] at he
      nlinarith [sq_nonneg b.re, sq_nonneg b.im]
    have hb : Regular B := by simp [B, Regular, Matrix.det_fin_two]
    have hm := D12Complex.Mobius.regular_mul B A hb ha
    have he : mobiusMap (B * A) = reciprocal ∘ chartRotation b :=
      D12Complex.Mobius.mobiusMap_mul B A hb ha
    refine ⟨B * A, hm, ?_, ?_⟩
    · rw [he]
      change reciprocal (chartRotation b (D12Complex.sphereFinite b)) = _
      rw [← D12Complex.Mobius.spherePair_self b,
        D12Complex.Chordal.chartRotation_pair _ _ _ (Or.inr one_ne_zero)]
      rw [reciprocal, D12Complex.Mobius.mobiusMap_pair _ _ _
        (D12Complex.Chordal.rotation_pair_nonzero b b 1 (Or.inr one_ne_zero))]
      simp [D12Complex.Mobius.spherePair]
    · intro x y
      rw [he]
      change Real.arcsin (chordal (reciprocal (chartRotation b x))
        (reciprocal (chartRotation b y))) = Real.arcsin (chordal x y)
      rw [reciprocal_chordal, chartRotation_chordal]

private theorem fatou_preimage_of_conjugation {d : ℕ} {f g : RatdefsSpec.Rat d}
    {T V : S → S} (hT : Continuous T) (hV : Continuous V)
    (hTV : LeftInverse V T) (hVT : RightInverse V T)
    (hiso : ∀ x y, DiskSpec.sphericalDist (V x) (V y) = DiskSpec.sphericalDist x y)
    (hsemi : Semiconj T f.val g.val) :
    MapsTo V (DynSpec.fatouSet g) (DynSpec.fatouSet f) := by
  intro x hx
  obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp hx
  let U := T ⁻¹' W
  have hw : NormalSpec.NormalOn W (DynSpec.iterateFamily g) := hW
  have hU : IsOpen U := hw.1.preimage hT
  have hxU : V x ∈ U := by
    change T (V x) ∈ W
    rwa [hVT x]
  have hn : NormalSpec.NormalOn U (DynSpec.iterateFamily f) := by
    refine ⟨hU, fun F hF => ?_⟩
    choose m hm using hF
    let G (n : ℕ) := RatdefsSpec.ratIterate g (m n)
    obtain ⟨s, H, hs, hH, hlim⟩ := hw.2 G (fun n => ⟨m n, rfl⟩)
    refine ⟨s, V ∘ H ∘ T, hs, hV.continuousOn.comp (hH.comp hT.continuousOn
      (fun _ hx => hx)) (mapsTo_univ _ _), ⟨fun _ _ h => Eventually.of_forall (fun _ => h), ?_⟩⟩
    intro K hK hKU ε hε
    have hTK : T '' K ⊆ W := by
      rintro _ ⟨z, hz, rfl⟩
      exact hKU hz
    filter_upwards [hlim.2 _ (hK.image hT) hTK ε hε] with n hn z hz
    have hs' := hsemi.iterate_right (m (s n)) z
    have heq : (F ∘ s) n z = V (G (s n) (T z)) := by
      change F (s n) z = V (RatdefsSpec.ratIterate g (m (s n)) (T z))
      rw [← hm (s n)]
      change f.val^[m (s n)] z = V (g.val^[m (s n)] (T z))
      rw [← hs', hTV]
    rw [heq]
    exact (hiso ..).symm ▸ hn _ (mem_image_of_mem _ hz)
  exact mem_sUnion.mpr ⟨U, hn, hxU⟩

open GermSpec (Model Holomorphic ComponentwiseNonconstant)
open RatdefsSpec (Rat)
open FieldsSpec (NormalizedJuliaField)

open private chart_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private rat_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
open private componentwiseNonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCoincidence

private theorem mobius_conjugate_rat {d : ℕ} (f : Rat d) {M : Coefficients} (hM : Regular M) :
    ∃ g : Rat d, g.val = mobiusMap M ∘ f.val ∘ mobiusMap (inverseCoefficients M) := by
  obtain ⟨T, hT⟩ := (degree_one_iff_mobius _).mpr ⟨M, hM, rfl⟩
  have hI := D12Complex.Mobius.regular_inverseCoefficients M hM
  obtain ⟨V, hV⟩ := (degree_one_iff_mobius _).mpr ⟨inverseCoefficients M, hI, rfl⟩
  obtain ⟨F, hF⟩ := rat_comp f V
  obtain ⟨g, hg⟩ := rat_comp T F
  have hcast {k m : ℕ} (e : k = m) (r : Rat k) :
      (cast (congrArg Rat e) r : Rat m).val = r.val := by subst m; rfl
  let e : 1 * (d * 1) = d := by omega
  refine ⟨cast (congrArg Rat e) g, ?_⟩
  rw [hcast e g, hg, hF, hT, hV]

private theorem degree_one_of_mobius {M : Coefficients} (hM : Regular M) (p : S) :
    GermSpec.degree (M := .sphere) (N := .sphere) (mobiusMap M) p = 1 := by
  obtain ⟨T, hT⟩ := (degree_one_iff_mobius _).mpr ⟨M, hM, rfl⟩
  obtain ⟨A, hA, hs⟩ := rat_fiber_total T (T.val p)
  have he : A = {p} := by
    ext z
    rw [hA, Finset.mem_singleton, hT]
    exact (D12Complex.Mobius.mobiusMap_bijective M hM).1.eq_iff
  rw [he, Finset.sum_singleton, hT] at hs
  exact hs

private theorem mobius_comp_base {M : Coefficients} (hM : Regular M) :
    GermSpec.ComponentwiseNonconstant (univ : Set S) (mobiusMap M) := by
  obtain ⟨T, hT⟩ := (degree_one_iff_mobius _).mpr ⟨M, hM, rfl⟩
  rw [← hT]
  exact rat_componentwiseNonconstant T

private theorem criticalUnderConjugacy {d : ℕ} {f g : Rat d}
    {M : Coefficients} (hM : Regular M)
    (hg : g.val = mobiusMap M ∘ f.val ∘ mobiusMap (inverseCoefficients M))
    (z : S) : mobiusMap M z ∈ DegreeDefsSpec.criticalSet univ g.val ↔ z ∈ DegreeDefsSpec.criticalSet univ f.val := by
  let T := mobiusMap M
  have hsem : Semiconj T f.val g.val := by
    intro x
    rw [hg, comp_apply, comp_apply, (D12Complex.Mobius.mobiusMap_inverse M hM).1 x]
  have heq : T ∘ f.val = g.val ∘ T := funext hsem
  have holT := D12Complex.Mobius.mobiusMap_holomorphic M hM
  have hc := mobius_comp_base hM
  have hdeg₁ := Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere)
    (rat_holomorphic f) holT (mapsTo_univ _ _)
    (rat_componentwiseNonconstant f) hc (mem_univ z)
  have hdeg₂ := Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere)
    holT (rat_holomorphic g) (mapsTo_univ _ _) hc
    (rat_componentwiseNonconstant g) (mem_univ z)
  change GermSpec.degree (M := .sphere) (N := .sphere) (T ∘ f.val) z = _ at hdeg₁
  rw [heq, hdeg₂, degree_one_of_mobius hM, degree_one_of_mobius hM, one_mul, mul_one] at hdeg₁
  change (True ∧ 1 < GermSpec.degree (M := .sphere) (N := .sphere) g.val (T z)) ↔
    (True ∧ 1 < GermSpec.degree (M := .sphere) (N := .sphere) f.val z)
  rw [hdeg₁]

private theorem conjugateJuliaField {d : ℕ} {f g : Rat d} {hd : 2 ≤ d}
    {M : Coefficients} (hM : Regular M) {μ : SphereCoefficient univ}
    (hf : NormalizedJuliaField hd f μ)
    (hg : g.val = mobiusMap M ∘ f.val ∘ mobiusMap (inverseCoefficients M))
    (hiso : ∀ z w, DiskSpec.sphericalDist (mobiusMap M z) (mobiusMap M w) =
      DiskSpec.sphericalDist z w) :
    ∃ ν : SphereCoefficient univ, NormalizedJuliaField hd g ν ∧
      (ν : S → ℂ) =ᵐ[DiskSpec.sphericalArea.restrict univ]
        CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere) (mobiusMap (inverseCoefficients M)) μ := by
  let T := mobiusMap M
  let V := mobiusMap (inverseCoefficients M)
  have hI := D12Complex.Mobius.regular_inverseCoefficients M hM
  obtain ⟨hTV, hVT⟩ := D12Complex.Mobius.mobiusMap_inverse M hM
  have ht := D12Complex.Mobius.mobiusMap_holomorphic M hM
  have hv := D12Complex.Mobius.mobiusMap_holomorphic _ hI
  have hc := mobius_comp_base hI
  have hTc : Continuous T := continuous_iff_continuousAt.mpr fun x => (ht.2 x trivial).1
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun x => (hv.2 x trivial).1
  have hiV (z w : S) : DiskSpec.sphericalDist (V z) (V w) = DiskSpec.sphericalDist z w := by
    have he := (hiso (V z) (V w)).symm
    simpa [V, hVT z, hVT w] using he
  have hsem : Semiconj T f.val g.val := by
    intro x
    rw [hg, comp_apply, comp_apply, hTV x]
  have hfat := fatou_preimage_of_conjugation hTc hVc hTV hVT hiV hsem
  let m := DiskSpec.sphericalArea.restrict univ
  let w := CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere) V (⇑μ : S → ℂ)
  have hm := coefficientPull_measurable (M := .sphere) (N := .sphere) hv
  let ν : SphereCoefficient univ :=
    weightedCoefficientPull V (fun x => CoefficientSpec.beltramiPullValue
      (CoefficientLawsSpec.coefficientDeriv (M := .sphere) (N := .sphere) V x) 1) hm.1 hm.2 μ
  have hν : (ν : S → ℂ) =ᵐ[m] w :=
    coefficientClassPull_ae (M := .sphere) (N := .sphere) hm.1 hm.2 μ (⇑μ : S → ℂ)
      hv hc isOpen_univ (mapsTo_univ _ _) EventuallyEq.rfl
  have hqm : QuasiMeasurePreserving V m m := by
    have hh := Null.pullback_area (M := .sphere) (N := .sphere) hv hc sphereInfty
    have hmeas : Measurable V := hVc.measurable
    refine ⟨hmeas, ?_⟩
    simp only [piecewise_univ] at hh
    change QuasiMeasurePreserving V m DiskSpec.sphericalArea at hh
    have he := hh.absolutelyContinuous
    rw [show m = DiskSpec.sphericalArea from Measure.restrict_univ] at he ⊢
    exact he
  have hνnorm : ∀ᵐ x ∂m, ‖ν x‖ = 0 ∨ ‖ν x‖ = 1 := by
    have hh := (coefficientPull_norm (M := .sphere) (N := .sphere) (⇑μ : S → ℂ)
      hv hc isOpen_univ (mapsTo_univ _ _)).1
    filter_upwards [hν, hh, hqm.ae (show ∀ᵐ x ∂m, ‖μ x‖ = 0 ∨ ‖μ x‖ = 1 from hf.2)]
      with x hνx hh hn
    rwa [hνx, hh]
  have hνinv : CoefficientSpec.sphereCoefficientInvariant g.val ν := by
    have hhg := rat_holomorphic g
    have hcg := rat_componentwiseNonconstant g
    have heq : V ∘ g.val = f.val ∘ V := by
      funext x
      simp only [hg, comp_apply, V]
      exact hTV _
    have hp₁ := coefficientPull_ae (M := .sphere) (N := .sphere) hhg hcg isOpen_univ
      (mapsTo_univ _ _) hν
    have hp₂ := coefficientPull_comp (M := .sphere) (N := .sphere) (P := .sphere)
      (⇑μ : S → ℂ) hhg hcg hv (mapsTo_univ _ _)
    have hp₃ := coefficientPull_comp (M := .sphere) (N := .sphere) (P := .sphere)
      (⇑μ : S → ℂ) hv hc (rat_holomorphic f) (mapsTo_univ _ _)
    have hf' : CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere) f.val (⇑μ : S → ℂ) =ᵐ[m] μ := by
      rw [coefficientPull_coordinates.2.2]
      exact hf.1.2.1
    have hp₄ := coefficientPull_ae (M := .sphere) (N := .sphere) hv hc isOpen_univ
      (mapsTo_univ _ _) hf'
    rw [heq] at hp₂
    have hp := hp₁.trans (hp₂.symm.trans (hp₃.trans (hp₄.trans hν.symm)))
    rw [coefficientPull_coordinates.2.2] at hp
    exact hp
  have hFatOpen : IsOpen (DynSpec.fatouSet f) := isOpen_sUnion fun _ h => h.1
  have hFat : ∀ᵐ x ∂DiskSpec.sphericalArea.restrict (DynSpec.fatouSet g), ν x = 0 := by
    have hh : ∀ᵐ x ∂m, V x ∈ DynSpec.fatouSet f → μ (V x) = 0 := by
      have he := (ae_restrict_iff' hFatOpen.measurableSet).mp hf.1.2.2
      have he' : ∀ᵐ x ∂m, x ∈ DynSpec.fatouSet f → μ x = 0 :=
        he.filter_mono ae_restrict_le
      exact hqm.ae he'
    have hm' : DiskSpec.sphericalArea.restrict (DynSpec.fatouSet g) ≤ m :=
      Measure.restrict_mono (subset_univ _) le_rfl
    have hgOpen : IsOpen (DynSpec.fatouSet g) := isOpen_sUnion fun _ h => h.1
    filter_upwards [hν.filter_mono (ae_mono hm'), hh.filter_mono (ae_mono hm'),
      ae_restrict_mem hgOpen.measurableSet] with x hνx hzero hx
    rw [hνx]
    change μ (V x) * _ = 0
    rw [hzero (hfat hx), zero_mul]
  refine ⟨ν, ⟨⟨⟨1, ?_⟩, hνinv, hFat⟩, hνnorm⟩, hν⟩
  have hh : ∀ᵐ x ∂m, ‖ν x‖ ≤ 1 := hνnorm.mono fun _ h => h.elim (fun e => by simp [e]) le_of_eq
  simpa only [m, Measure.restrict_univ] using hh

private theorem conjugateChartLimit {l : Filter ℕ} {r : ℕ → ℝ} {Z : ℕ → ℂ → S}
    {μ ν : SphereCoefficient univ} {M : Coefficients} (hM : Regular M)
    (hν : (ν : S → ℂ) =ᵐ[DiskSpec.sphericalArea.restrict univ]
      CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere) (mobiusMap (inverseCoefficients M)) μ)
    (hZ : ∀ᶠ n in l, DiskSpec.PlaneSphereUnivalentOn (ball 0 (r n)) (Z n))
    (hlim : CoefficientTendstoLocallyL1 l (fun n => ball 0 (r n))
      (fun n => CoefficientSpec.planeSphereBeltramiPull (Z n) μ) univ (fun _ => 1)) :
    CoefficientTendstoLocallyL1 l (fun n => ball 0 (r n))
      (fun n => CoefficientSpec.planeSphereBeltramiPull (mobiusMap M ∘ Z n) ν) univ (fun _ => 1) := by
  let T := mobiusMap M
  let V := mobiusMap (inverseCoefficients M)
  have hT := D12Complex.Mobius.mobiusMap_holomorphic M hM
  have hV := D12Complex.Mobius.mobiusMap_holomorphic _ (D12Complex.Mobius.regular_inverseCoefficients M hM)
  have hinv := (D12Complex.Mobius.mobiusMap_inverse M hM).1
  have hTv := coefficientPull_inverse (M := .sphere) (N := .sphere) (⇑μ : S → ℂ)
    hV hT (mapsTo_univ _ _) (fun x _ => hinv x)
  have hTν := coefficientPull_ae (M := .sphere) (N := .sphere)
    hT (mobius_comp_base hM) isOpen_univ (mapsTo_univ _ _) hν
  refine ⟨hlim.1, fun K hK hKU => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hlim.2 K hK hKU
  have he : ∀ᶠ n in l,
      CoefficientSpec.planeSphereBeltramiPull (Z n) μ =ᵐ[DiskSpec.planeArea.restrict K]
      CoefficientSpec.planeSphereBeltramiPull (T ∘ Z n) ν := by
    filter_upwards [hZ, hlim.1 K hK hKU] with n hn hk
    have hc := componentwiseNonconstant_of_injOn isOpen_ball hn.2
    have hp₁ := coefficientPull_comp (M := .plane) (N := .sphere) (P := .sphere)
      (⇑ν : S → ℂ) hn.1 hc hT (mapsTo_univ _ _)
    have hp₂ := coefficientPull_ae (M := .plane) (N := .sphere)
      hn.1 hc isOpen_univ (mapsTo_univ _ _) (hTν.trans hTv)
    have hp := (hp₁.trans hp₂).symm
    simp only [coefficientPull_coordinates.2.1] at hp
    exact hp.filter_mono (ae_mono (Measure.restrict_mono hk le_rfl))
  refine ⟨h₁, ?_, h₃.congr' ?_⟩
  · filter_upwards [h₂, he] with n hn hh
    exact hn.congr_fun_ae hh
  · filter_upwards [he] with n he
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]

private theorem reverse_in_sphere_chart (reverse : TermReverseSpec.termReverse_type)
    {d : ℕ} {f : Rat d} {hd : 2 ≤ d} {μ : SphereCoefficient univ}
    {Q : LimitSpec.FreeUltrafilter} {Z : ℕ → ℂ → S} {r : ℕ → ℝ}
    {a : ℕ → ℂ} {h : ℕ → ℕ} {v : ℂ}
    (hf : NormalizedJuliaField hd f μ)
    (hr : Tendsto r (LimitSpec.freeFilter Q) atTop)
    (hZ : ∀ᶠ n in LimitSpec.freeFilter Q,
      DiskSpec.PlaneSphereUnivalentOn (ball 0 (r n)) (Z n) ∧
      MapsTo (Z n) (ball 0 (r n)) (DegreeDefsSpec.criticalSet univ f.val)ᶜ)
    (hvZ : CoefficientTendstoLocallyL1 (LimitSpec.freeFilter Q) (fun n => ball 0 (r n))
      (fun n => CoefficientSpec.planeSphereBeltramiPull (Z n) μ) univ (fun _ => 1))
    (hpos : ∀ᶠ n in LimitSpec.freeFilter Q, 0 < h n ∧ 0 < ‖a n‖ ∧ ‖a n‖ ≤ 1)
    (ha : Tendsto (fun n => ‖a n‖) (LimitSpec.freeFilter Q) (𝓝 0))
    (hv : ‖v‖ = 1)
    (hav : Tendsto (fun n => a n / (‖a n‖ : ℂ)) (LimitSpec.freeFilter Q) (𝓝 v))
    (hstep : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in LimitSpec.freeFilter Q, ∀ z ∈ K,
      RatdefsSpec.ratIterate f (h n) (Z n z) = Z n (z + a n))
    (hsep : ∀ K ≥ (0 : ℝ), ∀ᶠ n in LimitSpec.freeFilter Q, ∀ (j : ℕ) (z : ℂ),
      0 < j → j < h n → ‖z‖ ≤ K → RatdefsSpec.ratIterate f j (Z n 0) ≠ Z n z) :
    ∃ (ξ : ℂ) (j : ℕ → ℕ) (l' : Filter ℕ),
      l' ≤ LimitSpec.freeFilter Q ∧ l'.NeBot ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in l', 0 < j n ∧
        ∃ F : ℂ → ℂ, DiskSpec.HolomorphicOn (ball ξ 20) F ∧
          ∀ z ∈ ball ξ 20, (f.val^[j n]) (Z n z) = Z n (F z) ∧ ‖F z - z + v‖ < ε := by
  let l := LimitSpec.freeFilter Q
  have hK : IsCompact (univ : Set S) := isCompact_univ
  obtain ⟨p, _, hp⟩ := hK.ultrafilter_le_nhds (Q.val.map (fun n => Z n 0)) (by simp)
  obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := rat_exists_two_critical hd f
  obtain ⟨c, q, hcp, hcq, hc, hq⟩ :
      ∃ c q : S, c ≠ p ∧ c ≠ q ∧ c ∈ DegreeDefsSpec.criticalSet univ f.val ∧ q ∈ DegreeDefsSpec.criticalSet univ f.val := by
    by_cases he : c₁ = p
    · exact ⟨c₂, c₁, (fun h => hne (he.trans h.symm)), hne.symm, hc₂, hc₁⟩
    · exact ⟨c₁, c₂, he, hne, hc₁, hc₂⟩
  obtain ⟨M, hM, hMc, hiso⟩ := mobius_at_critical c
  obtain ⟨g, hg⟩ := mobius_conjugate_rat f hM
  obtain ⟨ν, hνg, hν⟩ := conjugateJuliaField hM hf hg hiso
  let T := mobiusMap M
  have hi := (D12Complex.Mobius.mobiusMap_bijective M hM).1
  have ht := D12Complex.Mobius.mobiusMap_holomorphic M hM
  have hTc : Continuous T := continuous_iff_continuousAt.mpr fun x => (ht.2 x trivial).1
  have hsem : Semiconj T f.val g.val := by
    intro x
    rw [hg, comp_apply, comp_apply, (D12Complex.Mobius.mobiusMap_inverse M hM).1 x]
  have hcrit := criticalUnderConjugacy hM hg
  have hinfty : sphereInfty ∈ DegreeDefsSpec.criticalSet univ g.val := by rwa [← hMc, hcrit]
  have hq' : T q ≠ sphereInfty := fun he => hcq (hi (hMc.trans he.symm))
  obtain ⟨q', hqf⟩ := OnePoint.ne_infty_iff_exists.mp hq'
  have hgq : sphereFinite q' ∈ DegreeDefsSpec.criticalSet univ g.val := by
    change (q' : OnePoint ℂ) ∈ DegreeDefsSpec.criticalSet univ g.val
    rw [hqf]
    exact (hcrit q).mpr hq
  have hp' : T p ∈ finiteChart.source := fun he => hcp (hi (hMc.trans he.symm))
  have hcent : Tendsto (fun n => finiteChart (T (Z n 0))) l (𝓝 (finiteChart (T p))) :=
    (chart_continuous (M := .sphere) .finite hp').tendsto.comp ((hTc.continuousAt.tendsto).comp hp)
  let K := ‖finiteChart (T p)‖ + 1
  have hcent' : ∀ᶠ n in l, ‖finiteChart (T (Z n 0))‖ ≤ K :=
    (hcent.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hn => hn.le
  let Z' (n : ℕ) := T ∘ Z n
  have hZ' : ∀ᶠ n in l, 0 < r n ∧
      DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 (r n)) (Z' n) ∧
      MapsTo (Z' n) (DiskSpec.disk 0 (r n)) (DegreeDefsSpec.criticalSet univ g.val)ᶜ ∧
      ‖finiteChart (Z' n 0)‖ ≤ K := by
    filter_upwards [hZ, hr.eventually_gt_atTop 0, hcent'] with n hz hr hc
    refine ⟨hr, ⟨Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      hz.1.1 ht (mapsTo_univ _ _), hi.injOn.comp hz.1.2 (mapsTo_univ _ _)⟩,
      fun z hzd he => hz.2 hzd ((hcrit (Z n z)).mp he), hc⟩
  have hsv : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K,
      RatdefsSpec.ratIterate g (h n) (Z' n z) = Z' n (z + a n) := by
    intro K hK
    filter_upwards [hstep K hK] with n hn z hz
    exact ((hsem.iterate_right (h n)) (Z n z)).symm.trans (congrArg T (hn z hz))
  have hs' : ∀ K ≥ (0 : ℝ), ∀ᶠ n in l, ∀ (j : ℕ) (z : ℂ),
      0 < j → j < h n → ‖z‖ ≤ K → RatdefsSpec.ratIterate g j (Z' n 0) ≠ Z' n z := by
    intro K hK
    filter_upwards [hsep K hK] with n hn j z hj hjh hz he
    exact hn j z hj hjh hz (hi (((hsem.iterate_right j) (Z n 0)).trans he))
  obtain ⟨ξ, j, l', hl', hne', hrev⟩ := reverse_in_critical_infinity_coordinate reverse
    hνg hinfty hgq hr hZ' (conjugateChartLimit hM hν (hZ.mono fun _ hn => hn.1) hvZ)
    hpos ha hv hav hsv hs'
  refine ⟨ξ, j, l', hl', hne', fun ε hε => ?_⟩
  filter_upwards [hrev ε hε] with n ⟨hj, F, hF, he⟩
  exact ⟨hj, F, hF, fun z hz => ⟨hi (((hsem.iterate_right (j n)) (Z n z)).trans
    (he z hz).1), (he z hz).2⟩⟩

end RtOrder

/-- The bounded multiple used to reduce the second return time modulo the
first, conditional on Proposition 8.2. -/
theorem shortReturnTimeQuotient_conditional (reverse : TermReverseSpec.termReverse_type) :
    RtOrderSpec.shortReturnTimeQuotient_type := by
  intro d f hd μ Q R r δ D Y p q A B z₀ b c h t M C l Z hμ hR hr hdata hord hdec hlim hsteps
  let κ := Real.sqrt 3 / 2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  by_contra hnb
  have hDpos : ∀ᶠ n in l, 0 < D n :=
    hdata.mono fun _ ⟨_, _, _, _, _, _, _, _, hh, ht, _, hδ, hδD, _⟩ => hδ.trans_le hδD
  have hdiv := RtOrder.quotient_diverges (U := Q)
    (show ∀ᶠ n in l, 0 < D n ∧ 0 < h n ∧ 0 < t n from by
      filter_upwards [hdata, hDpos] with n hd hDn
      obtain ⟨_, _, _, _, _, _, _, _, hh, ht, _⟩ := hd
      exact ⟨hDn, hh, ht⟩) hnb
  have hratio := RtOrder.scale_ratio_tendsto_zero
    (show ∀ᶠ n in l, 0 < δ n ∧ δ n ≤ D n ∧ 0 < h n from
      hdata.mono fun _ ⟨_, _, _, _, _, _, _, _, hh, _, _, hδ, hδD, _⟩ => ⟨hδ, hδD, hh⟩)
    hord hdiv
  have hsmall := RtOrder.no_proper_recorded hκ
    (show ∀ᶠ n in l, 0 < t n ∧ 0 < δ n ∧ δ n ≤ D n ∧ D n ≤ M ∧
      ‖b n‖ ≤ C * δ n ∧ ‖b n‖ ≤ D n ∧ ‖c n‖ ≤ D n ∧
      κ * δ n * D n ≤ |RtTranslationsSpec.translationDet (b n) (c n)| from
      hdata.mono fun _ ⟨_, _, _, _, _, _, _, _, _, ht, _, hδ, hδD, hM, _, hbC, hbD, hcD, hdet, _⟩ =>
        ⟨ht, hδ, hδD, hM, hbC, hbD, hcD, hdet⟩)
    hdec hdiv
  have hsep := RtOrder.no_proper_chart_hits hd hR
    (show ∀ᶠ n in l, DiskSpec.PlaneSphereUnivalentOn (DiskSpec.disk 0 (R n)) (Y n) ∧
      0 < p n ∧ 0 < q n ∧ ‖A n‖ ≤ M ∧ ‖B n‖ ≤ M ∧
      RtTranslationsSpec.translationDet (A n) (B n) ≠ 0 ∧
      RtTranslationsSpec.RecordedTranslation f.val (R n) (Y n) (p n : ℤ) (A n) ∧
      RtTranslationsSpec.RecordedTranslation f.val (R n) (Y n) (q n : ℤ) (B n) ∧
      0 < h n ∧ RtTranslationsSpec.RecordedTranslation f.val (R n) (Y n) (h n) (b n) ∧
      0 < D n ∧ D n ≤ M ∧ ‖b n‖ ≤ D n ∧ ‖z₀ n‖ ≤ 1 from
      hdata.mono (fun _ ⟨hy, hp, hq, hA, hB, hind, hrA, hrB, hh, _, hrec, hδ, hδD, hM,
        _, _, hbD, _, _, hz, _⟩ =>
        ⟨hy, hp, hq, hA, hB, hind, hrA, hrB, hh, hrec, hδ.trans_le hδD, hM, hbD, hz⟩))
    hsmall
  let a (n : ℕ) := b n / (D n : ℂ)
  have haD : ∀ᶠ n in l, ‖a n‖ = ‖b n‖ / D n := by
    filter_upwards [hDpos] with n hn
    change ‖b n / (D n : ℂ)‖ = ‖b n‖ / D n
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn.le]
  have ha : Tendsto (fun n => ‖a n‖) l (𝓝 0) := by
    have ht : Tendsto (fun n => C * (δ n / D n)) l (𝓝 0) := by
      simpa using hratio.const_mul C
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall (fun _ => norm_nonneg _)
    · filter_upwards [hdata, hDpos, haD] with n hn hd he
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbC, _⟩ := hn
      rw [he, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hbC hd.le
  have hbn : ∀ᶠ n in l, 0 < ‖b n‖ :=
    hdata.mono (fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, hδ, _, _, hbδ, _⟩ => hδ.trans_le hbδ)
  obtain ⟨v, hv, hvlim⟩ := RtOrder.unit_direction_limit Q hbn
  have hvlim' : Tendsto (fun n => a n / (‖a n‖ : ℂ)) l (𝓝 v) := by
    apply hvlim.congr'
    filter_upwards [haD, hDpos, hbn] with n he hd hb
    rw [he]
    simp only [a, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hd.ne', Complex.ofReal_ne_zero.mpr hb.ne']
  obtain ⟨ξ, j, l', hl', hne', hrev⟩ := RtOrder.reverse_in_sphere_chart reverse hμ hr
    (show ∀ᶠ n in l, DiskSpec.PlaneSphereUnivalentOn (ball 0 (r n)) (Z n) ∧
      MapsTo (Z n) (ball 0 (r n)) (DegreeDefsSpec.criticalSet univ f.val)ᶜ from
      hdata.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hZ, hM⟩ =>
        ⟨hZ, hM⟩) hlim
    (show ∀ᶠ n in l, 0 < (h n).toNat ∧ 0 < ‖a n‖ ∧ ‖a n‖ ≤ 1 from by
      filter_upwards [hdata, hbn, hDpos, haD] with n hn hb hd he
      obtain ⟨_, _, _, _, _, _, _, _, hh, _, _, _, _, _, _, _, hbD, _⟩ := hn
      rw [he]
      exact ⟨by omega, div_pos hb hd, (div_le_one hd).mpr hbD⟩)
    ha hv hvlim' (fun K hK => (hsteps K hK).mono fun _ hn z hz => (hn z hz).1)
    (fun K hK => (hsep K hK).mono fun n hn j z hj hjh hz => by
      simpa only [Z, mul_zero, add_zero] using hn j z hj hjh hz)
  let inst : l'.NeBot := hne'
  exact RtOrder.no_reverse_step (D := D) (δ := δ) (h := h) (t := t)
    (b := b) (c := c) (z₀ := z₀) (Y := Y) (M := M) (C := C) hl' hκ hR hr
    (hdata.mono fun _ ⟨_, _, _, _, _, _, _, _, hh, ht, _, hδ, hδD, hM, hbδ, hbC, hbD,
      hcD, hdet, hz, hZ, _⟩ =>
      ⟨hδ, hδD, hM, hh, ht, hbδ, hbC, hbD, hcD, hdet, hz, hZ.2⟩)
    hdec ((hsteps (closedBall ξ 22) (isCompact_closedBall ..)).mono
      (fun _ hn z hz => hn z (ball_subset_closedBall hz))) hvlim hrev

end YeChenII

theorem _root_.«YeChenII».«shortReturnTimeQuotient» : _root_.«YeChenII».«RtOrderSpec».«shortReturnTimeQuotient_type» :=
  @_root_.«YeChenII».«shortReturnTimeQuotient_conditional» (@_root_.«YeChenII».«termReverse»)
