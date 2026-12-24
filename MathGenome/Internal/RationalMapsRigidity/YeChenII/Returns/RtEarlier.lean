import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtEarlier
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.LatIndependent
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.OpOpposite
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtSecants
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtMarked
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.LatIndependent
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.OpOpposite
noncomputable section

open Filter Set Metric Function MeasureTheory
open scoped Topology ENNReal

namespace YeChenII

open DiskSpec CoefficientSpec RtSecantsSpec RtIdentityDataSpec LimitSpec RatdefsSpec

open private return_eq return_of_eq scale_bounds scale_limits first_order_remainder
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtSecants

private theorem image_return (s : Data) {n j : ℕ} (hn : s.ValidAt n)
    (hj : j ∈ identityReturnTimes s.f (s.Y n) s.D (s.z₀ n) (s.h n)) :
    s.z₀ n ∈ s.dom n j ∧ s.M n j (s.z₀ n) ∈ s.D := by
  obtain ⟨b, hb, he⟩ := hj.2.2
  obtain ⟨ha, hm⟩ := return_of_eq s n j hn.2.1.2 hn.2.2.1.1 (hn.2.2.1.2.1 hb) he
  exact ⟨ha, hm ▸ hb⟩

private theorem small_inside (s : Data) {n : ℕ} (hn : s.ValidAt n)
    {z : ℂ} (hz : ‖z - s.z₀ n‖ ≤ s.radius / 2) : z ∈ s.D := by
  have hcenter := mem_ball.mp hn.1
  exact mem_closedBall.mpr ((dist_triangle z (s.z₀ n) s.center).trans
    (by rw [dist_eq_norm z (s.z₀ n)]; linarith))

private theorem iterate_remaining (s : Data) {n k : ℕ} (hk : k ≤ s.p n)
    {a b : ℂ} (he : RatdefsSpec.ratIterate s.f k (s.Y n (s.z₀ n)) = s.Y n a)
    (hp : RatdefsSpec.ratIterate s.f (s.p n) (s.Y n (s.z₀ n)) = s.Y n b) :
    RatdefsSpec.ratIterate s.f (s.p n - k) (s.Y n a) = s.Y n b := by
  rw [← he, ← hp]
  change (s.f.val^[s.p n - k]) ((s.f.val^[k]) _) = (s.f.val^[s.p n]) _
  rw [← iterate_add_apply, Nat.sub_add_cancel hk]

/-- Both strict prefixes are controlled on a fixed neighborhood of the
point where their orbit equality is known. -/
private def BranchAt (s : Data) (n j : ℕ) (x v : ℂ) (R C : ℝ) : Prop :=
  s.M n j x = x + v ∧
  ‖deriv (s.M n j) x - 1‖ ≤ C * Real.sqrt (s.eps n) ∧
  ball x R ⊆ s.dom n j ∧ HolomorphicOn (ball x R) (s.M n j) ∧
  ∀ z ∈ ball x R, ‖iteratedDeriv 2 (s.M n j) z‖ ≤ C

private theorem branch_error {s : Data} {n j : ℕ} {x v y : ℂ} {R C : ℝ}
    (hC : 0 ≤ C) (h : BranchAt s n j x v R C) (hy : y ∈ ball x R) :
    ‖s.M n j y - y - v‖ ≤
      C * Real.sqrt (s.eps n) * ‖y - x‖ + C * ‖y - x‖ ^ 2 := by
  obtain ⟨hx, hd, _, hF, h₂⟩ := h
  have hT := first_order_remainder hC hy hF h₂
  calc
    _ = ‖(s.M n j y - s.M n j x - deriv (s.M n j) x * (y-x)) +
          (deriv (s.M n j) x - 1) * (y-x)‖ := by congr 1; rw [hx]; ring
    _ ≤ ‖s.M n j y - s.M n j x - deriv (s.M n j) x * (y-x)‖ +
          ‖(deriv (s.M n j) x - 1) * (y-x)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) hT

private theorem earlier_branches (s : Data) (hv : s.Valid) {A : ℝ} (hA : 0 < A)
    {k : ℕ → ℕ} {w : ℕ → ℂ}
    (hk : ∀ᶠ n in s.l, 0 < k n ∧ k n < s.p n ∧ ‖w n‖ ≤ A * s.rho n ∧
      RatdefsSpec.ratIterate s.f (k n) (s.Y n (s.z₀ n)) = s.Y n (s.z₀ n + w n)) :
    ∃ R > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in s.l,
      ‖s.d n‖ ≤ ‖w n‖ ∧
      BranchAt s n (k n) (s.z₀ n) (w n) R C ∧
      BranchAt s n (s.p n - k n) (s.z₀ n + w n) (s.d n - w n) R C := by
  obtain ⟨R, hR, C, hC, hsec⟩ := shortReturnSecants s hv (2 * A) (by positivity)
  have hsmall : ∀ᶠ n in s.l, A * s.rho n < s.radius / 2 :=
    (show Tendsto (fun n => A * s.rho n) s.l (𝓝 0) by
      simpa using tendsto_const_nhds.mul (scale_limits s hv).2.1).eventually_lt_const
        (half_pos s.radius_pos)
  refine ⟨R, hR, C, hC, ?_⟩
  filter_upwards [hv.1, hk, hsec, hsmall] with n hn hkn hsec hsmall
  obtain ⟨hk₀, hkp, hw, he⟩ := hkn
  have hmin := hn.2.2.1
  have hp := hmin.2.2.1
  obtain ⟨hpdom, hpD⟩ := image_return s hn hp
  let a := s.z₀ n + w n
  let b := s.M n (s.p n) (s.z₀ n)
  have ha : a ∈ s.D := small_inside s hn (by
    change ‖s.z₀ n + w n - s.z₀ n‖ ≤ _
    rw [add_sub_cancel_left]; exact hw.trans hsmall.le)
  obtain ⟨hkdom, hke⟩ := return_of_eq s n (k n) hn.2.1.2 hmin.1 (hmin.2.1 ha) he.symm
  have hdw : ‖s.d n‖ ≤ ‖w n‖ := by
    have hj : k n ∈ identityReturnTimes s.f (s.Y n) s.D (s.z₀ n) (s.h n) :=
      ⟨hk₀, hkp.le.trans hp.2.1, ⟨a, ha, he.symm⟩⟩
    have hm := hmin.2.2.2 _ hj
    change ‖s.d n‖ ≤ ‖s.M n (k n) (s.z₀ n) - s.z₀ n‖ at hm
    simpa [hke, a, add_sub_cancel_left] using hm
  have hre := iterate_remaining s hkp.le he (return_eq s n (s.p n) hpdom).symm
  obtain ⟨hrdom, hrE⟩ := return_of_eq s n (s.p n - k n) hn.2.1.2
    (hmin.2.1 ha) (hmin.2.1 hpD) hre.symm
  have han : ‖a - s.z₀ n‖ = ‖w n‖ := by simp [a, add_sub_cancel_left]
  have hbn : ‖b - s.z₀ n‖ = ‖s.d n‖ := rfl
  obtain ⟨_, _, hd₁, hdom₁, hf₁, h₂₁⟩ := hsec (k n) (s.z₀ n) a hk₀
    (hkp.trans_le hp.2.1) (hmin.2.1 ha) hkdom hke (by
      rw [sub_self, norm_zero, zero_add, han, two_mul, add_mul]
      linarith [norm_nonneg (w n)])
  obtain ⟨_, _, hd₂, hdom₂, hf₂, h₂₂⟩ := hsec (s.p n - k n) a b (by omega)
    ((Nat.sub_lt (hk₀.trans hkp) hk₀).trans_le hp.2.1) (hmin.2.1 hpD) hrdom hrE (by
      rw [han, hbn, two_mul, add_mul]; linarith)
  refine ⟨hdw, ⟨hke, hd₁, hdom₁, hf₁, h₂₁⟩, ⟨?_, hd₂, hdom₂, hf₂, h₂₂⟩⟩
  rw [hrE]
  change b = s.z₀ n + w n + (b - s.z₀ n - w n)
  ring


private theorem norm_div_real {z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    ‖z / (r : ℂ)‖ = ‖z‖ / r := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem limit_le_of_eventually {l : Filter ℕ} [l.NeBot] {f g : ℕ → ℝ} {a b : ℝ}
    (ha : Tendsto f l (𝓝 a)) (hb : Tendsto g l (𝓝 b)) (hle : ∀ᶠ n in l, f n ≤ g n) :
    a ≤ b := le_of_tendsto_of_tendsto ha hb hle

private theorem remaining_minimum (s : Data) (hv : s.Valid) {R C : ℝ} (hR : 0 < R)
    (hC : 0 < C) {k : ℕ → ℕ} {w : ℕ → ℂ}
    (hw₀ : Tendsto (fun n => ‖w n‖) s.l (𝓝 0))
    (hk : ∀ᶠ n in s.l, k n < s.p n)
    (hbranch : ∀ᶠ n in s.l, ‖s.d n‖ ≤ ‖w n‖ ∧
      BranchAt s n (s.p n - k n) (s.z₀ n + w n) (s.d n - w n) R C) :
    ∀ᶠ n in s.l,
      ‖s.d n‖ / ‖w n‖ ≤ ‖s.d n - w n‖ / ‖w n‖ +
        (C * Real.sqrt (s.eps n) + C * ‖w n‖) := by
  let err n := C * Real.sqrt (s.eps n) + C * ‖w n‖
  have herr : Tendsto err s.l (𝓝 0) := by
    simpa [err] using (tendsto_const_nhds.mul (scale_limits s hv).1).add
      (tendsto_const_nhds.mul hw₀)
  have hclose : ∀ᶠ n in s.l, (2 + err n) * ‖w n‖ < s.radius / 2 :=
    (show Tendsto (fun n => (2 + err n) * ‖w n‖) s.l (𝓝 0) by
      simpa using (tendsto_const_nhds.add herr).mul hw₀).eventually_lt_const
        (half_pos s.radius_pos)
  filter_upwards [hv.1, hk, hbranch, hclose, hw₀.eventually_lt_const hR] with
    n hn hk hb hclose hwr
  obtain ⟨hdw, hb⟩ := hb
  let j := s.p n - k n
  let z := s.z₀ n
  let m := s.M n j z
  have hy : z ∈ ball (z + w n) R := by
    rw [mem_ball, dist_comm, dist_eq_norm, add_sub_cancel_left]; exact hwr
  have hrem : ‖m - z - (s.d n - w n)‖ ≤ err n * ‖w n‖ := by
    simpa [m, j, z, err, norm_sub_rev (s.z₀ n) _, add_sub_cancel_left, add_mul, pow_two,
      mul_assoc] using branch_error hC.le hb hy
  have hbound : ‖m - z‖ ≤ ‖s.d n - w n‖ + err n * ‖w n‖ := calc
    _ ≤ ‖s.d n - w n‖ + ‖m - z - (s.d n - w n)‖ := by
      convert (norm_add_le (s.d n - w n) (m - z - (s.d n - w n))) using 2
      ring
    _ ≤ _ := add_le_add_right hrem _
  have hD : m ∈ s.D := small_inside s hn (hbound.trans (by
    calc
      _ ≤ (‖s.d n‖ + ‖w n‖) + err n * ‖w n‖ :=
        add_le_add_left (norm_sub_le _ _) _
      _ ≤ (2 + err n) * ‖w n‖ := by rw [show (2 + err n) * ‖w n‖ = 2 * ‖w n‖ + err n * ‖w n‖ by ring]; linarith
      _ ≤ _ := hclose.le))
  have hmin := hn.2.2.1
  have hj : j ∈ identityReturnTimes s.f (s.Y n) s.D z (s.h n) := by
    refine ⟨by dsimp [j]; omega, (Nat.sub_le _ _).trans hmin.2.2.1.2.1, ?_⟩
    exact ⟨m, hD, return_eq s n j (hb.2.2.1 hy)⟩
  have hm := hmin.2.2.2 j hj
  have hwp := hn.2.2.2.2.2.1.trans_le hdw
  exact (div_le_iff₀ hwp).2 (hm.trans (hbound.trans_eq (by
    dsimp [err]
    field_simp)))

private def zoom (z a u : ℂ) : ℂ := z + a * u
private def zoomOut (z a y : ℂ) : ℂ := (y - z) / a

private theorem zoom_apply_out {z a y : ℂ} (ha : a ≠ 0) :
    zoom z a (zoomOut z a y) = y := by
  unfold zoom zoomOut
  rw [mul_div_cancel₀ _ ha]
  ring

private theorem norm_zoom_sub (z : ℂ) {q : ℝ} (hq : 0 ≤ q) {e : ℂ}
    (he : ‖e‖ = 1) (u : ℂ) : ‖zoom z ((q : ℂ) * e) u - z‖ = q * ‖u‖ := by
  simp [zoom, add_sub_cancel_left, Complex.norm_real, abs_of_nonneg hq, he]

private theorem zoom_univalent {U V : Set ℂ} {Y : ℂ → S} {z a : ℂ}
    (hV : IsOpen V) (ha : a ≠ 0) (hY : PlaneSphereUnivalentOn U Y)
    (hm : MapsTo (zoom z a) V U) :
    PlaneSphereUnivalentOn V (Y ∘ zoom z a) := by
  have hder (u : ℂ) : HasDerivAt (zoom z a) a u :=
    (hasDerivAt_const_mul (x := u) a).const_add z
  refine ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
    ⟨hV, fun u _ => (hder u).differentiableAt⟩ hY.1 hm, hY.2.comp ?_ hm⟩
  intro u _ v _ he
  exact mul_left_cancel₀ ha (add_left_cancel he)

private theorem zoom_input (s : Data) {q : ℕ → ℝ} (hq : Tendsto q s.l (𝓝 0))
    (hqp : ∀ᶠ n in s.l, 0 < q n) {e : ℂ} (he : ‖e‖ = 1)
    (hv : s.Valid) {B : ℝ} (_hB : 0 ≤ B) :
    ∀ᶠ n in s.l, ∀ u : ℂ, ‖u‖ ≤ B →
      zoom (s.z₀ n) ((q n : ℂ) * e) u ∈ s.D := by
  have hsmall : ∀ᶠ n in s.l, q n * B < s.radius / 2 :=
    (show Tendsto (fun n => q n * B) s.l (𝓝 0) by
      simpa using hq.mul tendsto_const_nhds).eventually_lt_const (half_pos s.radius_pos)
  filter_upwards [hv.1, hqp, hsmall] with n hn hqn hsmall u hu
  apply small_inside s hn
  rw [norm_zoom_sub _ hqn.le he]
  exact (mul_le_mul_of_nonneg_left hu hqn.le).trans hsmall.le

/-- A common estimate for both zoom levels. Dividing the coordinate
displacement by the step parameter leaves the same limiting vector. -/
private theorem zoom_branch (s : Data) {R C : ℝ} (hR : 0 < R) (hC : 0 < C)
    {j : ℕ → ℕ} {x v : ℕ → ℂ} {r q step : ℕ → ℝ} {e V : ℂ}
    (he : ‖e‖ = 1) (hq : Tendsto q s.l (𝓝 0))
    (hs : Tendsto (fun n => Real.sqrt (s.eps n) / step n) s.l (𝓝 0))
    (ht : Tendsto (fun n => q n / step n) s.l (𝓝 0))
    (hlim : Tendsto (fun n => v n / (r n : ℂ)) s.l (𝓝 V))
    (hb : ∀ᶠ n in s.l, 0 < q n ∧ 0 < step n ∧ q n * step n = r n ∧
      ‖x n - s.z₀ n‖ ≤ q n ∧ BranchAt s n (j n) (x n) (v n) R C) :
    ∀ B η : ℝ, 0 ≤ B → 0 < η → ∀ᶠ n in s.l, ∀ u : ℂ, ‖u‖ ≤ B →
      let a := (q n : ℂ) * e
      let y := zoom (s.z₀ n) a u
      let out := zoomOut (s.z₀ n) a (s.M n (j n) y)
      y ∈ s.dom n (j n) ∧ ‖(out - u) / (step n : ℂ) - V / e‖ < η := by
  intro B η hB hη
  let L := B + 1
  have hsmall : ∀ᶠ n in s.l, q n * L < R :=
    (show Tendsto (fun n => q n * L) s.l (𝓝 0) by
      simpa using hq.mul tendsto_const_nhds).eventually_lt_const hR
  have herror : ∀ᶠ n in s.l,
      C * (Real.sqrt (s.eps n) / step n) * L + C * (q n / step n) * L ^ 2 < η / 2 :=
    (show Tendsto (fun n => C * (Real.sqrt (s.eps n) / step n) * L +
        C * (q n / step n) * L ^ 2) s.l (𝓝 0) by
      simpa using ((tendsto_const_nhds.mul hs).mul tendsto_const_nhds).add
        ((tendsto_const_nhds.mul ht).mul tendsto_const_nhds)).eventually_lt_const (half_pos hη)
  have hnear := (Metric.tendsto_nhds.mp hlim) (η/2) (half_pos hη)
  have he₀ : e ≠ 0 := by intro h; simp [h] at he
  filter_upwards [hb, hsmall, herror, hnear] with n hn hsmall herror hnear u hu
  obtain ⟨hqn, hstep, hr, hx, hb⟩ := hn
  dsimp only
  let a := (q n : ℂ) * e
  let y := zoom (s.z₀ n) a u
  let m := s.M n (j n) y
  have hrp : 0 < r n := hr ▸ mul_pos hqn hstep
  have ha : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hqn.ne') he₀
  have hd : ‖y - x n‖ ≤ q n * L := calc
    _ ≤ ‖y - s.z₀ n‖ + ‖x n - s.z₀ n‖ := by
      simpa only [dist_eq_norm, norm_sub_rev (s.z₀ n) (x n)] using
        dist_triangle y (s.z₀ n) (x n)
    _ ≤ _ := by
      rw [norm_zoom_sub _ hqn.le he, mul_add, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_left hu hqn.le) hx
  have hy : y ∈ ball (x n) R := mem_ball.mpr (by rw [dist_eq_norm]; exact hd.trans_lt hsmall)
  refine ⟨hb.2.2.1 hy, ?_⟩
  have ha₁ : (zoomOut (s.z₀ n) a m - u) / (step n : ℂ) -
      (v n / (r n : ℂ)) / e = (m - y - v n) / ((r n : ℂ) * e) := by
    have hrc : (r n : ℂ) = (q n : ℂ) * (step n : ℂ) := by exact_mod_cast hr.symm
    unfold zoomOut
    dsimp [y, a, zoom]
    rw [hrc]
    field_simp [Complex.ofReal_ne_zero.mpr hqn.ne', Complex.ofReal_ne_zero.mpr hstep.ne', he₀]
    ring
  have hrem : ‖m - y - v n‖ ≤
      (C * (Real.sqrt (s.eps n) / step n) * L + C * (q n / step n) * L ^ 2) * r n := calc
    _ ≤ C * Real.sqrt (s.eps n) * ‖y - x n‖ + C * ‖y - x n‖ ^ 2 :=
      branch_error hC.le hb hy
    _ ≤ C * Real.sqrt (s.eps n) * (q n * L) + C * (q n * L) ^ 2 := by gcongr
    _ = _ := by rw [← hr]; field_simp
  calc
    _ ≤ ‖(zoomOut (s.z₀ n) a m - u) / (step n : ℂ) - (v n / (r n : ℂ)) / e‖ +
          ‖(v n / (r n : ℂ)) / e - V / e‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < η/2 + η/2 := by
      apply add_lt_add
      · rw [ha₁, norm_div, norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg hrp.le]
        exact ((div_le_iff₀ hrp).2 hrem).trans_lt herror
      · rw [← sub_div, norm_div, he, div_one]
        rwa [dist_eq_norm] at hnear
    _ = η := by ring


private theorem zoom_power (s : Data) {q : ℕ → ℝ} {e : ℂ} (he : ‖e‖ = 1)
    {n j : ℕ} (hq : 0 < q n) {u : ℂ}
    (hu : zoom (s.z₀ n) ((q n : ℂ) * e) u ∈ s.dom n j) :
    let A := zoom (s.z₀ n) ((q n : ℂ) * e)
    let out := zoomOut (s.z₀ n) ((q n : ℂ) * e) (s.M n j (A u))
    RatdefsSpec.ratIterate s.f j ((s.Y n ∘ A) u) = (s.Y n ∘ A) out := by
  dsimp only [Function.comp_apply]
  have he₀ : e ≠ 0 := fun h => by simp [h] at he
  rw [zoom_apply_out (mul_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne') he₀)]
  exact (return_eq s n j hu).symm

private theorem radial_chart (s : Data) {n : ℕ} (hn : s.ValidAt n)
    {r : ℝ} (hr : 0 < r) {e : ℂ} (he : ‖e‖ = 1) :
    PlaneSphereUnivalentOn (disk 0 (s.radius / 2 / r))
      (s.Y n ∘ zoom (s.z₀ n) ((r : ℂ) * e)) := by
  have he₀ : e ≠ 0 := fun h => by simp [h] at he
  apply zoom_univalent isOpen_ball (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') he₀) hn.2.1
  intro u hu
  apply hn.2.2.1.2.1 (small_inside s hn ?_)
  rw [norm_zoom_sub _ hr.le he]
  have h := (lt_div_iff₀ hr).mp (mem_ball_zero_iff.mp hu)
  linarith

private theorem zoom_field_change {l : Filter ℕ} {U W : ℕ → Set ℂ}
    {g h : ℕ → ℂ → ℂ} {V : Set ℂ} {ν : ℂ → ℂ}
    (hc : EventuallyContainsCompacts l W V) (heq : g =ᶠ[l] h)
    (hL : CoefficientTendstoLocallyL1 l U g V ν) :
    CoefficientTendstoLocallyL1 l W h V ν := by
  refine ⟨hc, fun K hK hk => ?_⟩
  obtain ⟨hi, hj, ht⟩ := hL.2 K hK hk
  refine ⟨hi, ?_, ht.congr' ?_⟩
  · filter_upwards [heq, hj] with n he hh
    rwa [← he]
  · filter_upwards [heq] with n hn
    rw [hn]

private def enlargedDisk (s : Data) (r : ℕ → ℝ) (good : ℕ → Prop) [DecidablePred good]
    (n : ℕ) : ℝ := if good n then s.radius / 2 / r n else 1

private def enlargedChart (s : Data) (r : ℕ → ℝ) (good : ℕ → Prop) [DecidablePred good]
    (n : ℕ) : ℂ → S :=
  if good n then s.Y n ∘ zoom (s.z₀ n) (r n : ℂ) else sphereFinite

private theorem univalent_finite_disk : PlaneSphereUnivalentOn (disk 0 1) sphereFinite := by
  refine ⟨⟨isOpen_ball, fun z _ => ?_⟩, D12Complex.sphereFinite_injective.injOn⟩
  refine ⟨D12Complex.continuous_sphereFinite.continuousAt, .finite, OnePoint.coe_ne_infty _, ?_⟩
  exact ⟨univ, mem_univ _, isOpen_univ, fun _ _ => differentiableAt_id⟩

private theorem enlarged_disks_exhaust (s : Data) {r : ℕ → ℝ}
    (hr : Tendsto r s.l (𝓝 0)) {good : ℕ → Prop} [DecidablePred good]
    (hg : ∀ᶠ n in s.l, good n) (hp : ∀ᶠ n in s.l, 0 < r n) (B : ℝ) :
    ∀ᶠ n in s.l, B < enlargedDisk s r good n := by
  have hsm : ∀ᶠ n in s.l, B * r n < s.radius / 2 :=
    (show Tendsto (fun n => B * r n) s.l (𝓝 0) by
      simpa using tendsto_const_nhds.mul hr).eventually_lt_const (half_pos s.radius_pos)
  filter_upwards [hg, hp, hsm] with n hg hp hsm
  simpa [enlargedDisk, hg, lt_div_iff₀ hp] using hsm

private theorem enlarged_translation (s : Data) {r : ℕ → ℝ}
    (hr : Tendsto r s.l (𝓝 0)) {good : ℕ → Prop} [DecidablePred good]
    (hg : ∀ᶠ n in s.l, good n) (hp : ∀ᶠ n in s.l, 0 < r n)
    {j t : ℕ → ℕ} (ht : ∀ᶠ n in s.l, t n = j n)
    (hv : ∀ᶠ n in s.l, s.ValidAt n)
    {V : ℂ}
    (hstep : ∀ B η : ℝ, 0 ≤ B → 0 < η → ∀ᶠ n in s.l, ∀ u : ℂ, ‖u‖ ≤ B →
      let y := zoom (s.z₀ n) (r n : ℂ) u
      let out := zoomOut (s.z₀ n) (r n : ℂ) (s.M n (j n) y)
      y ∈ s.dom n (j n) ∧ ‖out - u - V‖ < η) :
    let U := fun n => disk 0 (enlargedDisk s r good n)
    let Y := enlargedChart s r good
    let F := fun n => RatdefsSpec.ratIterate s.f (t n) ∘ Y n
    TendstoLocallyUniformlyOn s.l dist
      (fun n => compDomain (U n) (F n) (chartInverseDomain (U n) (Y n)))
      (fun n => chartInverse (U n) (Y n) ∘ F n) univ (fun z => z + V) := by
  intro U Y F
  have hlocal (K : Set ℂ) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in s.l, ∀ u ∈ K, ∃ v ∈ U n, u ∈ U n ∧ F n u = Y n v ∧ dist v (u + V) < δ := by
    obtain ⟨B, hB, hnorm⟩ := hK.isBounded.exists_pos_norm_le
    filter_upwards [hg, hp, ht, hv, hstep B δ hB.le hδ,
      enlarged_disks_exhaust s hr hg hp (B + ‖V‖ + δ)] with n hg hp ht hv hs hd
    intro u hu
    obtain ⟨hdom, hclose⟩ := hs u (hnorm u hu)
    let out := zoomOut (s.z₀ n) (r n : ℂ) (s.M n (j n) (zoom (s.z₀ n) (r n : ℂ) u))
    have hd' : dist out (u + V) < δ := by
      simpa only [dist_eq_norm, ← sub_sub] using hclose
    have hpow := zoom_power s (e := 1) (by simp) hp (by simpa using hdom) 
    have hb : ‖out‖ < B + ‖V‖ + δ := by
      have hle := norm_le_norm_add_norm_sub (u + V) out
      rw [norm_sub_rev (u + V) out] at hle
      have hT := (norm_add_le u V).trans (add_le_add_left (hnorm u hu) _)
      rw [dist_eq_norm] at hd'
      linarith
    exact ⟨out, mem_ball_zero_iff.mpr (hb.trans hd), mem_ball_zero_iff.mpr (by
      have := hnorm u hu
      linarith [norm_nonneg V]), by simpa [F, Y, enlargedChart, hg, ht, out] using hpow, hd'⟩
  refine ⟨?_, ?_⟩
  · intro K hK _
    filter_upwards [hlocal K hK 1 zero_lt_one] with n hn u hu
    obtain ⟨v, hv, hU, he, _⟩ := hn u hu
    exact ⟨hU, ⟨v, hv, he.symm⟩⟩
  · intro K hK _ η hη
    filter_upwards [hlocal K hK η hη, hg, hp, hv] with n hn hg hp hv u hu
    obtain ⟨v, hv', _, he, hd⟩ := hn u hu
    have hY : PlaneSphereUnivalentOn (U n) (Y n) := by
      simpa [U, Y, enlargedDisk, enlargedChart, hg] using
        radial_chart s hv hp (e := 1) (by simp)
    change dist (invFunOn (Y n) (U n) (F n u)) (u+V) < η
    rw [he, hY.2.leftInvOn_invFunOn hv']
    exact hd


private theorem rotation_pull {U : Set ℂ} {P : ℂ → S} (hP : PlaneSphereHolomorphicOn U P)
    (μ : S → ℂ) {e u : ℂ} (hu : e * u ∈ U) :
    planeSphereBeltramiPull (P ∘ fun z => e * z) μ u =
      (star e / e) * planeSphereBeltramiPull P μ (e * u) := by
  by_cases hp : P (e * u) = sphereInfty
  · simp [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor, hp]
  have hh := (Germs.holomorphic_iff (M := .plane) (N := .sphere) U P).mp hP
  obtain ⟨B, hB, _, hd⟩ := (hh.2 _ hu).2 () .finite (mem_univ _) hp
  have hdiff : DifferentiableAt ℂ (finiteChart ∘ P) (e * u) := hd _ hB
  have hder : deriv (finiteChart ∘ (P ∘ fun z => e * z)) u =
      deriv (finiteChart ∘ P) (e * u) * e :=
    (hdiff.hasDerivAt.comp u (hasDerivAt_const_mul (x := u) e)).deriv
  change planeSphereBeltramiPull (P ∘ fun z => e * z) μ u = _
  simp only [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
    Function.comp_apply, hp, ite_false, hder, CoefficientSpec.beltramiPullValue, one_mul,
    star_mul, mul_div_mul_comm]
  ring

private theorem rotated_field (s : Data) (hv : s.Valid) (μ : SphereCoefficient univ)
    {q : ℕ → ℝ} (hqp : ∀ᶠ n in s.l, 0 < q n) {e ν : ℂ} (he : ‖e‖ = 1)
    (hL : CoefficientTendstoLocallyL1 s.l
      (fun n => zoom (s.z₀ n) (q n : ℂ) ⁻¹' disk s.center s.radius)
      (fun n => planeSphereBeltramiPull (s.Y n ∘ zoom (s.z₀ n) (q n : ℂ)) μ)
      univ (fun _ => ν)) :
    CoefficientTendstoLocallyL1 s.l (fun _ => disk 0 1)
      (fun n => planeSphereBeltramiPull (s.Y n ∘ zoom (s.z₀ n) ((q n : ℂ) * e)) μ)
      (disk 0 1) (fun _ => (star e / e) * ν) := by
  let rot := fun z : ℂ => e * z
  let phase := star e / e
  have hp : ‖phase‖ = 1 := by simp [phase, he]
  have he₀ : e ≠ 0 := fun h => by simp [h] at he
  have hrot : Injective rot := fun _ _ h => mul_left_cancel₀ he₀ h
  have hder (u : ℂ) : HasDerivAt rot e u := hasDerivAt_const_mul (x := u) e
  refine ⟨fun K _ hK => Eventually.of_forall fun _ => hK, ?_⟩
  intro K hK _
  have hK' := hK.image (continuous_const.mul continuous_id : Continuous rot)
  have hJac (u : ℂ) : |(fderiv ℝ rot u).det| = 1 := by
    rw [Change.abs_det_complex _ _ (hder u).differentiableAt, (hder u).deriv, he, one_pow]
  have hD (u : ℂ) (_ : u ∈ K) :
      HasFDerivWithinAt rot (fderiv ℝ rot u) K u :=
    ((hder u).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  let P n := s.Y n ∘ zoom (s.z₀ n) (q n : ℂ)
  let G n := planeSphereBeltramiPull (P n) μ
  let F n := planeSphereBeltramiPull (s.Y n ∘ zoom (s.z₀ n) ((q n : ℂ) * e)) μ
  have hEq : ∀ᶠ n in s.l, EqOn (F n) (fun u => phase * G n (rot u)) K := by
    filter_upwards [hv.1, hqp, hL.1 (rot '' K) hK' (subset_univ _)] with n hn hq hW
    let W := zoom (s.z₀ n) (q n : ℂ) ⁻¹' disk s.center s.radius
    have hWO : IsOpen W := isOpen_ball.preimage
      (continuous_const.add (continuous_const.mul continuous_id))
    have hmap : MapsTo (zoom (s.z₀ n) (q n : ℂ)) W (s.U n) :=
      fun u hu => hn.2.2.1.2.1 (ball_subset_closedBall hu)
    have hP : PlaneSphereHolomorphicOn W (P n) :=
      (zoom_univalent hWO (Complex.ofReal_ne_zero.mpr hq.ne') hn.2.1 hmap).1
    have hcomp : s.Y n ∘ zoom (s.z₀ n) ((q n : ℂ) * e) = P n ∘ rot := by
      ext u
      dsimp [P, rot, zoom]
      rw [mul_assoc]
    intro u hu
    have hmem : rot u ∈ W := hW ⟨u, hu, rfl⟩
    simpa [F, hcomp, phase, G, rot] using rotation_pull hP (μ : S → ℂ) hmem
  obtain ⟨_, hInt, hLim⟩ := hL.2 (rot '' K) hK' (subset_univ _)
  have hfinite : volume K ≠ ∞ := (hK.measure_lt_top (μ := volume)).ne
  refine ⟨integrableOn_const hfinite, ?_, hLim.congr' ?_⟩
  · filter_upwards [hEq, hInt] with n hE hi
    have hi' := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hK.measurableSet hD hrot.injOn (G n)).mp hi
    simp_rw [hJac, one_smul] at hi'
    have hi'' : IntegrableOn (fun u => phase * G n (rot u)) K volume := hi'.const_mul phase
    exact hi''.congr_fun (fun u hu => (hE hu).symm) hK.measurableSet
  · filter_upwards [hEq] with n hE
    change (∫ z in rot '' K, ‖G n z - ν‖ ∂volume) =
      ∫ z in K, ‖F n z - phase * ν‖ ∂volume
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet hD hrot.injOn
      (fun z => ‖G n z - ν‖)]
    apply setIntegral_congr_fun hK.measurableSet
    intro u hu
    dsimp only
    rw [hJac, one_smul, hE hu, ← mul_sub, norm_mul, hp, one_mul]

private theorem compact_norm_lt_one {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ disk 0 1) :
    ∃ B : ℝ, 0 ≤ B ∧ B < 1 ∧ ∀ u ∈ K, ‖u‖ ≤ B := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨0, le_rfl, zero_lt_one, by simp [h]⟩
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn h continuous_norm.continuousOn
  exact ⟨‖v‖, norm_nonneg _, mem_ball_zero_iff.mp (hsub hv), fun _ hu => hmax hu⟩

private theorem opposite_zoom_step (s : Data) {q step : ℕ → ℝ}
    {e : ℂ} (he : ‖e‖ = 1) (hqp : ∀ᶠ n in s.l, 0 < q n)
    (hsp : ∀ᶠ n in s.l, 0 < step n) (hs : Tendsto step s.l (𝓝 0))
    {j : ℕ → ℕ} {ξ : ℝ}
    (hstep : ∀ B η : ℝ, 0 ≤ B → 0 < η → ∀ᶠ n in s.l, ∀ u : ℂ, ‖u‖ ≤ B →
      let a := (q n : ℂ) * e
      let y := zoom (s.z₀ n) a u
      let out := zoomOut (s.z₀ n) a (s.M n (j n) y)
      y ∈ s.dom n (j n) ∧ ‖(out - u) / (step n : ℂ) - (ξ : ℂ)‖ < η)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ disk 0 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in s.l, RtOppDataSpec.ChartPowerNearTranslation s.f (j n) (disk 0 1)
      (s.Y n ∘ zoom (s.z₀ n) ((q n : ℂ) * e)) K ((step n * ξ : ℝ) : ℂ) (η * step n) := by
  obtain ⟨B, hB, hB₁, hnorm⟩ := compact_norm_lt_one hK hsub
  have hsm : ∀ᶠ n in s.l, step n * (η + |ξ|) < 1 - B :=
    (show Tendsto (fun n => step n * (η + |ξ|)) s.l (𝓝 0) by
      simpa using hs.mul tendsto_const_nhds).eventually_lt_const (sub_pos.mpr hB₁)
  filter_upwards [hqp, hsp, hsm, hstep B η hB hη] with n hqp hsp hsm ht
  refine ⟨hsub, fun u hu => ?_⟩
  obtain ⟨hdom, herr⟩ := ht u (hnorm u hu)
  let A := zoom (s.z₀ n) ((q n : ℂ) * e)
  let v := zoomOut (s.z₀ n) ((q n : ℂ) * e) (s.M n (j n) (A u))
  have hpow := zoom_power s he hqp hdom
  have hsc := Complex.ofReal_ne_zero.mpr hsp.ne'
  have hErr : ‖v - u - ((step n * ξ : ℝ) : ℂ)‖ < η * step n := by
    change ‖(v - u) / (step n : ℂ) - (ξ : ℂ)‖ < η at herr
    rw [show (v - u) / (step n : ℂ) - (ξ : ℂ) =
      (v - u - ((step n * ξ : ℝ) : ℂ)) / (step n : ℂ) by push_cast; field_simp [hsc],
      norm_div_real hsp.le] at herr
    exact (div_lt_iff₀ hsp).mp herr
  refine ⟨v, mem_ball_zero_iff.mpr ?_, hpow, hErr.le⟩
  have hnormstep : ‖((step n * ξ : ℝ) : ℂ)‖ = step n * |ξ| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hsp]
  have htri := norm_le_norm_add_norm_sub (u + ((step n * ξ : ℝ) : ℂ)) v
  rw [norm_sub_rev (u + _) v, ← sub_sub] at htri
  have htri' := norm_add_le u ((step n * ξ : ℝ) : ℂ)
  rw [hnormstep] at htri'
  rw [mul_add, mul_comm (step n) η] at hsm
  linarith [hnorm u hu]


private theorem dependent_opposite {A B : ℂ} (hA : ‖A‖ = 1)
    (hle₁ : ‖A + B‖ ≤ 1) (hle₂ : ‖A + B‖ ≤ ‖B‖)
    (h : ¬ RtTranslationsSpec.TranslationDirectionsIndependent A B) :
    ∃ lam : ℝ, B = (lam : ℂ) * A ∧ -2 ≤ lam ∧ lam ≤ -1/2 := by
  have ha : A ≠ 0 := fun he => by simp [he] at hA
  have hb : B ≠ 0 := by
    intro he
    norm_num [he, hA] at hle₂
  unfold RtTranslationsSpec.TranslationDirectionsIndependent at h
  rw [linearIndependent_fin2] at h
  push Not at h
  obtain ⟨c, hc⟩ := h hb
  change c • B = A at hc
  have hc₀ : c ≠ 0 := fun he => ha (by simp [← hc, he])
  let lam := c⁻¹
  have hlam : B = (lam : ℂ) * A := by
    change (c : ℂ) * B = A at hc
    rw [← hc, show (lam : ℂ) = (c : ℂ)⁻¹ by simp [lam], ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc₀), one_mul]
  have hnorm₁ : ‖A + B‖ = |1 + lam| := by
    rw [hlam, ← one_add_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, hA, mul_one]
  have hnorm₂ : ‖B‖ = |lam| := by
    rw [hlam, norm_mul, Complex.norm_real, Real.norm_eq_abs, hA, mul_one]
  rw [hnorm₁, abs_le] at hle₁
  rw [hnorm₁, hnorm₂] at hle₂
  have hlamn : lam ≤ 0 := by linarith [hle₁.2]
  rw [abs_of_nonpos hlamn, abs_le] at hle₂
  exact ⟨lam, hlam, by linarith [hle₁.1], by linarith [hle₂.2]⟩

private theorem opposed_at_larger_scale (s : Data) (hv : s.Valid) [s.l.NeBot]
    (hop : OpOppositeSpec.oppositeTranslationsImpossible_type)
    (μ : SphereCoefficient univ) (hμ : FieldsSpec.NormalizedJuliaField s.degree_ge s.f μ)
    {ν : ℂ} (hν : ‖ν‖ = 1)
    (hfield : ∀ q : ℕ → ℝ, (∀ᶠ n in s.l, 0 < q n) → Tendsto q s.l (𝓝 0) →
      CoefficientTendstoLocallyL1 s.l
        (fun n => zoom (s.z₀ n) (q n : ℂ) ⁻¹' disk s.center s.radius)
        (fun n => planeSphereBeltramiPull (s.Y n ∘ zoom (s.z₀ n) (q n : ℂ)) μ)
        univ (fun _ => ν))
    {R C A : ℝ} (hR : 0 < R) (hC : 0 < C) (hA : 0 < A)
    {k : ℕ → ℕ} {w : ℕ → ℂ} {u₁ u₂ : ℂ} {lam : ℝ} (hu₁ : ‖u₁‖ = 1)
    (hu₂ : u₂ = (lam : ℂ) * u₁) (hlam : lam < 0)
    (hk : ∀ᶠ n in s.l, 0 < k n ∧ k n < s.p n ∧ ‖w n‖ ≤ A * s.rho n)
    (hbr : ∀ᶠ n in s.l, ‖s.d n‖ ≤ ‖w n‖ ∧
      BranchAt s n (k n) (s.z₀ n) (w n) R C ∧
      BranchAt s n (s.p n - k n) (s.z₀ n + w n) (s.d n - w n) R C)
    (h₁ : Tendsto (fun n => w n / (‖w n‖ : ℂ)) s.l (𝓝 u₁))
    (h₂ : Tendsto (fun n => (s.d n - w n) / (‖w n‖ : ℂ)) s.l (𝓝 u₂)) : False := by
  let σ n := Real.sqrt (s.eps n)
  let δ n := Real.sqrt (σ n)
  let q n := ‖w n‖ / δ n
  have hδ : Tendsto δ s.l (𝓝 0) := by
    simpa [δ, σ, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (scale_limits s hv).1
  have hscales : ∀ᶠ n in s.l, 0 < q n ∧ 0 < δ n ∧ q n * δ n = ‖w n‖ ∧
      ‖w n‖ ≤ q n ∧ σ n / δ n = δ n ∧ 0 ≤ q n / δ n ∧ q n / δ n ≤ A * s.eps n := by
    have hδsmall := hδ.eventually_lt_const zero_lt_one
    filter_upwards [hv.1, hk, hbr, hδsmall] with n hn hkn hbr hsmall
    obtain ⟨he, _, _, hρ, _⟩ := scale_bounds hn
    have hs : 0 < σ n := Real.sqrt_pos.2 he
    have hd : 0 < δ n := Real.sqrt_pos.2 hs
    have hw : 0 < ‖w n‖ := hn.2.2.2.2.2.1.trans_le hbr.1
    have hsq : δ n * δ n = σ n := Real.mul_self_sqrt hs.le
    have hq : 0 < q n := div_pos hw hd
    have hmul : q n * δ n = ‖w n‖ := div_mul_cancel₀ _ hd.ne'
    refine ⟨hq, hd, hmul, ?_, ?_, (div_pos hq hd).le, ?_⟩
    · rw [← hmul]
      exact mul_le_of_le_one_right hq.le hsmall.le
    · exact (div_eq_iff hd.ne').2 hsq.symm
    · change ‖w n‖ / δ n / δ n ≤ A * s.eps n
      rw [div_div, hsq, div_le_iff₀ hs]
      exact hkn.2.2.trans (by
        calc
          A * s.rho n ≤ A * (s.eps n * σ n) :=
            mul_le_mul_of_nonneg_left hρ hA.le
          _ = _ := by ring)
  have hqp := hscales.mono fun _ h => h.1
  have hdp := hscales.mono fun _ h => h.2.1
  have hQt : Tendsto (fun n => q n / δ n) s.l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => A * s.eps n) s.l (𝓝 0) by
        simpa using tendsto_const_nhds.mul hv.2)
    · exact hscales.mono fun _ h => h.2.2.2.2.2.1
    · exact hscales.mono fun _ h => h.2.2.2.2.2.2
  have hq : Tendsto q s.l (𝓝 0) := by
    apply (show Tendsto (fun n => q n / δ n * δ n) s.l (𝓝 0) by simpa using hQt.mul hδ).congr'
    exact hdp.mono fun n hn => div_mul_cancel₀ _ hn.ne'
  have hst : Tendsto (fun n => Real.sqrt (s.eps n) / δ n) s.l (𝓝 0) :=
    hδ.congr' (hscales.mono fun _ h => h.2.2.2.2.1.symm)
  have hzoom₁ := zoom_branch s hR hC hu₁ hq hst hQt h₁
    (hscales.mp (hbr.mono fun _ hb h => ⟨h.1, h.2.1, h.2.2.1,
      by simpa using h.1.le, hb.2.1⟩))
  have hzoom₂ := zoom_branch s hR hC hu₁ hq hst hQt h₂
    (hscales.mp (hbr.mono fun _ hb h => ⟨h.1, h.2.1, h.2.2.1,
      by simpa only [add_sub_cancel_left] using h.2.2.2.1, hb.2.2⟩))
  have he : u₁ ≠ 0 := fun h => by simp [h] at hu₁
  have hunit : u₁ / u₁ = (1 : ℂ) := div_self he
  have hneg : u₂ / u₁ = (lam : ℂ) := by rw [hu₂, mul_div_cancel_right₀ _ he]
  simp only [hunit] at hzoom₁
  simp only [hneg] at hzoom₂
  let P n := s.Y n ∘ zoom (s.z₀ n) ((q n : ℂ) * u₁)
  let phase : UnitPhase := ⟨(star u₁ / u₁) * ν, by simp [hu₁, hν]⟩
  apply hop s.degree_ge s.f μ s.l (disk 0 1) P phase
    (fun n => s.p n - k n) k (fun n => δ n * (-lam)) δ
  refine ⟨inferInstance, hμ, ⟨0, 1, zero_lt_one, rfl⟩, ?_,
    rotated_field s hv μ hqp hu₁ (hfield q hqp hq), ?_, hδ, ?_⟩
  · filter_upwards [hv.1, hk, hqp, hdp, zoom_input s hq hqp hu₁ hv (B := 1) zero_le_one]
      with n hn hk hq hd hmap
    refine ⟨?_, by omega, hk.1, mul_pos hd (neg_pos.mpr hlam), hd⟩
    exact zoom_univalent isOpen_ball (mul_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne') he)
      hn.2.1 fun u hu => hn.2.2.1.2.1 (hmap u (mem_ball_zero_iff.mp hu).le)
  · simpa using hδ.mul (tendsto_const_nhds (x := -lam))
  · intro K hK hsub ε hε
    have hminus := opposite_zoom_step s hu₁ hqp hdp hδ (ξ := lam) hzoom₂ hK hsub
      (mul_pos hε (neg_pos.mpr hlam))
    have hplus := opposite_zoom_step s hu₁ hqp hdp hδ (ξ := 1) (by exact_mod_cast hzoom₁)
      hK hsub hε
    filter_upwards [hminus, hplus] with n hnminus hnplus
    exact ⟨by
      have hεeq : (ε * -lam) * δ n = ε * (δ n * -lam) := by ring
      rw [hεeq] at hnminus
      simpa [P, mul_neg] using hnminus, by simpa [P] using hnplus⟩


private theorem exclude_along_free (s : Data) (U : FreeUltrafilter)
    (hl : s.l = LimitSpec.freeFilter U) (hv : s.Valid)
    (hLat : LatIndependentSpec.limitingTranslationsDependent_type)
    (hOpp : OpOppositeSpec.oppositeTranslationsImpossible_type)
    (μ : SphereCoefficient univ) (hμ : FieldsSpec.NormalizedJuliaField s.degree_ge s.f μ)
    {ν : ℂ} (hν : ‖ν‖ = 1)
    (hfield : ∀ q : ℕ → ℝ, (∀ᶠ n in s.l, 0 < q n) → Tendsto q s.l (𝓝 0) →
      CoefficientTendstoLocallyL1 s.l
        (fun n => zoom (s.z₀ n) (q n : ℂ) ⁻¹' disk s.center s.radius)
        (fun n => planeSphereBeltramiPull (s.Y n ∘ zoom (s.z₀ n) (q n : ℂ)) μ)
        univ (fun _ => ν))
    {A : ℝ} (hA : 0 < A) {k : ℕ → ℕ} {w : ℕ → ℂ}
    (hk : ∀ᶠ n in s.l, 0 < k n ∧ k n < s.p n ∧ ‖w n‖ ≤ A * s.rho n ∧
      RatdefsSpec.ratIterate s.f (k n) (s.Y n (s.z₀ n)) = s.Y n (s.z₀ n + w n)) : False := by
  classical
  have : s.l.NeBot := by rw [hl]; exact U.val.neBot
  obtain ⟨R, hR, C, hC, hb⟩ := earlier_branches s hv hA hk
  let r n := ‖w n‖
  have hrp : ∀ᶠ n in s.l, 0 < r n := by
    filter_upwards [hv.1, hb] with n hn hb
    exact hn.2.2.2.2.2.1.trans_le hb.1
  have hr : Tendsto r s.l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => A * s.rho n) s.l (𝓝 0) by
        simpa using tendsto_const_nhds.mul (scale_limits s hv).2.1)
    · exact Eventually.of_forall fun n => norm_nonneg (w n)
    · exact hk.mono fun _ h => h.2.2.1
  have hcompact {v : ℕ → ℂ} {B : ℝ} (h : ∀ᶠ n in s.l, ‖v n‖ ≤ B) :
      ∃ V : ℂ, Tendsto v s.l (𝓝 V) := by
    have hvB : (U.val.map v).toFilter ≤ 𝓟 (closedBall 0 B) := by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      change ∀ᶠ n in LimitSpec.freeFilter U, v n ∈ closedBall 0 B
      rw [← hl]
      exact h.mono fun n hn => mem_closedBall_zero_iff.mpr hn
    obtain ⟨V, _, hV⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds _ hvB
    refine ⟨V, ?_⟩
    rw [hl]
    change map v U.val.toFilter ≤ 𝓝 V
    rwa [Ultrafilter.coe_map] at hV
  let v₁ n := w n / (r n : ℂ)
  let v₂ n := (s.d n - w n) / (r n : ℂ)
  have hv₁ : ∀ᶠ n in s.l, ‖v₁ n‖ = 1 :=
    hrp.mono fun n hn => by dsimp only [v₁]; rw [ norm_div_real hn.le]; exact div_self hn.ne'
  obtain ⟨u₁, h₁⟩ := hcompact (v := v₁) (B := 1) (hv₁.mono fun _ h => h.le)
  obtain ⟨u₂, h₂⟩ := hcompact (v := v₂) (B := 2) (by
    filter_upwards [hrp, hb] with n hn hb
    dsimp only [v₂]; rw [ norm_div_real hn.le, div_le_iff₀ hn, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add_left hb.1 _))
  have hu₁ : ‖u₁‖ = 1 :=
    tendsto_nhds_unique h₁.norm (tendsto_const_nhds.congr' (hv₁.mono fun _ h => h.symm))
  have hd : Tendsto (fun n => ‖s.d n‖ / r n) s.l (𝓝 ‖u₁ + u₂‖) := by
    apply (h₁.add h₂).norm.congr'
    filter_upwards [hrp] with n hn
    dsimp only [v₁, v₂]; rw [ ← add_div, show w n + (s.d n - w n) = s.d n by ring, norm_div_real hn.le]
  have hle₁ : ‖u₁ + u₂‖ ≤ 1 :=
    limit_le_of_eventually hd tendsto_const_nhds (by
      filter_upwards [hrp, hb] with n hn hb
      exact (div_le_one₀ hn).2 hb.1)
  have hrem := remaining_minimum s hv hR hC hr (hk.mono fun _ h => h.2.1)
    (hb.mono fun _ h => ⟨h.1, h.2.2⟩)
  have hErr : Tendsto (fun n => C * Real.sqrt (s.eps n) + C * r n) s.l (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (scale_limits s hv).1).add (tendsto_const_nhds.mul hr)
  have hle₂ : ‖u₁ + u₂‖ ≤ ‖u₂‖ := by
    apply limit_le_of_eventually hd (g := fun n => ‖v₂ n‖ + (C * Real.sqrt (s.eps n) + C * r n))
      (by simpa using h₂.norm.add hErr)
    filter_upwards [hrp, hrem] with n hn hrem
    dsimp only [v₂]; rw [ norm_div_real hn.le]
    exact hrem
  let good n := s.ValidAt n ∧ 0 < r n ∧ 0 < k n ∧ k n < s.p n
  have hg : ∀ᶠ n in s.l, good n := by
    filter_upwards [hv.1, hrp, hk] with n hv hr hk
    exact ⟨hv, hr, hk.1, hk.2.1⟩
  let posTime (j : ℕ → ℕ) n := if good n then j n else 1
  let j₂ n := s.p n - k n
  have ht (j : ℕ → ℕ) : ∀ᶠ n in s.l, posTime j n = j n :=
    hg.mono fun n hn => ite_eq_left hn
  have hsq : Tendsto (fun n => Real.sqrt (s.eps n) / (1 : ℝ)) s.l (𝓝 0) := by
    simpa using (scale_limits s hv).1
  have hrq : Tendsto (fun n => r n / (1 : ℝ)) s.l (𝓝 0) := by simpa using hr
  have hb₁ : ∀ᶠ n in s.l, 0 < r n ∧ (0 : ℝ) < 1 ∧ r n * 1 = r n ∧
      ‖s.z₀ n - s.z₀ n‖ ≤ r n ∧ BranchAt s n (k n) (s.z₀ n) (w n) R C := by
    filter_upwards [hrp, hb] with n hn hb
    exact ⟨hn, zero_lt_one, mul_one _, by simpa using hn.le, hb.2.1⟩
  have hb₂ : ∀ᶠ n in s.l, 0 < r n ∧ (0 : ℝ) < 1 ∧ r n * 1 = r n ∧
      ‖s.z₀ n + w n - s.z₀ n‖ ≤ r n ∧
        BranchAt s n (j₂ n) (s.z₀ n + w n) (s.d n - w n) R C := by
    filter_upwards [hrp, hb] with n hn hb
    exact ⟨hn, zero_lt_one, mul_one _, by simp [r, add_sub_cancel_left], hb.2.2⟩
  have z₁ := zoom_branch s hR hC (e := 1) (by simp) hr hsq hrq h₁ hb₁
  have z₂ := zoom_branch s hR hC (e := 1) (by simp) hr hsq hrq h₂ hb₂
  simp only [Complex.ofReal_one, mul_one, div_one] at z₁ z₂
  have htrans : RtTranslationsSpec.TwoTranslationLimits s.l s.degree_ge s.f μ
      (enlargedDisk s r good) (enlargedChart s r good) (posTime k) (posTime j₂) u₁ u₂ ν := by
    refine ⟨hμ, ?_, enlarged_translation s hr hg hrp (ht k) hv.1 z₁,
      enlarged_translation s hr hg hrp (ht j₂) hv.1 z₂, ?_, ?_⟩
    · intro n
      by_cases h : good n
      · obtain ⟨hv, hr, hkp, hk⟩ := (show s.ValidAt n ∧ 0 < r n ∧ 0 < k n ∧ k n < s.p n from h)
        have hrad := radial_chart s hv hr (e := 1) (by simp)
        have hj₂ : 0 < j₂ n := Nat.sub_pos_of_lt hk
        exact ⟨by simpa [enlargedDisk, h] using div_pos (half_pos s.radius_pos) hr,
          by simpa [enlargedDisk, enlargedChart, h] using hrad,
          by simpa [posTime, h] using hkp, by simpa [posTime, h] using hj₂⟩
      · simpa [enlargedDisk, enlargedChart, posTime, h] using univalent_finite_disk
    · intro h
      simp [h] at hν
    · apply zoom_field_change ?_ ?_ (hfield r hrp hr)
      · intro K hK _
        obtain ⟨B, _, hB⟩ := hK.isBounded.exists_pos_norm_le
        filter_upwards [enlarged_disks_exhaust s hr hg hrp B] with n hn u hu
        exact mem_ball_zero_iff.mpr ((hB u hu).trans_lt hn)
      · filter_upwards [hg] with n hn
        simp [enlargedChart, hn]
  have hdep := hLat U (by simpa only [← hl] using htrans)
  obtain ⟨lam, hlam, _, hneg⟩ := dependent_opposite hu₁ hle₁ hle₂ hdep
  exact opposed_at_larger_scale s hv hOpp μ hμ hν hfield hR hC hA hu₁ hlam
    (hneg.trans_lt (by norm_num)) (hk.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) hb h₁ h₂

theorem noEarlierIdentityReturn_conditional
    (hLat : LatIndependentSpec.limitingTranslationsDependent_type)
    (hOpp : OpOppositeSpec.oppositeTranslationsImpossible_type) :
    RtEarlierSpec.noEarlierIdentityReturn_type := by
  classical
  intro s μ ω tol zlim hNe hl hv hμ hmem hω hunit hz htol hgood A hA
  by_contra hfail
  let bad n := ∃ k w, 0 < k ∧ k < s.p n ∧ ‖w‖ ≤ A * s.rho n ∧
    RatdefsSpec.ratIterate s.f k (s.Y n (s.z₀ n)) = s.Y n (s.z₀ n + w)
  have hfreq : ∃ᶠ n in s.l, bad n := by
    intro h
    apply hfail
    filter_upwards [h] with n hn k w hk hk' hw he
    exact hn ⟨k, w, hk, hk', hw, he⟩
  let l' := s.l ⊓ 𝓟 {n | bad n}
  have : l'.NeBot := frequently_iff_neBot.mp hfreq
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le l'
  have huL : u.toFilter ≤ s.l := hu.trans inf_le_left
  let U : FreeUltrafilter := ⟨u, huL.trans hl⟩
  let t : Data := {s with l := LimitSpec.freeFilter U}
  have hbad : ∀ᶠ n in t.l, bad n := (le_principal_iff.mp (hu.trans inf_le_right))
  have hw : ∀ n, ∃ k w, bad n →
      0 < k ∧ k < t.p n ∧ ‖w‖ ≤ A * t.rho n ∧
        RatdefsSpec.ratIterate t.f k (t.Y n (t.z₀ n)) = t.Y n (t.z₀ n + w) := by
    intro n
    by_cases hn : bad n
    · obtain ⟨k, w, hk⟩ := hn
      exact ⟨k, w, fun _ => hk⟩
    · exact ⟨0, 0, fun h => (hn h).elim⟩
  choose k w hw using hw
  have hvalid : t.Valid := ⟨huL hv.1, hv.2.mono_left huL⟩
  have hg : ∀ᶠ n in t.l, PlaneSphereUnivalentOn (disk t.center t.radius) (t.Y n) ∧
      IsIdentityReturnCenter t.f μ (t.Y n) ω (tol n) t.center t.radius (t.z₀ n) ∧
      IntegrableOn (planeSphereBeltramiPull (t.Y n) μ) (disk t.center t.radius) planeArea := by
    filter_upwards [hvalid.1, huL hgood] with n hn hg
    exact ⟨⟨⟨isOpen_ball, fun _ hz => hn.2.1.1.2 _ (hn.2.2.1.2.1 (ball_subset_closedBall hz))⟩,
      hn.2.1.2.mono (ball_subset_closedBall.trans hn.2.2.1.2.1)⟩, hg⟩
  obtain ⟨hν, hzoom⟩ := identityReturnGoodZoom t.f μ t.l t.Y ω t.z₀ tol
    t.center t.radius zlim t.radius_pos hmem hω hunit (hz.mono_left huL) (htol.mono_left huL) hg
  exact exclude_along_free t U rfl hvalid hLat hOpp μ hμ hν hzoom hA
    (hbad.mono fun n hn => hw n hn)

end YeChenII

theorem _root_.«YeChenII».«noEarlierIdentityReturn» : _root_.«YeChenII».«RtEarlierSpec».«noEarlierIdentityReturn_type» :=
  @_root_.«YeChenII».«noEarlierIdentityReturn_conditional» (@_root_.«YeChenII».«limitingTranslationsDependent») (@_root_.«YeChenII».«oppositeTranslationsImpossible»)
