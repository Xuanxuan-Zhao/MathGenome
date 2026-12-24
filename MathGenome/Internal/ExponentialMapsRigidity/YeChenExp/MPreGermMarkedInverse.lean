import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MPreGermMarkedInverse
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MShiftMultiplier
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSmallCharts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MVanishingData
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MShiftMultiplier
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSmallCharts
noncomputable section

open Filter Function Metric Set D12Complex
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.CInverse (IsLagInverse)
open Specs.YeChenExp.MPreGermMarkedInverse (vanishing_width_marked_inverse_type)
open Specs.YeChenExp.MShiftMultiplier (vanishing_width_shift_multiplier_type)
open Specs.YeChenExp.MSmallCharts (small_relative_charts_type)
open Specs.YeChenExp.MVanishingData (RelativeOrbitHistory)

open private relative_from_logarithmic from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
open private univalent_deriv_ne from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe

private theorem moving_deriv_ratio {l : Filter ℕ} (g : ℕ → ℂ → ℂ) (z : ℕ → ℂ)
    (R : ℝ) (hR : 0 < R) (hg : ∀ᶠ n in l, Specs.YeChenExp.Base.UnivalentOn (ball 0 R) (g n))
    (hz : Tendsto z l (𝓝 0)) :
    Tendsto (fun n => deriv (g n) (z n) / deriv (g n) 0) l (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := koebe_halfDiskQuotients
  have hb := hz.eventually (closedBall_mem_nhds 0 (half_pos hR))
  have hu : Tendsto (fun n => C * (‖z n‖ / R)) l (𝓝 0) := by
    simpa using (hz.norm.div_const R).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [hg, hb] with n hn hzn
  simpa using (hC (g n) 0 R hR hn 0 (mem_closedBall_self (half_pos hR).le) (z n) hzn).1

private theorem half_disk_value_bound (C R B : ℝ) (hC : 0 < C)
    {g : ℂ → ℂ} (hg0 : g 0 = 0) (hg' : ‖deriv g 0‖ ≤ B)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) (1 / 2 * R),
      z ≠ 0 → ‖(g z - g 0) / (z - 0)‖ ≤ C * ‖deriv g 0‖)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (1 / 2 * R)) :
    ‖g z‖ ≤ (C * B) * ‖z‖ := by
  by_cases hzero : z = 0
  · simp [hzero, hg0]
  · have he := hbound z hz hzero
    rw [hg0, sub_zero, sub_zero, norm_div] at he
    calc
      ‖g z‖ ≤ (C * ‖deriv g 0‖) * ‖z‖ :=
        (div_le_iff₀ (norm_pos_iff.mpr hzero)).mp he
      _ ≤ (C * B) * ‖z‖ := by gcongr

private theorem moving_univalent_value {l : Filter ℕ} (g : ℕ → ℂ → ℂ) (z : ℕ → ℂ)
    (R B : ℝ) (hR : 0 < R)
    (hg : ∀ᶠ n in l, Specs.YeChenExp.Base.UnivalentOn (ball 0 R) (g n) ∧
      g n 0 = 0 ∧ ‖deriv (g n) 0‖ ≤ B)
    (hz : Tendsto z l (𝓝 0)) : Tendsto (fun n => g n (z n)) l (𝓝 0) := by
  obtain ⟨_, C, _, hC, hbound⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  have hhalf : 0 ≤ 1 / 2 * R := by positivity
  have hb := hz.eventually (closedBall_mem_nhds 0 (show 0 < 1 / 2 * R by positivity))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun n => (C * B) * ‖z n‖) l (𝓝 0) := by
    simpa using hz.norm.const_mul (C * B)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hg, hb] with n hn hzn
  exact half_disk_value_bound C R B hC hn.2.1 hn.2.2
    (fun w hw hne => ((hbound (g n) 0 R hR hn.1 0
      (mem_closedBall_self hhalf) w hw).2 hne.symm).2) hzn

private theorem lag_iterate_mark (c x : ℂ) (q j i : ℕ) (hi : i ≤ j) (hj : j ≤ q) :
    (f c)^[i] (lagPoint c x q j) = lagPoint c x q (j - i) := by
  change (Specs.YeChenExp.Exp.f c)^[i] ((Specs.YeChenExp.Exp.f c)^[q - j] x) =
    (Specs.YeChenExp.Exp.f c)^[q - (j - i)] x
  rw [← iterate_add_apply, show i + (q - j) = q - (j - i) by omega]

private theorem derivative_commutation (c : ℂ) (T t : ℕ) (y : ℂ) :
    deriv ((Specs.YeChenExp.Exp.f c)^[T]) ((Specs.YeChenExp.Exp.f c)^[t] y) *
        deriv ((Specs.YeChenExp.Exp.f c)^[t]) y =
      deriv ((Specs.YeChenExp.Exp.f c)^[t]) ((Specs.YeChenExp.Exp.f c)^[T] y) *
        deriv ((Specs.YeChenExp.Exp.f c)^[T]) y := by
  have hD (i : ℕ) (z : ℂ) : DifferentiableAt ℂ ((Specs.YeChenExp.Exp.f c)^[i]) z :=
    (hasDerivAt_iterate c i z).differentiableAt
  rw [← deriv_comp y (hD T _) (hD t y), ← deriv_comp y (hD t _) (hD T y),
    ← iterate_add, ← iterate_add, Nat.add_comm T t]

private def UniformRelativeCharts (c : ℂ) (Γ : Set ℂ) (U : Specs.YeChenExp.Limits.FreeUltrafilter)
    (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) : Prop :=
  ∃ R S d B : ℝ, 0 < R ∧ 0 < S ∧ 0 < d ∧ 0 < B ∧
    ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U,
      lagPoint c (x n) (q n) 0 ∈ centralPiece c Γ m ∧ PuzzleAdmissible c Γ (x n) (q n) m ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ q n →
        let W := relativeWidth c Γ (x n) (q n) m i
        (∃ g, IsLagInverse c (lagPiece c Γ (x n) (q n) m i) i (lagPoint c (x n) (q n) i)
          (logarithmicTerminal (lagPoint c (x n) (q n) 0)) (d * W) g) ∧
        ∀ χ ψ, IsLagRiemannPair c Γ (x n) (q n) m i χ ψ →
          let L := relativeLagMap c (x n) (q n) i χ
          Specs.YeChenExp.Base.UnivalentOn (ball 0 R) L ∧
          (W ≤ 1 → ‖deriv L 0‖ ≤ B ∧
            Specs.YeChenExp.Base.UnivalentOn (ball 0 S) ((f c)^[i] ∘ χ))

private theorem rescaled_inverse_branch {c y₀ y₁ k : ℂ} {i : ℕ} {V : Set ℂ}
    {R ρ : ℝ} {g : ℂ → ℂ} (hk : k ≠ 0) (hy : y₀ ≠ 0)
    (_hR : 0 < R) (hsub : ρ ≤ R * ‖y₀ / k‖)
    (hg : IsLagInverse c V i y₁ (relativeTerminal y₀) R g) :
    ∃ J : ℂ → ℂ,
      Specs.YeChenExp.Base.UnivalentOn (ball (y₀ / k) ρ) J ∧
      RightInvOn J (fun z => (f c)^[i] (k * z) / k) (ball (y₀ / k) ρ) ∧
      J (y₀ / k) = y₁ / k := by
  let A := fun z : ℂ => (z - y₀ / k) / (y₀ / k)
  have hA0 : A (y₀ / k) = 0 := by simp [A]
  have hm : MapsTo A (ball (y₀ / k) ρ) (ball 0 R) := by
    intro z hz
    rw [mem_ball, dist_zero_right, show A z = _ by rfl, norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr (div_ne_zero hy hk))).mpr
      ((by simpa only [dist_eq_norm] using mem_ball.mp hz : ‖z - y₀ / k‖ < ρ).trans_le hsub)
  refine ⟨fun z => g (A z) / k, ⟨⟨isOpen_ball, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro z hz
    have hAd : DifferentiableAt ℂ A z :=
      (differentiableAt_id.sub_const _).div_const _
    exact ((hg.2.2.1.1.2 _ (hm hz)).comp z hAd).div_const _
  · intro z hz v hv he
    have h := hg.2.2.1.2 (hm hz) (hm hv) ((div_left_inj' hk).mp he)
    dsimp [A] at h
    exact sub_left_inj.mp ((div_left_inj' (div_ne_zero hy hk)).mp h)
  · intro z hz
    change (f c)^[i] (k * (g (A z) / k)) / k = z
    have he : (f c)^[i] (g (A z)) = y₀ * (1 + A z) := hg.2.2.2.2 (hm hz)
    rw [mul_comm k, div_mul_cancel₀ _ hk, he]
    dsimp [A]
    field_simp
    ring
  · change g (A (y₀ / k)) / k = y₁ / k
    rw [hA0, hg.2.1]

private theorem transfer_shift_multiplier {F : Filter ℕ} {c : ℂ}
    (T t : ℕ → ℕ) (ys yt yT : ℕ → ℂ)
    (hc : c ≠ 0)
    (hmarks : ∀ᶠ n in F,
      (f c)^[t n] (ys n) = yT n ∧ (f c)^[T n] (ys n) = yt n)
    (hratio : Tendsto (fun n => deriv ((f c)^[t n]) (ys n) /
      deriv ((f c)^[t n]) (yt n)) F (𝓝 1))
    (hshift : Tendsto (fun n => deriv ((f c)^[T n]) (ys n)) F (𝓝 1)) :
    Tendsto (fun n => deriv ((f c)^[T n]) (yT n)) F (𝓝 1) := by
  have hlim := hshift.div hratio (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hmarks] with n hn
  have h := derivative_commutation c (T n) (t n) (ys n)
  change deriv ((f c)^[T n]) ((f c)^[t n] (ys n)) * deriv ((f c)^[t n]) (ys n) =
    deriv ((f c)^[t n]) ((f c)^[T n] (ys n)) * deriv ((f c)^[T n]) (ys n) at h
  rw [hn.1, hn.2] at h
  have hd (z : ℂ) := (iterate_conformal hc (t n)).2 z (mem_univ z)
  change deriv ((f c)^[T n]) (ys n) /
    (deriv ((f c)^[t n]) (ys n) / deriv ((f c)^[t n]) (yt n)) = _
  rw [div_div_eq_mul_div, mul_comm]
  exact (div_eq_iff (hd (ys n))).mpr h.symm

private theorem derivative_ratio_in_chart {F : Filter ℕ} {c : ℂ}
    (t : ℕ → ℕ) (χ : ℕ → ℂ → ℂ) (z : ℕ → ℂ) (R S : ℝ)
    (hR : 0 < R) (hS : 0 < S) (hz : Tendsto z F (𝓝 0))
    (hc : c ≠ 0)
    (hchart : ∀ᶠ n in F, Specs.YeChenExp.Base.UnivalentOn (ball 0 R) (χ n) ∧
      Specs.YeChenExp.Base.UnivalentOn (ball 0 S) ((f c)^[t n] ∘ χ n)) :
    Tendsto (fun n => deriv ((f c)^[t n]) (χ n (z n)) /
      deriv ((f c)^[t n]) (χ n 0)) F (𝓝 1) := by
  have hχ := moving_deriv_ratio χ z R hR (hchart.mono fun _ h => h.1) hz
  have hcomp := moving_deriv_ratio (fun n => (f c)^[t n] ∘ χ n) z S hS
    (hchart.mono fun _ h => h.2) hz
  have hlim := hcomp.div hχ (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hchart, hz.eventually (ball_mem_nhds 0 hR)] with n hn hzn
  have hz0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hd (w : ℂ) := (hasDerivAt_iterate c (t n) w).differentiableAt
  have hne (w : ℂ) (hw : w ∈ ball 0 R) :
      deriv (χ n) w ≠ 0 :=
    univalent_deriv_ne hR hn.1 hw
  have hf (w : ℂ) := (iterate_conformal hc (t n)).2 w (mem_univ w)
  change (deriv ((f c)^[t n] ∘ χ n) (z n) / deriv ((f c)^[t n] ∘ χ n) 0) /
    (deriv (χ n) (z n) / deriv (χ n) 0) = _
  rw [deriv_comp (z n) (hd _) (hn.1.1.2 _ hzn), deriv_comp 0 (hd _) (hn.1.1.2 _ hz0)]
  field_simp [hne _ hzn, hne _ hz0, hf (χ n 0)]

private theorem uniform_relative_charts_of_small_charts
    (smallCharts : Specs.YeChenExp.MSmallCharts.small_relative_charts_type) :
    ∀ c μ Γ U r m x q ζ, RelativeOrbitHistory c μ Γ U r x q ζ →
      UniformRelativeCharts c Γ U m x q := by
  intro c μ Γ U r m x q ζ h
  obtain ⟨_, a, b, M, R, S, d, _, _, _, hR, hS, _, hd, hlocal, herror⟩ :=
    smallCharts c μ Γ U r m x q ζ h
  refine ⟨R, S, d, 4, hR, hS, hd, by norm_num, ?_⟩
  filter_upwards [hlocal, herror 1 zero_lt_one] with n hn herr
  refine ⟨hn.1, hn.2.1, ?_⟩
  intro i hi hiq
  obtain ⟨hinv, hchart⟩ := hn.2.2.2 i hi hiq
  refine ⟨hinv, ?_⟩
  intro χ ψ hχ
  obtain ⟨_, hu, hf⟩ := hchart χ ψ hχ
  refine ⟨hu, fun hw => ⟨?_, hf hw⟩⟩
  have hder := (abs_le.mp (herr i hi hiq χ ψ hχ)).2
  rw [one_mul] at hder
  change ‖deriv (relativeLagMap c (x n) (q n) i χ) 0‖ / 2 -
    relativeWidth c Γ (x n) (q n) m i ≤ relativeWidth c Γ (x n) (q n) m i at hder
  linarith only [hder, hw]

private theorem marked_inverse_of_relative_charts
    (shift : vanishing_width_shift_multiplier_type)
    (charts : ∀ c μ Γ U r m x q ζ, RelativeOrbitHistory c μ Γ U r x q ζ →
      UniformRelativeCharts c Γ U m x q) :
    vanishing_width_marked_inverse_type := by
  intro c μ Γ U r m x q ζ h
  let F := Specs.YeChenExp.Limits.freeFilter U
  let y := fun n => lagPoint c (x n) (q n)
  let W := fun n => relativeWidth c Γ (x n) (q n) m
  have hΓ : PuzzleBoundary c Γ := h.1.2.1
  have hr : ∀ n, 0 < r n := h.1.2.2.1.1
  have hζ : ζ ≠ 0 := h.1.2.2.2.1
  have haLim : Tendsto (fun n => y n 0 / (r n : ℂ)) F (𝓝 ζ) := h.1.2.2.2.2.2.1
  have hr0 (n : ℕ) : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr n).ne'
  obtain ⟨ε, w, C, _, hw, _, a, b, T, l, hlast, s, e, hthird, _, hst, _, χs, ψs,
    χ, ψ, K, _, hpair, _, _, _, _, hI, _, hshift⟩ := shift c μ Γ U r m x q ζ h
  obtain ⟨R, S, d, B, hR, hS, hd, _, hcharts⟩ := charts c μ Γ U r m x q ζ h.1
  let t := fun n => s n - T n
  let z := fun n => ψ n (y n (s n))
  let L := fun n => relativeLagMap c (x n) (q n) (t n) (χ n)
  have hunit : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hz : Tendsto z F (𝓝 0) := by
    have hlim := (hI.2.2 isCompact_singleton (singleton_subset_iff.mpr hunit)).2.tendsto_at
      (mem_singleton (0 : ℂ))
    change Tendsto (fun n => ψ n (χs n 0)) F (𝓝 0) at hlim
    exact hlim.congr' (hpair.mono fun n hn => hn.2.2.2.2.2.2.1)
  have hlags : ∀ᶠ n in F,
      1 ≤ T n ∧ T n < q n ∧ w ≤ W n (T n) ∧
      1 ≤ a n ∧ a n ≤ t n ∧ t n ≤ s n ∧ s n < q n ∧ T n + t n = s n := by
    filter_upwards [hthird.1, hst] with n hn hs
    rcases hn with ⟨ha, hal, hlh, hhb, hbq, hT, haT, haW, hwT, hWT, _⟩
    exact ⟨hT, by omega, hwT.trans hWT, ha, by dsimp [t]; omega,
      Nat.sub_le _ _, by omega, by dsimp [t]; omega⟩
  have hW : ∀ᶠ n in F, W n (t n) ≤ 1 := by
    filter_upwards [hlags, hthird.1, hcharts] with n hn ht hc
    have hyz : y n 0 ≠ 0 := by
      exact iterate_ne_zero hΓ.1 (by omega : 0 < q n - 0) (x n)
    have hpiece : lagPiece c Γ (x n) (q n) m 0 = centralPiece c Γ m := by
      exact (connectedComponentIn_eq hc.1).symm
    have hcenter : (0 : ℂ) ∈ lagPiece c Γ (x n) (q n) m 0 := by
      rw [hpiece]
      exact mem_connectedComponentIn (centralOrbitAvoids_of_recurs c Γ hΓ h.1.1.2 m)
    exact ((width_steps true c Γ (x n) (q n) m hΓ hc.2.1
      (fun _ => ⟨hcenter, hyz⟩)).2.1 (a n) (t n) hn.2.2.2.1 hn.2.2.2.2.1
        (by omega : t n ≤ q n)).trans ht.2.2.2.2.2.2.2.1
  have hmarks : ∀ᶠ n in F, (f c)^[t n] (y n (s n)) = y n (T n) ∧
      (f c)^[T n] (y n (s n)) = y n (t n) ∧ (f c)^[t n] (y n (t n)) = y n 0 := by
    filter_upwards [hlags] with n hn
    rcases hn with ⟨_, _, _, _, _, hts, hsq, he⟩
    refine ⟨?_, lag_iterate_mark c (x n) (q n) (s n) (T n) (by omega) hsq.le, ?_⟩
    · simpa only [show s n - t n = T n by omega] using
        lag_iterate_mark c (x n) (q n) (s n) (t n) hts hsq.le
    · simpa using lag_iterate_mark c (x n) (q n) (t n) (t n) le_rfl (by omega)
  have hχz : ∀ᶠ n in F, χ n (z n) = y n (s n) ∧ χ n 0 = y n (t n) := by
    filter_upwards [hpair, hst] with n hp hs
    have heq : puzzlePiece c Γ (m + t n) (y n (s n)) =
        lagPiece c Γ (x n) (q n) m (t n) := hs.2.2.2.2.2.2.2
    have hmem : y n (s n) ∈ lagPiece c Γ (x n) (q n) m (t n) := by
      rw [← heq]
      exact mem_connectedComponentIn (by
        have hnonempty : (lagPiece c Γ (x n) (q n) m (t n)).Nonempty :=
          ⟨χ n 0, hp.2.1.1.2.2.1 hunit⟩
        rw [← heq] at hnonempty
        exact connectedComponentIn_nonempty_iff.mp hnonempty)
    exact ⟨hp.2.1.1.2.2.2.2.2 hmem, hp.2.1.2⟩
  have hlocal : ∀ᶠ n in F,
      Specs.YeChenExp.Base.UnivalentOn (ball 0 R) (L n) ∧
      L n 0 = 0 ∧ ‖deriv (L n) 0‖ ≤ B ∧
      Specs.YeChenExp.Base.UnivalentOn (ball 0 S) ((f c)^[t n] ∘ χ n) := by
    filter_upwards [hlags, hW, hcharts, hpair] with n hn hwt hh hp
    have ht : 1 ≤ t n := hn.2.2.2.1.trans hn.2.2.2.2.1
    have htq : t n ≤ q n := by omega
    obtain ⟨hL, hft⟩ := (hh.2.2 (t n) ht htq).2 (χ n) (ψ n) hp.2.1
    refine ⟨hL, ?_, hft hwt⟩
    change (f c)^[t n - 1] (χ n 0) - y n 1 = 0
    have hχ0 : χ n 0 = y n (t n) := hp.2.1.2
    rw [hχ0, lag_iterate_mark c (x n) (q n) (t n) (t n - 1) (by omega) htq,
      show t n - (t n - 1) = 1 by omega, sub_self]
  have hLlim := moving_univalent_value L z R B hR
    (hlocal.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩) hz
  have hyT : Tendsto (fun n => y n (T n) / (r n : ℂ)) F (𝓝 ζ) := by
    have hexp := (Complex.continuous_exp.continuousAt (x := (0 : ℂ))).tendsto.comp hLlim
    simp only [Complex.exp_zero] at hexp
    have hlim := haLim.mul hexp
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hlags, hmarks, hpair, hχz] with n hn hm hp hzχ
    have ht : 1 ≤ t n := hn.2.2.2.1.trans hn.2.2.2.2.1
    have he := relativeLagMap_exp ht (by omega : t n ≤ q n) hp.2.1 (z n)
    change (f c)^[t n] (χ n (z n)) = y n 0 * Complex.exp (L n (z n)) at he
    rw [hzχ.1, hm.1] at he
    change y n 0 / (r n : ℂ) * Complex.exp (L n (z n)) = y n (T n) / (r n : ℂ)
    rw [he]
    ring
  have hratio : Tendsto (fun n => deriv ((f c)^[t n]) (y n (s n)) /
      deriv ((f c)^[t n]) (y n (t n))) F (𝓝 1) := by
    apply (derivative_ratio_in_chart t χ z 1 S zero_lt_one hS hz hΓ.1 ?_).congr'
    · exact hχz.mono (fun n hn => by dsimp only; rw [hn.1, hn.2])
    · filter_upwards [hpair, hlocal] with n hp hl
      exact ⟨⟨hp.2.1.1.1, hp.2.1.1.2.2.2.2.1.injOn⟩, hl.2.2.2⟩
  have hder := transfer_shift_multiplier T t (fun n => y n (s n)) (fun n => y n (t n))
    (fun n => y n (T n)) hΓ.1 (hmarks.mono fun _ hn => ⟨hn.1, hn.2.1⟩) hratio hshift
  let D := min (d / 2) (1 / 2)
  have hD : 0 < D := lt_min (half_pos hd) (by norm_num)
  let R₀ := D * min 1 w
  have hR₀ : 0 < R₀ := mul_pos hD (lt_min zero_lt_one hw)
  let ρ := R₀ * (‖ζ‖ / 2)
  have hρ : 0 < ρ := mul_pos hR₀ (half_pos (norm_pos_iff.mpr hζ))
  have hBranch : ∀ᶠ n in F, ∃ J : ℂ → ℂ,
      Specs.YeChenExp.Base.UnivalentOn (ball (y n 0 / (r n : ℂ)) ρ) J ∧
      RightInvOn J (Specs.YeChenExp.Scales.rescaledIterate c r T n)
        (ball (y n 0 / (r n : ℂ)) ρ) ∧
      J (y n 0 / (r n : ℂ)) = y n (T n) / (r n : ℂ) := by
    filter_upwards [hlags, hcharts, haLim.norm.eventually_const_lt
      (half_lt_self (norm_pos_iff.mpr hζ))] with n hn hc hnorm
    have hTq := hn.2.1.le
    obtain ⟨g, hg⟩ := (hc.2.2 (T n) hn.1 hTq).1
    have hWp : 0 < W n (T n) := hw.trans_le hn.2.2.1
    have hsmall : ball (0 : ℂ) (2 * D * W n (T n)) ⊆ ball 0 (d * W n (T n)) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right (by
        have hh : D ≤ d / 2 := min_le_left _ _
        linarith) hWp.le)
    obtain ⟨_, hg0, hgu, hgm, hge⟩ := hg
    have hg' : IsLagInverse c (lagPiece c Γ (x n) (q n) m (T n)) (T n)
        (y n (T n)) (logarithmicTerminal (y n 0)) (2 * D * W n (T n)) g :=
      ⟨by positivity, hg0, ⟨⟨isOpen_ball, fun _ hz => hgu.1.2 _ (hsmall hz)⟩,
        hgu.2.mono hsmall⟩, hgm.mono hsmall subset_rfl, hge.mono hsmall⟩
    have hrel := (relative_from_logarithmic hD (min_le_right _ _) hWp hg').1
    have hradius : R₀ ≤ D * min 1 (W n (T n)) :=
      mul_le_mul_of_nonneg_left (min_le_min_left 1 hn.2.2.1) hD.le
    have hsub : ρ ≤ (D * min 1 (W n (T n))) * ‖y n 0 / (r n : ℂ)‖ :=
      mul_le_mul hradius hnorm.le (by positivity) (hR₀.le.trans hradius)
    exact rescaled_inverse_branch (hr0 n)
      (iterate_ne_zero hΓ.1 (by omega : 0 < q n - 0) (x n))
      (mul_pos hD (lt_min zero_lt_one hWp)) hsub hrel
  classical
  let Branch := fun n (J : ℂ → ℂ) =>
    Specs.YeChenExp.Base.UnivalentOn (ball (y n 0 / (r n : ℂ)) ρ) J ∧
    RightInvOn J (Specs.YeChenExp.Scales.rescaledIterate c r T n)
      (ball (y n 0 / (r n : ℂ)) ρ) ∧ J (y n 0 / (r n : ℂ)) = y n (T n) / (r n : ℂ)
  let J := fun n => if hn : ∃ J, Branch n J then Classical.choose hn else id
  have hJ : ∀ᶠ n in F, Branch n (J n) := hBranch.mono fun n hn => by
    change ∃ J, Branch n J at hn
    simpa only [J, dite_eq_left hn] using Classical.choose_spec hn
  have hdiff (n : ℕ) :
      Differentiable ℂ (Specs.YeChenExp.Scales.rescaledIterate c r T n) := fun z =>
    ((hasDerivAt_iterate c (T n) ((r n : ℂ) * z)).differentiableAt.comp z
      (differentiableAt_id.const_mul (r n : ℂ))).div_const _
  have hscaled : Tendsto (fun n => deriv (Specs.YeChenExp.Scales.rescaledIterate c r T n)
      (y n (T n) / (r n : ℂ))) F (𝓝 1) := hder.congr fun n => by
    rw [show Specs.YeChenExp.Scales.rescaledIterate c r T n = rescaledIterate c r T n by rfl,
      deriv_rescaledIterate c r T n _ (hr n).ne', mul_comm, div_mul_cancel₀ _ (hr0 n)]
  exact ⟨T, w, ρ, J, hw, hρ, hlags.mono (fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩),
    haLim, hyT, hscaled, hJ.mono fun n hn => ⟨hdiff n, hn⟩⟩

/-- Transfer the shift multiplier and construct an inverse on a disk of uniform radius. -/
theorem vanishing_width_marked_inverse_conditional
    (shift : vanishing_width_shift_multiplier_type)
    (smallCharts : small_relative_charts_type) :
    vanishing_width_marked_inverse_type :=
  marked_inverse_of_relative_charts shift (uniform_relative_charts_of_small_charts smallCharts)

end YeChenExp

theorem _root_.«YeChenExp».«vanishing_width_marked_inverse» : _root_.«Specs».«YeChenExp».«MPreGermMarkedInverse».«vanishing_width_marked_inverse_type» :=
  @_root_.«YeChenExp».«vanishing_width_marked_inverse_conditional» (@_root_.«YeChenExp».«vanishing_width_shift_multiplier») (@_root_.«YeChenExp».«small_relative_charts»)
