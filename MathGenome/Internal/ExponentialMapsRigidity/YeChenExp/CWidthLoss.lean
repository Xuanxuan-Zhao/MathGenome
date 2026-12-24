import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthLoss
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLoss
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace YeChenExp

open Specs.YeChenExp.CWidthLoss

private theorem B_bounds {t : ℝ} (ht : 0 ≤ t) : 0 < B t ∧ B t ≤ 1 := by
  change 0 < (if t = 0 then 1 else t / Real.sinh t) ∧
    (if t = 0 then 1 else t / Real.sinh t) ≤ 1
  by_cases h : t = 0
  · simp [h]
  · rw [ite_eq_right h]
    have hp := lt_of_le_of_ne ht (Ne.symm h)
    have hs := Real.sinh_pos_iff.mpr hp
    exact ⟨div_pos hp hs, (div_le_one hs).mpr (Real.self_le_sinh_iff.mpr ht)⟩

private theorem green_toReal_pos {U : Set ℂ} {z : ℂ}
    (hU : D12Complex.IsDomain U) (hs : IsSimplyConnected U) (hproper : U ≠ univ)
    (hzero : 0 ∈ U) (hz : z ∈ U) (hne : z ≠ 0) :
    0 < (green U 0 z).toReal := by
  have hR := isRiemannComponent_of_domain hU.2.1 hs hproper hzero
  have hzc : z ∈ connectedComponentIn U (0 : ℂ) := by
    rwa [hU.2.2.connectedComponentIn hzero]
  let p := normalizedRiemannPair U 0
  have hp := normalized_riemann_pair hR
  have hunit : p.2 z ∈ unitDisk := hp.2.1.2.2.2.1 hzc
  have hlt : ‖p.2 z‖ < 1 := by
    change p.2 z ∈ Metric.ball (0 : ℂ) 1 at hunit
    simpa only [Metric.mem_ball, dist_zero_right] using hunit
  have hn : p.2 z ≠ 0 := by
    intro h
    have hinv : p.1 (p.2 z) = z := hp.2.1.2.2.2.2.2 hzc
    rw [h, hp.2.2.1] at hinv
    exact hne hinv.symm
  have hlog : 0 < -Real.log ‖p.2 z‖ :=
    neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hn) hlt)
  change 0 < (Specs.YeChenExp.Geometry.green U 0 z).toReal
  simp only [Specs.YeChenExp.Geometry.green, ite_eq_right (not_not_intro hzero),
    ite_eq_right hne, ite_eq_left (And.intro hR hzc)]
  change 0 < (ENNReal.ofReal (-Real.log ‖p.2 z‖)).toReal
  rwa [ENNReal.toReal_ofReal hlog.le]

private theorem width_eq_prod (relative : Bool) (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ) :
    (if relative then relativeWidth c Γ x q m else additiveWidth c Γ x q m) i =
    (if relative then (lagHeight c Γ x q m 0).toReal else lagRadius c Γ x q m 0) *
    ∏ j ∈ Finset.Ico (if relative then 1 else 0) i, B (lagHeight c Γ x q m j).toReal := by
  cases relative <;> simp [relativeWidth, additiveWidth, Nat.Ico_zero_eq_range]

theorem width_steps : width_steps_type := by
  intro relative c Γ x q m hΓ hadm hrelative
  let first : ℕ := if relative then 1 else 0
  let W := if relative then relativeWidth c Γ x q m else additiveWidth c Γ x q m
  let base := if relative then (lagHeight c Γ x q m 0).toReal else lagRadius c Γ x q m 0
  let b := fun i => B (lagHeight c Γ x q m i).toReal
  have hbase : 0 < base := by
    have hd := hadm 0 (Nat.zero_le q)
    obtain ⟨hU, hs, hp⟩ := puzzlePiece_domain hΓ hd
    have hy : lagPoint c x q 0 ∈ lagPiece c Γ x q m 0 := mem_connectedComponentIn hd
    cases relative
    · exact conformalRadius_pos (isRiemannComponent_of_domain hU.2.1 hs hp hy)
    · obtain ⟨hzero, hne⟩ := hrelative rfl
      exact green_toReal_pos hU hs hp hzero hy hne
  have hb (i : ℕ) : 0 < b i ∧ b i ≤ 1 := B_bounds ENNReal.toReal_nonneg
  have hW (i : ℕ) : W i = base * ∏ j ∈ Finset.Ico first i, b j := by
    exact width_eq_prod relative c Γ x q m i
  have hpos (i : ℕ) : 0 < W i := by
    rw [hW]
    exact mul_pos hbase (Finset.prod_pos fun j _ => (hb j).1)
  have hstep (i : ℕ) (hi : first ≤ i) : W (i + 1) = W i * b i := by
    rw [hW (i + 1), hW i, Finset.prod_Ico_succ_top hi, mul_assoc]
  change (∀ i, first ≤ i → i ≤ q → 0 < W i) ∧
    (∀ i j, first ≤ i → i ≤ j → j ≤ q → W j ≤ W i) ∧
    (∀ i, first ≤ i → i < q → W (i + 1) / W i = b i)
  refine ⟨fun i _ _ => hpos i, ?_, fun i hi _ => ?_⟩
  · intro i j hi hij hjq
    clear hjq
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      rw [hstep j (hi.trans hij)]
      exact (mul_le_of_le_one_right (hpos j).le (hb j).2).trans ih
  · rw [hstep i hi, mul_comm, mul_div_cancel_right₀ _ (hpos i).ne']

theorem width_log_ratio : width_log_ratio_type := by
  intro relative c Γ x q m a l hΓ hadm hrelative ha hal hl
  let W := if relative then relativeWidth c Γ x q m else additiveWidth c Γ x q m
  let first : ℕ := if relative then 1 else 0
  let b := fun i => B (lagHeight c Γ x q m i).toReal
  let base := if relative then (lagHeight c Γ x q m 0).toReal else lagRadius c Γ x q m 0
  have hW (i : ℕ) : W i = base * ∏ j ∈ Finset.Ico first i, b j := by
    exact width_eq_prod relative c Γ x q m i
  have hfa : first ≤ a := by
    cases relative
    · exact Nat.zero_le _
    · exact ha
  have hprod : W (l + 1) = W a * ∏ i ∈ Finset.Icc a l, b i := by
    rw [hW (l + 1), hW a, mul_assoc, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.prod_Ico_consecutive b hfa (by omega)]
  have hWa : 0 < W a := (width_steps relative c Γ x q m hΓ hadm hrelative).1 a hfa (by omega)
  have hb : ∀ i ∈ Finset.Icc a l, b i ≠ 0 :=
    fun _ _ => (B_bounds ENNReal.toReal_nonneg).1.ne'
  have hne := Finset.prod_ne_zero_iff.mpr hb
  change Real.log (W a / W (l + 1)) = ∑ i ∈ Finset.Icc a l, -Real.log (b i)
  rw [hprod, Real.log_div hWa.ne' (mul_ne_zero hWa.ne' hne),
    Real.log_mul hWa.ne' hne, Real.log_prod hb, Finset.sum_neg_distrib]
  ring

theorem width_log_ratio_quadratic : width_log_ratio_quadratic_type := by
  intro M hM
  obtain ⟨k, K, hk, hK, hquad⟩ := H_quadratic_on M hM
  refine ⟨k, K, hk, hK, ?_⟩
  intro relative c Γ x q m a l hΓ hadm hrelative ha hal hl hbound
  dsimp only
  rw [width_log_ratio relative c Γ x q m a l hΓ hadm hrelative ha hal hl]
  simp only [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i hi => (hquad _ ⟨ENNReal.toReal_nonneg, hbound i hi⟩).1,
    Finset.sum_le_sum fun i hi => (hquad _ ⟨ENNReal.toReal_nonneg, hbound i hi⟩).2⟩

theorem width_halving_energy : width_halving_energy_type := by
  intro F relative c Γ x q m a l hvalid u W hsmall hratio
  let I := fun n => Finset.Icc (a n) (l n)
  let E := fun n => ∑ i ∈ I n, u n i ^ 2
  let L := fun n => Real.log (W n (a n) / W n (l n + 1))
  have hL : Tendsto L F (𝓝 (Real.log 2)) :=
    (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hratio
  have hsum : ∀ᶠ n in F, L n = ∑ i ∈ I n, H (u n i) := by
    filter_upwards [hvalid] with n ⟨hΓ, hadm, hrelative, ha, hal, hl⟩
    exact width_log_ratio relative (c n) (Γ n) (x n) (q n) (m n) (a n) (l n)
      hΓ hadm hrelative ha hal hl
  obtain ⟨k, _, hk, _, hquad⟩ := H_quadratic_on 1 zero_le_one
  let D := (Real.log 2 + 1) / k
  have hD : 0 < D := div_pos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) hk
  have hLbound : ∀ᶠ n in F, L n < Real.log 2 + 1 :=
    hL.eventually (gt_mem_nhds (by linarith : Real.log 2 < Real.log 2 + 1))
  have hEbound : ∀ᶠ n in F, E n ≤ D := by
    filter_upwards [hsum, hsmall 1 zero_lt_one, hLbound] with n hequ hheight hupper
    apply (le_div_iff₀ hk).mpr
    rw [mul_comm]
    simp only [E, Finset.mul_sum]
    exact (Finset.sum_le_sum fun i hi =>
      (hquad (u n i) ⟨ENNReal.toReal_nonneg, hheight i hi⟩).1).trans (hequ ▸ hupper.le)
  obtain ⟨C, δ, hC, hδ, htaylor⟩ := loss_taylor_uniform
  have herror : Tendsto (fun n => L n - E n / 6) F (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := min δ (min 1 (ε / (2 * C * D)))
    have hd : 0 < d := lt_min hδ (lt_min zero_lt_one (div_pos hε (by positivity)))
    have hdδ : d ≤ δ := min_le_left _ _
    have hd1 : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hdε : d ≤ ε / (2 * C * D) := (min_le_right _ _).trans (min_le_right _ _)
    filter_upwards [hsum, hsmall d hd, hEbound] with n hEq hn hEn
    rw [Real.dist_eq, sub_zero]
    calc
      |L n - E n / 6| = |∑ i ∈ I n, (H (u n i) - u n i ^ 2 / 6)| := by
        rw [hEq, Finset.sum_sub_distrib]
        simp only [E, Finset.sum_div]
      _ ≤ ∑ i ∈ I n, |H (u n i) - u n i ^ 2 / 6| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I n, (C * d) * u n i ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have ht : 0 ≤ u n i := ENNReal.toReal_nonneg
        have hti : u n i ≤ d := hn i hi
        have hsq : u n i ^ 2 ≤ d := by
          simpa only [pow_two, mul_one] using
            mul_le_mul hti (hti.trans hd1) ht hd.le
        calc
          |H (u n i) - u n i ^ 2 / 6| ≤ C * u n i ^ 4 :=
            (htaylor _ (by rw [abs_of_nonneg ht]; exact hti.trans hdδ)).1
          _ = (C * u n i ^ 2) * u n i ^ 2 := by ring
          _ ≤ (C * d) * u n i ^ 2 := by gcongr
      _ = C * d * E n := by simp only [E, Finset.mul_sum]
      _ ≤ C * d * D := mul_le_mul_of_nonneg_left hEn (by positivity)
      _ < ε := by
        have hle := (le_div_iff₀ (show 0 < 2 * C * D by positivity)).mp hdε
        linarith only [show d * (2 * C * D) = 2 * (C * d * D) by ring, hle, hε]
  have hlim : Tendsto (fun n => 6 * (L n - (L n - E n / 6))) F
      (𝓝 (6 * Real.log 2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (6 : ℝ))).mul (hL.sub herror)
  convert hlim using 1
  funext n
  ring

end YeChenExp
