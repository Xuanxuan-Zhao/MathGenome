import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MOverlap
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAffineTimes
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function Set Metric
open scoped Topology

namespace YeChenExp.MOverlap

open Specs.YeChenExp.MCompactSetup
open MCompactSetup (tau_tauInv tauInv_tau normalizedConverges_iff_closedBall mem_affineTimes_iff)
open MAffineTimes (affine_zero affine_add affine_neg compose_orbit reverse_orbit
  no_contracting_limit affine_translation)
open private signed_zero phi_differentiableAt near_domain orbitDomain_open normalized_holomorphic
  normalized_zero holomorphicConverges from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAffineTimes
open private univalent_deriv_ne from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe

variable {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}

private theorem mem_intermediate {t j : ℤ} :
    t ∈ intermediateTimes j ↔ (0 ≤ t ∧ t ≤ j) ∨ (j ≤ t ∧ t ≤ 0) := by
  change min 0 j ≤ t ∧ t ≤ max 0 j ↔ _
  omega

private theorem affine_nat_mul (d : CompactData c μ) (s : Rescaling ultra)
    {P : ℕ → ℤ} {a b : ℂ} (h : HasAffineLimit d s P a b) (m : ℕ) :
    ∃ A B, HasAffineLimit d s (fun n => (m : ℤ) * P n) A B := by
  induction m with
  | zero => exact ⟨1, 0, by simpa using affine_zero d s⟩
  | succ m ih =>
    obtain ⟨A, B, hAB⟩ := ih
    refine ⟨a * A, a * B + b, ?_⟩
    simpa only [Nat.cast_succ, add_mul, one_mul] using
      affine_add d s _ P A B a b hAB h

private theorem bounded_steps (d : CompactData c μ) (s : Rescaling ultra)
    {P : ℕ → ℤ} {a b : ℂ} (hp : ∀ᶠ n in freeFilter ultra, 0 < P n)
    (hP : HasAffineLimit d s P a b) (C R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ n in freeFilter ultra, ∀ t : ℤ, |(t : ℝ)| ≤ C * (P n : ℝ) →
      closedBall 0 R ⊆ orbitDomain d s n t ∧
      ∀ k ∈ intermediateTimes t, ∀ z ∈ closedBall 0 R,
        infDist (phi d s n k z) d.K < ε := by
  obtain ⟨m, hm⟩ := exists_nat_ge C
  obtain ⟨A, B, hAB⟩ := affine_nat_mul d s hP m
  have hneg := affine_neg d s _ A B hAB
  filter_upwards [hp, near_domain hAB.2.1 R hR, near_domain hneg.2.1 R hR,
    hAB.2.1 R hR ε hε, hneg.2.1 R hR ε hε] with n hn hd hd' he he' t ht
  have hc : |(t : ℝ)| ≤ (m : ℝ) * (P n : ℝ) :=
    ht.trans (mul_le_mul_of_nonneg_right hm (by exact_mod_cast hn.le))
  have hb : -((m : ℤ) * P n) ≤ t ∧ t ≤ (m : ℤ) * P n := by
    obtain ⟨hl, hu⟩ := abs_le.mp hc
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have hk (k : ℤ) (hkt : k ∈ intermediateTimes t) :
      k ∈ intermediateTimes ((m : ℤ) * P n) ∨
      k ∈ intermediateTimes (-((m : ℤ) * P n)) := by
    simp only [mem_intermediate] at hkt ⊢
    omega
  exact ⟨fun z hz k hkt => (hk k hkt).elim (hd hz k) (hd' hz k),
    fun k hkt z hz => (hk k hkt).elim (fun h => he k h z hz) (fun h => he' k h z hz)⟩

private theorem phi_univalent (d : CompactData c μ) (s : Rescaling ultra)
    (n : ℕ) (t : ℤ) {R : ℝ} (h : ball 0 R ⊆ orbitDomain d s n t) :
    YeChenExp.UnivalentOn (ball 0 R) (phi d s n t) := by
  refine ⟨⟨isOpen_ball, fun z hz => phi_differentiableAt d s n t z (h hz) t
    (mem_intermediate.mpr (by omega))⟩, ?_⟩
  intro z hz w hw he
  have inv (v : ℂ) (hv : v ∈ orbitDomain d s n t) :
      phi d s n (-t) (normalizedReturn d s n t v) = tau d.x s n v := by
    simpa only [add_neg_cancel, phi, comp_apply, signed_zero] using
      (reverse_orbit d s n t v hv).2 (-t) (mem_intermediate.mpr (by omega))
  have he' : normalizedReturn d s n t z = normalizedReturn d s n t w :=
    congrArg (tauInv d.x s n) he
  have hτ := (inv z (h hz)).symm.trans ((congrArg (phi d s n (-t)) he').trans (inv w (h hw)))
  simpa only [tauInv_tau] using congrArg (tauInv d.x s n) hτ

theorem bounded_charts : Specs.YeChenExp.MOverlap.bounded_charts_type := by
  intro c μ ultra d s P a b hp hP C R ε hR hε
  obtain ⟨L, hL, hquot⟩ := koebe_halfDiskQuotients
  let S := 2 * R + L * R * (R + 1) / ε + 1
  have hS : 0 < S := by dsimp [S]; positivity
  have hRS : R ≤ S / 2 := by
    have : 0 ≤ L * R * (R + 1) / ε := by positivity
    dsimp [S]
    linarith
  have hsmall : L * (R / S) * (R + 1) < ε := by
    have hh : L * R * (R + 1) < ε * S := by
      dsimp [S]
      have hcancel : ε * (L * R * (R + 1) / ε) = L * R * (R + 1) := by
        field_simp
      rw [mul_add ε, mul_add ε, hcancel, mul_one]
      nlinarith
    calc
      L * (R / S) * (R + 1) = (L * R * (R + 1)) / S := by ring
      _ < ε := (div_lt_iff₀ hS).mpr hh
  filter_upwards [bounded_steps d s hp hP C S ε hS hε] with n hn t ht
  obtain ⟨hd, hnear⟩ := hn t ht
  have hs : closedBall (0 : ℂ) R ⊆ closedBall 0 (S / 2) :=
    closedBall_subset_closedBall hRS
  have hsub : closedBall (0 : ℂ) R ⊆ closedBall 0 S :=
    hs.trans (closedBall_subset_closedBall (by linarith))
  let F := phi d s n t
  have hu : UnivalentOn (ball 0 S) F := phi_univalent d s n t
    ((ball_subset_closedBall).trans hd)
  have hf := univalent_deriv_ne hS hu (mem_ball_self hS)
  refine ⟨hsub.trans hd, fun k hk z hz => hnear k hk z (hsub hz), hf, ?_⟩
  intro z hz
  change ‖(F z - F 0) / deriv F 0 - z‖ < ε ∧ ‖deriv F z / deriv F 0 - 1‖ < ε
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  obtain ⟨hder, hval⟩ := hquot F 0 S hS hu 0
    (mem_closedBall_self (by positivity)) z (hs hz)
  simp only [sub_zero] at hder hval
  have hbound : L * (‖z‖ / S) ≤ L * (R / S) := by gcongr
  have hmass : 0 ≤ L * (R / S) := by positivity
  refine ⟨?_, hder.trans_lt (hbound.trans_lt (by nlinarith))⟩
  by_cases hz0 : z = 0
  · simpa [hz0] using hε
  have heq : (F z - F 0) / deriv F 0 - z =
      ((F z - F 0) / z / deriv F 0 - 1) * z := by field_simp
  rw [heq, norm_mul]
  calc
    _ ≤ (L * (R / S)) * R := mul_le_mul
      ((hval (Ne.symm hz0)).trans hbound) hzR (norm_nonneg _) hmass
    _ < ε := by nlinarith


private theorem overlap_cancel (d : CompactData c μ) (s : Rescaling ultra)
    {n : ℕ} {t u : ℤ} {z w : ℂ}
    (hz : z ∈ orbitDomain d s n t) (hw : w ∈ orbitDomain d s n u)
    (h : phi d s n t z = phi d s n u w) :
    z ∈ orbitDomain d s n (t - u) ∧ normalizedReturn d s n (t - u) z = w := by
  have he : normalizedReturn d s n t z = normalizedReturn d s n u w :=
    congrArg (tauInv d.x s n) h
  have hr := reverse_orbit d s n u w hw
  obtain ⟨hd, hv⟩ := compose_orbit d s n t (-u) z hz (he.symm ▸ hr.1)
  refine ⟨by simpa only [sub_eq_add_neg] using hd, ?_⟩
  rw [sub_eq_add_neg, hv, he]
  have hrev := hr.2 (-u) (mem_intermediate.mpr (by omega))
  rw [add_neg_cancel] at hrev
  change tauInv d.x s n (phi d s n (-u) (normalizedReturn d s n u w)) = w
  rw [hrev]
  exact normalized_zero d s n w

private theorem return_deriv (d : CompactData c μ) (s : Rescaling ultra)
    (n : ℕ) (t : ℤ) (z : ℂ) (hz : z ∈ orbitDomain d s n t) :
    deriv (normalizedReturn d s n t) z = deriv (phi d s n t) z / s.eta n := by
  have hf := (phi_differentiableAt d s n t z hz t (mem_intermediate.mpr (by omega))).hasDerivAt
  exact ((hf.sub_const d.x).div_const (s.eta n)).deriv

private theorem bounded_returns (d : CompactData c μ) (s : Rescaling ultra)
    {P : ℕ → ℤ} {a b : ℂ} (hp : ∀ᶠ n in freeFilter ultra, 0 < P n)
    (hP : HasAffineLimit d s P a b) (C R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ n in freeFilter ultra, ∀ t : ℤ, |(t : ℝ)| ≤ C * (P n : ℝ) →
      closedBall 0 R ⊆ orbitDomain d s n t ∧
      deriv (normalizedReturn d s n t) 0 ≠ 0 ∧
      ∀ z ∈ closedBall 0 R,
        ‖(normalizedReturn d s n t z - normalizedReturn d s n t 0) /
            deriv (normalizedReturn d s n t) 0 - z‖ < ε ∧
        ‖deriv (normalizedReturn d s n t) z /
            deriv (normalizedReturn d s n t) 0 - 1‖ < ε := by
  filter_upwards [bounded_charts d s P a b hp hP C R ε hR hε] with n hn t ht
  obtain ⟨hd, _, hf, he⟩ := hn t ht
  have hzero := return_deriv d s n t 0 (hd (mem_closedBall_self hR.le))
  refine ⟨hd, by rw [hzero]; exact div_ne_zero hf (s.eta_ne_zero n), ?_⟩
  intro z hz
  obtain ⟨hv, hder⟩ := he z hz
  rw [hzero, return_deriv d s n t z (hd hz)]
  constructor
  · convert hv using 2
    simp only [normalizedReturn, comp_apply, tauInv, ← sub_div]
    field_simp [s.eta_ne_zero n, hf]
    ring
  · rwa [div_div_div_cancel_right₀ (s.eta_ne_zero n)]

private theorem inverse_deriv_mul (d : CompactData c μ) (s : Rescaling ultra)
    {n : ℕ} {j : ℤ} {z w : ℂ} (hz : z ∈ orbitDomain d s n j)
    (hw : w ∈ orbitDomain d s n (-j)) (he : normalizedReturn d s n j z = w) :
    deriv (normalizedReturn d s n (-j)) w * deriv (normalizedReturn d s n j) z = 1 := by
  let F := normalizedReturn d s n j
  let G := normalizedReturn d s n (-j)
  have hf := (normalized_holomorphic d s n j).2 z hz
  have hg : DifferentiableAt ℂ G (F z) := by
    rw [show F z = w from he]
    exact (normalized_holomorphic d s n (-j)).2 w hw
  have hd := (hg.hasDerivAt.comp z hf.hasDerivAt)
  change HasDerivAt (G ∘ F) (deriv G (F z) * deriv F z) z at hd
  rw [show F z = w from he] at hd
  have hl : ∀ᶠ v in 𝓝 z, (G ∘ F) v = id v := by
    filter_upwards [(orbitDomain_open d s n j).mem_nhds hz] with v hv
    have hr := reverse_orbit d s n j v hv
    have h := hr.2 (-j) (mem_intermediate.mpr (by omega))
    change tauInv d.x s n (phi d s n (-j) (F v)) = v
    rw [show F v = normalizedReturn d s n j v from rfl, h, add_neg_cancel]
    exact normalized_zero d s n v
  exact ((hasDerivAt_id z).congr_of_eventuallyEq hl).unique hd |>.symm

private theorem bounded_ultralimit (v : ℕ → ℂ) {R : ℝ}
    (hv : ∀ᶠ n in freeFilter ultra, ‖v n‖ ≤ R) :
    ∃ a : ℂ, Tendsto v (freeFilter ultra) (𝓝 a) := by
  have hmem : closedBall (0 : ℂ) R ∈ ultra.1.map v :=
    show ∀ᶠ n in freeFilter ultra, v n ∈ closedBall (0 : ℂ) R from
      hv.mono fun _ h => mem_closedBall_zero_iff.mpr h
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds' _ hmem
  exact ⟨a, ha⟩

private theorem near_of_bounded_times (d : CompactData c μ) (s : Rescaling ultra)
    {P j : ℕ → ℤ} {a b : ℂ} (hp : ∀ᶠ n in freeFilter ultra, 0 < P n)
    (hP : HasAffineLimit d s P a b) (C : ℝ)
    (hj : ∀ᶠ n in freeFilter ultra, |(j n : ℝ)| ≤ C * (P n : ℝ)) :
    IntermediateNear d s j := by
  intro R hR ε hε
  filter_upwards [bounded_steps d s hp hP C R ε hR hε, hj] with n hn h
  exact (hn _ h).2

/-- If the derivative at a bounded overlap mark is bounded, the associated
time has a nonconstant affine limit. -/
private theorem affine_of_bounded_deriv (d : CompactData c μ) (s : Rescaling ultra)
    {P j : ℕ → ℤ} {a b : ℂ} (hp : ∀ᶠ n in freeFilter ultra, 0 < P n)
    (hP : HasAffineLimit d s P a b) (C R : ℝ) (hR : 0 < R)
    (hj : ∀ᶠ n in freeFilter ultra, |(j n : ℝ)| ≤ C * (P n : ℝ))
    (z w : ℕ → ℂ)
    (hm : ∀ᶠ n in freeFilter ultra,
      z n ∈ closedBall 0 R ∧ w n ∈ closedBall 0 R ∧ normalizedReturn d s n (j n) (z n) = w n)
    (hd : ∀ᶠ n in freeFilter ultra, ‖deriv (normalizedReturn d s n (j n)) (z n)‖ ≤ 1) :
    ∃ A B, HasAffineLimit d s j A B := by
  let F := fun n => normalizedReturn d s n (j n)
  let D := fun n => deriv (F n) 0
  let B := fun n => F n 0
  have hb : ∀ᶠ n in freeFilter ultra, ‖D n‖ ≤ 2 ∧ ‖B n‖ ≤ R + 2 * (R + 1) := by
    filter_upwards [bounded_returns d s hp hP C R (1/2) hR (by norm_num), hj, hm, hd]
      with n hn hjn ⟨hz, hw, heq⟩ hdn
    obtain ⟨_, hD, hshape⟩ := hn _ hjn
    obtain ⟨hv, hder⟩ := hshape _ hz
    change D n ≠ 0 at hD
    change ‖deriv (F n) (z n) / D n - 1‖ < 1/2 at hder
    have hlow : (1 : ℝ) / 2 ≤ ‖deriv (F n) (z n) / D n‖ := by
      have hh := norm_le_insert' (1 : ℂ) (deriv (F n) (z n) / D n)
      rw [norm_one, norm_sub_rev] at hh
      linarith
    rw [norm_div] at hlow
    have hDD : ‖D n‖ ≤ 2 := by
      have hl := (le_div_iff₀ (norm_pos_iff.mpr hD)).mp hlow
      change ‖deriv (F n) (z n)‖ ≤ 1 at hdn
      linarith
    refine ⟨hDD, ?_⟩
    change ‖(F n (z n) - B n) / D n - z n‖ < 1/2 at hv
    have hq : ‖(F n (z n) - B n) / D n‖ ≤ R + 1 := by
      have hh := norm_le_insert' ((F n (z n) - B n) / D n) (z n)
      linarith [mem_closedBall_zero_iff.mp hz]
    rw [norm_div] at hq
    have hh := (div_le_iff₀ (norm_pos_iff.mpr hD)).mp hq
    have hdist : ‖F n (z n) - B n‖ ≤ 2 * (R + 1) := by
      apply hh.trans
      rw [mul_comm 2]
      gcongr
    have hval := norm_le_insert' (B n) (F n (z n))
    rw [norm_sub_rev, show F n (z n) = w n from heq] at hval
    rw [show F n (z n) = w n from heq] at hdist
    linarith [mem_closedBall_zero_iff.mp hw]
  obtain ⟨A, hA⟩ := bounded_ultralimit D (hb.mono fun _ h => h.1)
  obtain ⟨B₀, hB⟩ := bounded_ultralimit B (hb.mono fun _ h => h.2)
  have hconv : NormalizedConverges d s j (fun v => A * v + B₀) := by
    apply (normalizedConverges_iff_closedBall ..).mpr
    intro S hS
    have hnear := near_of_bounded_times d s hp hP C hj
    refine ⟨near_domain hnear S hS, tendstoUniformlyOn_iff.mpr ?_⟩
    intro ε hε
    have hε₁ : 0 < ε / (4 * (S + 1)) := by positivity
    have hε₂ : 0 < ε / 4 := by positivity
    filter_upwards [bounded_returns d s hp hP C S (ε / 4) hS hε₂, hj, hb,
      (Metric.tendsto_nhds.mp hA) _ hε₁, (Metric.tendsto_nhds.mp hB) _ hε₂]
      with n hn hjn hbn han hbon v hv
    obtain ⟨_, hDn, hshape⟩ := hn _ hjn
    have hshape' : ‖(F n v - B n) / D n - v‖ < ε / 4 := (hshape v hv).1
    change D n ≠ 0 at hDn
    change dist (A * v + B₀) (F n v) < ε
    rw [dist_comm, dist_eq_norm]
    have he : F n v - (A * v + B₀) =
        D n * ((F n v - B n) / D n - v) + (D n - A) * v + (B n - B₀) := by
      field_simp
      ring
    rw [he]
    have h1 : ‖D n * ((F n v - B n) / D n - v)‖ < ε / 2 := by
      rw [norm_mul]
      calc
        _ ≤ 2 * ‖(F n v - B n) / D n - v‖ :=
          mul_le_mul_of_nonneg_right hbn.1 (norm_nonneg _)
        _ < ε / 2 := by linarith
    have h2 : ‖(D n - A) * v‖ < ε / 4 := by
      rw [dist_eq_norm] at han
      rw [norm_mul]
      have hvr := mem_closedBall_zero_iff.mp hv
      calc
        _ ≤ ‖D n - A‖ * (S + 1) := by gcongr; linarith
        _ < ε / 4 := by
          have hh := (lt_div_iff₀ (show 0 < 4 * (S + 1) by positivity)).mp han
          nlinarith
    have h3 := norm_add_le
      (D n * ((F n v - B n) / D n - v) + (D n - A) * v) (B n - B₀)
    have h4 := norm_add_le (D n * ((F n v - B n) / D n - v)) ((D n - A) * v)
    rw [dist_eq_norm] at hbon
    linarith
  refine ⟨A, B₀, ?_, near_of_bounded_times d s hp hP C hj, hconv⟩
  by_cases hzero : ∀ᶠ n in freeFilter ultra, j n = 0
  · have hh : D =ᶠ[freeFilter ultra] fun _ => (1 : ℂ) := hzero.mono fun n hn => by
      have hfun : normalizedReturn d s n 0 = id := funext (normalized_zero d s n)
      simp only [D, F, hn, hfun, deriv_id]
    have hconst : Tendsto D (freeFilter ultra) (𝓝 (1 : ℂ)) :=
      tendsto_const_nhds.congr' hh.symm
    let : (freeFilter ultra).NeBot := ultra.1.neBot
    exact (tendsto_nhds_unique hA hconst).trans_ne one_ne_zero
  · have hnz : ∀ᶠ n in freeFilter ultra, j n ≠ 0 :=
      (Ultrafilter.eventually_not (f := ultra.1)).mpr hzero
    have hs := no_contracting_limit d s j A B₀ hnz hconv
    intro hh
    norm_num [hh] at hs


private theorem overlap_limit (d : CompactData c μ) (s : Rescaling ultra)
    {P : ℕ → ℤ} {a b : ℂ} (hp : ∀ᶠ n in freeFilter ultra, 0 < P n)
    (hP : HasAffineLimit d s P a b) (t u : ℕ → ℤ) (z w : ℕ → ℂ)
    (C R : ℝ)
    (hh : ∀ᶠ n in freeFilter ultra,
      |(t n : ℝ)| ≤ C * (P n : ℝ) ∧ |(u n : ℝ)| ≤ C * (P n : ℝ) ∧
      z n ∈ closedBall 0 R ∧ w n ∈ closedBall 0 R ∧
      phi d s n (t n) (z n) = phi d s n (u n) (w n)) :
    (∃ A B, HasAffineLimit d s (fun n => t n - u n) A B) ∧
      ∀ᶠ n in freeFilter ultra, normalizedReturn d s n (t n - u n) (z n) = w n := by
  let S := max 1 R
  have hS : 0 < S := zero_lt_one.trans_le (le_max_left ..)
  let j := fun n => t n - u n
  have hj : ∀ᶠ n in freeFilter ultra, |(j n : ℝ)| ≤ (2 * C) * (P n : ℝ) := by
    filter_upwards [hh] with n hn
    simp only [j, Int.cast_sub]
    calc
      _ ≤ |(t n : ℝ)| + |(u n : ℝ)| := abs_sub _ _
      _ ≤ (2 * C) * (P n : ℝ) := by linarith [hn.1, hn.2.1]
  have hj' : ∀ᶠ n in freeFilter ultra, |((-j n : ℤ) : ℝ)| ≤ (2 * C) * (P n : ℝ) := by
    simpa only [Int.cast_neg, abs_neg] using hj
  have hm : ∀ᶠ n in freeFilter ultra,
      z n ∈ closedBall 0 S ∧ w n ∈ closedBall 0 S ∧
      z n ∈ orbitDomain d s n (j n) ∧ w n ∈ orbitDomain d s n (-j n) ∧
      normalizedReturn d s n (j n) (z n) = w n ∧
      normalizedReturn d s n (-j n) (w n) = z n := by
    filter_upwards [bounded_steps d s hp hP C S 1 hS zero_lt_one, hh] with n hn h
    obtain ⟨ht, hu, hz, hw, he⟩ := h
    have hz' := closedBall_subset_closedBall (le_max_right 1 R) hz
    have hw' := closedBall_subset_closedBall (le_max_right 1 R) hw
    have hzt := (hn _ ht).1 hz'
    have hwu := (hn _ hu).1 hw'
    have hf := overlap_cancel d s hzt hwu he
    have hg := overlap_cancel d s hwu hzt he.symm
    have hneg : -j n = u n - t n := by dsimp [j]; omega
    exact ⟨hz', hw', hf.1, hneg ▸ hg.1, hf.2, hneg ▸ hg.2⟩
  have hevent : ∀ᶠ n in freeFilter ultra,
      ‖deriv (normalizedReturn d s n (j n)) (z n)‖ ≤ 1 ∨
      ‖deriv (normalizedReturn d s n (-j n)) (w n)‖ ≤ 1 := by
    filter_upwards [hm] with n h
    obtain ⟨_, _, hdom, hdom', he, _⟩ := h
    have hprod := congrArg (fun q : ℂ => ‖q‖) (inverse_deriv_mul d s hdom hdom' he)
    rw [norm_mul, norm_one] at hprod
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
  refine ⟨?_, hm.mono fun _ h => h.2.2.2.2.1⟩
  rcases (Ultrafilter.eventually_or (f := ultra.1)).mp hevent with h | h
  · exact affine_of_bounded_deriv d s hp hP (2 * C) S hS hj z w
      (hm.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2.2.1⟩) h
  · obtain ⟨A, B, hab⟩ := affine_of_bounded_deriv d s hp hP (2 * C) S hS hj' w z
      (hm.mono fun _ h => ⟨h.2.1, h.1, h.2.2.2.2.2⟩) h
    exact ⟨A⁻¹, -(A⁻¹ * B), by simpa only [neg_neg] using affine_neg d s _ A B hab⟩

theorem overlap_affine : Specs.YeChenExp.MOverlap.overlap_affine_type := by
  intro c μ ultra d s P a b hp hP t u z w C R hh
  obtain ⟨hlim, heq⟩ := overlap_limit d s hp hP t u z w C R hh
  exact ⟨(mem_affineTimes_iff ..).mpr hlim, heq⟩

theorem overlap_translation : Specs.YeChenExp.MOverlap.overlap_translation_type := by
  intro c μ ultra d s P a b hp hP j β hj hβ C R S ε hε
  classical
  let Overlap (n : ℕ) (t u : ℤ) (z w : ℂ) :=
    |(t : ℝ)| ≤ C * (P n : ℝ) ∧ |(u : ℝ)| ≤ C * (P n : ℝ) ∧
    z ∈ closedBall 0 R ∧ w ∈ closedBall 0 R ∧ phi d s n t z = phi d s n u w
  let Good (n : ℕ) (t u : ℤ) (z w : ℂ) :=
    closedBall 0 S ⊆ orbitDomain d s n (t - u) ∧
    normalizedReturn d s n (t - u) z = w ∧
    ∀ v ∈ closedBall 0 S,
      ‖normalizedReturn d s n (t - u) v - (v + (w - z))‖ < ε ∧
      ‖deriv (normalizedReturn d s n (t - u)) v - 1‖ < ε
  suffices ∀ᶠ n in freeFilter ultra, ∀ t u z w, Overlap n t u z w → Good n t u z w by
    simpa only [Overlap, Good, and_imp] using this
  by_contra! h
  have hbad : ∀ᶠ n in freeFilter ultra, ∃ t u z w, Overlap n t u z w ∧ ¬ Good n t u z w := by
    have he := (Ultrafilter.eventually_not (f := ultra.1)).mpr h
    filter_upwards [he] with n hn
    push Not at hn
    exact hn
  have hchoose (n : ℕ) : ∃ (t u : ℤ) (z w : ℂ),
      (∃ t u z w, Overlap n t u z w ∧ ¬ Good n t u z w) →
        Overlap n t u z w ∧ ¬ Good n t u z w := by
    by_cases hn : ∃ t u z w, Overlap n t u z w ∧ ¬ Good n t u z w
    · obtain ⟨t, u, z, w, hw⟩ := hn
      exact ⟨t, u, z, w, fun _ => hw⟩
    · exact ⟨0, 0, 0, 0, fun h => (hn h).elim⟩
  choose t u z w hw using hchoose
  have hm : ∀ᶠ n in freeFilter ultra, Overlap n (t n) (u n) (z n) (w n) ∧
      ¬ Good n (t n) (u n) (z n) (w n) := hbad.mono hw
  obtain ⟨⟨A, B, hab⟩, he⟩ := overlap_limit d s hp hP t u z w C R (hm.mono fun _ h => h.1)
  have ha := affine_translation d s j β hj hβ _ A B hab
  subst A
  let T := max 1 (max R S)
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left ..)
  have hR : closedBall (0 : ℂ) R ⊆ closedBall 0 T :=
    closedBall_subset_closedBall ((le_max_left R S).trans (le_max_right ..))
  have hS : closedBall (0 : ℂ) S ⊆ closedBall 0 T :=
    closedBall_subset_closedBall ((le_max_right R S).trans (le_max_right ..))
  let F := fun n => normalizedReturn d s n (t n - u n)
  obtain ⟨hd, hv⟩ := (normalizedConverges_iff_closedBall ..).mp hab.2.2 T hT
  have hder := iteratedDeriv_compactConvergesOn (freeFilter ultra)
    (fun n => orbitDomain d s n (t n - u n)) univ F (fun q => 1 * q + B)
    (holomorphicConverges hab.2.2) 1 (isCompact_closedBall 0 T) (subset_univ _)
  have hclose : ∀ᶠ n in freeFilter ultra, ∀ v ∈ closedBall (0 : ℂ) T,
      ‖deriv (F n) v - 1‖ < ε := by
    simpa only [iteratedDeriv_one, one_mul, deriv_add_const, deriv_id'', dist_eq_norm,
      norm_sub_rev] using tendstoUniformlyOn_iff.mp hder.2 ε hε
  have hval : ∀ᶠ n in freeFilter ultra, ∀ v ∈ closedBall (0 : ℂ) T,
      ‖F n v - (v + B)‖ < ε / 2 := by
    simpa only [one_mul, dist_eq_norm, norm_sub_rev] using
      tendstoUniformlyOn_iff.mp hv (ε / 2) (by positivity)
  have hfalse : ∀ᶠ n in freeFilter ultra, False := by
    filter_upwards [hm, he, hd, hclose, hval] with n hhn hen hdn hcn hvn
    apply hhn.2
    refine ⟨hS.trans hdn, hen, fun v hvS => ⟨?_, hcn v (hS hvS)⟩⟩
    have hz := hvn (z n) (hR hhn.1.2.2.1)
    change F n (z n) = w n at hen
    rw [hen] at hz
    have hb : ‖B - (w n - z n)‖ < ε / 2 := by
      rw [norm_sub_rev]
      convert hz using 2
      ring
    change ‖F n v - (v + (w n - z n))‖ < ε
    have heq : F n v - (v + (w n - z n)) = (F n v - (v + B)) + (B - (w n - z n)) := by ring
    rw [heq]
    have hle := norm_add_le (F n v - (v + B)) (B - (w n - z n))
    linarith [hvn v (hS hvS)]
  let : (freeFilter ultra).NeBot := ultra.1.neBot
  exact hfalse.exists.elim fun _ h => h

end YeChenExp.MOverlap
