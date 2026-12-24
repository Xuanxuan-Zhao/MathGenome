import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CCommonCount
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CEnergyDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section

open Set D12Complex
open scoped ENNReal BigOperators

namespace YeChenExp

open private zero_mem_unitDisk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private distance_lt_top_mem_component disk_distance_zero_value disk_norm_lt_one
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem norm_le_disk_distance_parameter {z : ℂ} {s : ℝ}
    (hz : z ∈ hyperbolicBall unitDisk 0 (ENNReal.ofReal s)) (hs : 0 < s) :
    z ∈ unitDisk ∧ ‖z‖ ≤ s := by
  change hyperbolicDistance unitDisk 0 z < ENNReal.ofReal s at hz
  have hzD := connectedComponentIn_subset unitDisk (0 : ℂ)
    (distance_lt_top_mem_component (hz.trans ENNReal.ofReal_lt_top))
  have hn := disk_norm_lt_one hzD
  rw [disk_distance_zero_value hzD, ENNReal.ofReal_lt_ofReal_iff hs] at hz
  have hr : ‖z‖ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg z], hn.le⟩
  rw [Real.artanh_eq_half_log hr] at hz
  have hplus : 0 < 1 + ‖z‖ := by positivity
  have hminus : 0 < 1 - ‖z‖ := sub_pos.mpr hn
  rw [Real.log_div hplus.ne' hminus.ne'] at hz
  have hlogPlus : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
  have hlogMinus := Real.log_le_sub_one_of_pos hminus
  exact ⟨hzD, by linarith⟩

/-- Work in a disk chart centered at the ball's center. The derivative there
gives the displacement scale, and the derivative at the lifted point gives
the conformal radius there. -/
private theorem smallHyperbolicBall_geometry :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ {V : Set ℂ} {y w : ℂ} {s : ℝ}, IsRiemannComponent V y →
        0 < s → s ≤ 1 / 2 → w ∈ hyperbolicBall V y (ENNReal.ofReal s) →
        w ∈ connectedComponentIn V y ∧
        conformalRadius V y / B ≤ conformalRadius V w ∧
        conformalRadius V w ≤ B * conformalRadius V y ∧
        ‖y - w‖ ≤ B * s * conformalRadius V y := by
  obtain ⟨d, D, hd, hD, hKoebe⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  let B := max 1 (max D (4 / (3 * d)))
  have hB : 1 ≤ B := le_max_left _ _
  have hBD : D ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBd : 4 / (3 * d) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, hB, ?_⟩
  intro V y w s hy hs hsmax hw
  obtain ⟨_, hp, hp0, _⟩ := normalized_riemann_pair hy
  let p := (normalizedRiemannPair V y).1
  let g := (normalizedRiemannPair V y).2
  change BiholomorphicPair unitDisk (connectedComponentIn V y) p g at hp
  change p 0 = y at hp0
  change w ∈ Specs.YeChenExp.Geometry.hyperbolicBall V y (ENNReal.ofReal s) at hw
  rw [hyperbolicBall_image hy.1 (p := p) ⟨plane_cover_of_pair hp, hp0⟩] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  obtain ⟨hzD, hzs⟩ := norm_le_disk_distance_parameter hz hs
  have hwV := hp.2.2.1 hzD
  have hcomp := connectedComponentIn_eq hwV
  have hyR := conformalRadius_pos hy
  have hW : IsRiemannComponent V (p z) :=
    ⟨hy.1, connectedComponentIn_subset V y hwV, hcomp ▸ hy.2.2.1, hcomp ▸ hy.2.2.2⟩
  have hdisk : IsRiemannComponent unitDisk z :=
    isRiemannComponent_of_domain hp.1.1
      (by
        let : ContractibleSpace (↥unitDisk) := Metric.contractibleSpace_ball zero_lt_one
        exact inferInstanceAs (SimplyConnectedSpace (↥unitDisk)))
      (by
        intro he
        have hone : (1 : ℂ) ∈ unitDisk := he ▸ mem_univ _
        change (1 : ℂ) ∈ Metric.ball 0 1 at hone
        simp only [mem_ball_zero_iff, norm_one, lt_self_iff_false] at hone)
      hzD
  have hdiskcomp : connectedComponentIn unitDisk z = unitDisk :=
    (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected.connectedComponentIn hzD
  have hcR : conformalRadius V (p z) = ‖deriv p z‖ * (1 - ‖z‖ ^ 2) := by
    calc
      conformalRadius V (p z) = ‖deriv p z‖ * conformalRadius unitDisk z :=
        conformalRadius_covariance hdisk hW ⟨g, by rwa [hdiskcomp, ← hcomp]⟩
      _ = _ := congrArg (‖deriv p z‖ * ·) (conformalRadius_unitDisk hzD)
  have hyEq : ‖deriv p 0‖ = conformalRadius V y := rfl
  have hu : UnivalentOn (disk 0 1) p :=
    ⟨hp.1, hp.2.2.2.2.1.injOn⟩
  have hzhalf : z ∈ Metric.closedBall (0 : ℂ) ((1 / 2 : ℝ) * 1) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hzs.trans hsmax
  have h0half : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ((1 / 2 : ℝ) * 1) := by norm_num
  obtain ⟨⟨hderlo, hderhi⟩, hquot⟩ := hKoebe p 0 1 zero_lt_one hu 0 h0half z hzhalf
  rw [hyEq] at hderlo hderhi hquot
  have hzscale : (3 / 4 : ℝ) ≤ 1 - ‖z‖ ^ 2 := by
    have hhalf := hzs.trans hsmax
    nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (norm_nonneg z)]
  have hradlo := mul_le_mul hderlo hzscale (by norm_num) (norm_nonneg _)
  have hradhi : conformalRadius V (p z) ≤ D * conformalRadius V y := by
    rw [hcR]
    calc
      _ ≤ ‖deriv p z‖ * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
      _ ≤ _ := by simpa using hderhi
  refine ⟨hwV, ?_, hradhi.trans (mul_le_mul_of_nonneg_right hBD hyR.le), ?_⟩
  · have hpos : 0 < 3 * d := by positivity
    have hdB := (div_le_iff₀ hpos).1 hBd
    rw [div_le_iff₀ (by linarith : 0 < B), hcR]
    calc
      conformalRadius V y ≤ ((d * conformalRadius V y) * (3 / 4)) * B := by
        nlinarith [mul_nonneg hyR.le (sub_nonneg.mpr hdB)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hradlo (by linarith)
  · by_cases hz0 : z = 0
    · rw [hz0, hp0, sub_self, norm_zero]
      positivity
    · have h := (hquot (Ne.symm hz0)).2
      rw [norm_div, sub_zero, hp0] at h
      have hdisp := (div_le_iff₀ (norm_pos_iff.mpr hz0)).1 h
      rw [norm_sub_rev]
      calc
        _ ≤ D * conformalRadius V y * ‖z‖ := hdisp
        _ ≤ D * conformalRadius V y * s := mul_le_mul_of_nonneg_left hzs (by positivity)
        _ ≤ B * s * conformalRadius V y := by
          calc
            _ ≤ B * conformalRadius V y * s :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBD hyR.le) hs.le
            _ = _ := by ring

private theorem dyadic_count
    (S : Finset ℕ) (r : ℕ → ℝ) (l u M : ℝ)
    (hl : 0 < l) (hlu : l ≤ u) (hM : 0 ≤ M)
    (hr : ∀ t ∈ S, l ≤ r t ∧ r t ≤ u)
    (hcount : ∀ ρ : ℝ, 0 < ρ →
      (↑(S.filter (fun t => ρ ≤ r t ∧ r t ≤ 2 * ρ)).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤ M * (Real.log (u / l) / Real.log 2 + 1) := by
  classical
  have hb : (1 : ℝ) < 2 := by norm_num
  let index (t : ℕ) := ⌊Real.logb 2 (r t / l)⌋₊
  let N := ⌊Real.logb 2 (u / l)⌋₊ + 1
  have hquot (t : ℕ) (ht : t ∈ S) : 1 ≤ r t / l :=
    (le_div_iff₀ hl).mpr (by simpa using (hr t ht).1)
  have hN : (N : ℝ) ≤ Real.logb 2 (u / l) + 1 := by
    have h := Nat.floor_le (Real.logb_nonneg hb ((le_div_iff₀ hl).mpr (by simpa using hlu)))
    simpa [N] using add_le_add_right h (1 : ℝ)
  have hindex : (↑S : Set ℕ).MapsTo index (Finset.range N) := by
    intro t ht
    change t ∈ S at ht
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.floor_le_floor (Real.logb_le_logb_of_le hb
      (zero_lt_one.trans_le (hquot t ht)) (div_le_div_of_nonneg_right (hr t ht).2 hl.le))
  have hfiber (j : ℕ) :
      (↑(S.filter (fun t => index t = j)).card : ℝ) ≤ M := by
    let ρ := l * (2 : ℝ) ^ j
    have hρ : 0 < ρ := by positivity
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hcount ρ hρ)
    intro t ht
    obtain ⟨htS, htj⟩ := Finset.mem_filter.mp ht
    have hq := hquot t htS
    have hqpos := zero_lt_one.trans_le hq
    have hlo := Nat.floor_le (Real.logb_nonneg hb hq)
    have hhi := Nat.lt_floor_add_one (Real.logb 2 (r t / l))
    change ⌊Real.logb 2 (r t / l)⌋₊ = j at htj
    rw [htj] at hlo hhi
    have hp := (Real.le_logb_iff_rpow_le hb hqpos).mp hlo
    have hpp := (Real.logb_lt_iff_lt_rpow hb hqpos).mp hhi
    rw [Real.rpow_natCast] at hp
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast, pow_succ] at hpp
    refine Finset.mem_filter.mpr ⟨htS, ?_, ?_⟩
    · have h := (le_div_iff₀ hl).1 hp
      simpa [ρ, mul_comm] using h
    · have h := (div_lt_iff₀ hl).1 hpp
      simpa [ρ, mul_comm, mul_left_comm, mul_assoc] using h.le
  calc
    (S.card : ℝ) = ∑ j ∈ Finset.range N, (↑(S.filter (fun t => index t = j)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise hindex
    _ ≤ ∑ _j ∈ Finset.range N, M := Finset.sum_le_sum (fun j _ => hfiber j)
    _ ≤ _ := by
      simpa [Real.logb, mul_comm] using mul_le_mul_of_nonneg_left hN hM

theorem commonDomain_multiplicity : Specs.YeChenExp.CCommonCount.commonDomain_multiplicity_type := by
  classical
  intro a ha
  obtain ⟨B, hB, hgeometry⟩ := smallHyperbolicBall_geometry
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let d := min (a / B) 1
  have hd : 0 < d := lt_min (div_pos ha hBp) zero_lt_one
  have hd₁ : d ≤ 1 := min_le_right _ _
  have hdB : d * B ≤ a := (le_div_iff₀ hBp).1 (min_le_left _ _)
  let A := B / d
  have hA : 1 ≤ A := (le_div_iff₀ hd).2 (by simpa using hd₁.trans hB)
  have hAp : 0 < A := zero_lt_one.trans_le hA
  let κ₀ := min (1 / 2) (a / B)
  have hκ₀ : 0 < κ₀ := lt_min (by norm_num) (div_pos ha hBp)
  refine ⟨κ₀, hκ₀, ?_⟩
  intro M hM
  have hMp : 0 < M := zero_lt_one.trans_le hM
  let K := (Real.log A + 1) / Real.log 2 + 1
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨M * K, mul_pos hMp hK, ?_⟩
  intro c Γ x q m lo hi lo' hi' η θ κ C₀ V S _η hshort hlo hlohi hhi hratio hS
    hV hVs hVproper hθ hθ₁ hκ hκle hC₀ hmarks w
  let r := lagRadius c Γ x q m
  let y := lagPoint c x q
  let F := S.filter (fun t => w ∈ hyperbolicBall V (y t) (ENNReal.ofReal (κ * θ)))
  change (F.card : ℝ) ≤ M * K * Real.log (C₀ / θ)
  have hC₀p := (Real.exp_pos 1).trans_le hC₀
  have hlogC₀ : 1 ≤ Real.log C₀ := by
    simpa using Real.log_le_log (Real.exp_pos 1) hC₀
  have hlogθ : Real.log θ ≤ 0 := Real.log_nonpos hθ.le hθ₁
  let L := Real.log (C₀ / θ)
  have hL : L = Real.log C₀ - Real.log θ := Real.log_div hC₀p.ne' hθ.ne'
  have hL₁ : 1 ≤ L := by linarith
  by_cases hF : F.Nonempty
  · have hs : 0 < κ * θ := mul_pos hκ hθ
    have hsmax : κ * θ ≤ 1 / 2 :=
      (mul_le_of_le_one_right hκ.le hθ₁).trans (hκle.trans (min_le_left _ _))
    have hsmall : ∀ t ∈ F,
        w ∈ connectedComponentIn V (y t) ∧
        conformalRadius V (y t) / B ≤ conformalRadius V w ∧
        conformalRadius V w ≤ B * conformalRadius V (y t) ∧
        ‖y t - w‖ ≤ B * (κ * θ) * conformalRadius V (y t) := by
      intro t ht
      obtain ⟨htS, htball⟩ := Finset.mem_filter.mp ht
      exact hgeometry (isRiemannComponent_of_domain hV hVs hVproper (hmarks t htS).2.1)
        hs hsmax htball
    obtain ⟨t₀, ht₀⟩ := hF
    let R := conformalRadius V w
    have hR : 0 < R := conformalRadius_pos (isRiemannComponent_of_domain hV hVs hVproper
      (connectedComponentIn_subset V (y t₀) (hsmall t₀ ht₀).1))
    let l := d * θ * R
    let u := B * R
    have hl : 0 < l := mul_pos (mul_pos hd hθ) hR
    have hlu : l ≤ u := by
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right hd.le hθ₁).trans (hd₁.trans hB)) hR.le
    have hr : ∀ t ∈ F, l ≤ r t ∧ r t ≤ u ∧ ‖y t - w‖ ≤ r t := by
      intro t ht
      have htS := (Finset.mem_filter.mp ht).1
      obtain ⟨_, _, hrl, hru⟩ := hmarks t htS
      obtain ⟨_, hg1, hg2, hdist⟩ := hsmall t ht
      have hg1' := (div_le_iff₀ hBp).1 hg1
      have hpos := (conformalRadius_pos
        (isRiemannComponent_of_domain hV hVs hVproper (hmarks t htS).2.1)).le
      refine ⟨?_, hru.trans (by simpa [u, R, mul_comm] using hg1'), ?_⟩
      · calc
          l ≤ d * θ * (B * conformalRadius V (y t)) :=
            mul_le_mul_of_nonneg_left hg2 (by positivity)
          _ = (d * B) * θ * conformalRadius V (y t) := by ring
          _ ≤ a * θ * conformalRadius V (y t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdB hθ.le) hpos
          _ ≤ r t := hrl
      · have hk : κ * B ≤ a := (le_div_iff₀ hBp).1 (hκle.trans (min_le_right _ _))
        calc
          _ ≤ B * (κ * θ) * conformalRadius V (y t) := hdist
          _ = (κ * B) * θ * conformalRadius V (y t) := by ring
          _ ≤ a * θ * conformalRadius V (y t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hθ.le) hpos
          _ ≤ r t := hrl
    have hcount (ρ : ℝ) (hρ : 0 < ρ) :
        (↑(F.filter (fun t => ρ ≤ r t ∧ r t ≤ 2 * ρ)).card : ℝ) ≤ M := by
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
        (hshort lo' hi' hlo hlohi hhi hratio w ρ hρ)
      intro t ht
      obtain ⟨htF, htlo, hthi⟩ := Finset.mem_filter.mp ht
      have htS := (Finset.mem_filter.mp htF).1
      change t ∈ (Finset.Icc lo' hi').filter (fun t =>
        0 ∈ lagPiece c Γ x q m t ∧ ‖y t - w‖ ≤ 10 * ρ ∧ ρ ≤ r t ∧ r t ≤ 2 * ρ)
      exact Finset.mem_filter.mpr ⟨hS htS, (hmarks t htS).1,
        (hr t htF).2.2.trans (hthi.trans (by linarith)), htlo, hthi⟩
    have hratio' : u / l = A / θ := by
      dsimp [u, l, A]
      field_simp [hR.ne', hd.ne', hθ.ne']
    have hlogul : Real.log (u / l) ≤ (Real.log A + 1) * L := by
      rw [hratio', Real.log_div hAp.ne' hθ.ne']
      have hprod := mul_nonneg hlogA (sub_nonneg.mpr hL₁)
      linarith
    have hdyadic := dyadic_count F r l u M hl hlu hMp.le
      (fun t ht => ⟨(hr t ht).1, (hr t ht).2.1⟩) hcount
    calc
      (F.card : ℝ) ≤ M * (Real.log (u / l) / Real.log 2 + 1) := hdyadic
      _ ≤ M * K * L := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hMp.le
        calc
          _ ≤ ((Real.log A + 1) * L) / Real.log 2 + L :=
            add_le_add (div_le_div_of_nonneg_right hlogul hlog2.le) hL₁
          _ = K * L := by dsimp [K]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
    simpa using mul_nonneg (mul_nonneg hMp.le hK.le) (zero_le_one.trans hL₁)

end YeChenExp
