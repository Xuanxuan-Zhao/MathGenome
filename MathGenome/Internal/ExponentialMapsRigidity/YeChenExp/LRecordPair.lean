import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordPair
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSeparated
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSmallReturns
import Mathlib.Topology.Instances.EReal.Lemmas

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L233
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSeparated
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallReturns
noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp
open Base CPuzzleDef CWidthDef LEntries LMarkedBranches Limits Scales
open LRecordPair LSeparated

private theorem effective_of_eventually_le {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {i j : ℕ → ℕ} (hj : j ∈ effectiveTimes c U r)
    (hij : ∀ᶠ n in freeFilter U, i n ≤ j n) : i ∈ effectiveTimes c U r := by
  have hb : Antitone (Exp.b c) := by
    intro m n hmn
    unfold Exp.b
    refine Finset.le_inf fun k hk => Finset.inf_le ?_
    simp only [Finset.mem_Icc] at hk ⊢
    exact ⟨hk.1, hk.2.trans hmn⟩
  obtain ⟨δ, hδ, hbnd⟩ := hj
  exact ⟨δ, hδ, (hbnd.and hij).mono fun n ⟨h, hle⟩ => h.trans (hb hle)⟩

private theorem firstLag_far {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ}
    {x : ℕ → ℂ} {w : ℂ} (hc : c ≠ 0) (hr : IsScale U r)
    (ha : Tendsto (fun n => rescaledFirstEntry c r α n (x n)) (freeFilter U) (𝓝 w)) :
    ∀ᶠ n in freeFilter U, 1 ≤ orbitFirstEntryTime c r α n (x n) →
      1 < ‖rescaledLagPoint c (x n) (r n) (orbitFirstEntryTime c r α n (x n)) 1 -
        rescaledFirstEntry c r α n (x n)‖ := by
  let B : ℝ := ‖w‖ + 2
  have hf : Continuous (Exp.f c) := continuous_const.mul Complex.continuous_exp
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨δ, hδ, hfδ⟩ :=
    Metric.continuousAt_iff.mp (hf.continuousAt (x := (0 : ℂ))) (‖c‖ / 2) (by positivity)
  have hra : ∀ᶠ n in freeFilter U, r n * B < min δ (‖c‖ / 2) := by
    have h := hr.2.mul_const B
    rw [zero_mul] at h
    exact h.eventually (gt_mem_nhds (lt_min hδ (by positivity)))
  have haa : ∀ᶠ n in freeFilter U, ‖rescaledFirstEntry c r α n (x n)‖ < ‖w‖ + 1 :=
    ha.norm.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hra, haa] with n hrn han hQ
  let Q := orbitFirstEntryTime c r α n (x n)
  let y₀ := (Exp.f c)^[Q] (x n)
  let y₁ := (Exp.f c)^[Q - 1] (x n)
  have hy : Exp.f c y₁ = y₀ := by
    change Exp.f c ((Exp.f c)^[Q - 1] (x n)) = _
    rw [← iterate_succ_apply' (Exp.f c) (Q - 1)]
    exact congrArg (fun k => (Exp.f c)^[k] (x n)) (Nat.sub_add_cancel (show 1 ≤ Q from hQ))
  have hrne : (r n : ℂ) ≠ 0 := by exact_mod_cast (hr.1 n).ne'
  have hnorm (y : ℂ) : ‖y‖ = r n * ‖y / (r n : ℂ)‖ := by
    calc
      ‖y‖ = ‖(r n : ℂ) * (y / (r n : ℂ))‖ := (congrArg norm (mul_div_cancel₀ y hrne)).symm
      _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le]
  by_contra! hclose
  change ‖y₁ / (r n : ℂ) - y₀ / (r n : ℂ)‖ ≤ 1 at hclose
  change ‖y₀ / (r n : ℂ)‖ < ‖w‖ + 1 at han
  have hy₁ : ‖y₁ / (r n : ℂ)‖ ≤ B := by
    calc
      ‖y₁ / (r n : ℂ)‖ ≤
          ‖y₁ / (r n : ℂ) - y₀ / (r n : ℂ)‖ + ‖y₀ / (r n : ℂ)‖ := by
        simpa only [add_comm] using norm_le_insert' (y₁ / (r n : ℂ)) (y₀ / (r n : ℂ))
      _ ≤ B := by unfold B; linarith
  have hy₀ : ‖y₀‖ < ‖c‖ / 2 := by
    rw [hnorm y₀]
    exact (mul_le_mul_of_nonneg_left (by unfold B; linarith) (hr.1 n).le).trans_lt
      (hrn.trans_le (min_le_right _ _))
  have hy₁δ : dist y₁ 0 < δ := by
    rw [dist_zero_right, hnorm y₁]
    exact (mul_le_mul_of_nonneg_left hy₁ (hr.1 n).le).trans_lt
      (hrn.trans_le (min_le_left _ _))
  have hclose₀ : ‖y₀ - c‖ < ‖c‖ / 2 := by
    have hfc : Exp.f c 0 = c := by simp [Exp.f]
    simpa only [dist_eq_norm, hy, hfc] using hfδ hy₁δ
  have htriangle := norm_le_insert' c y₀
  rw [norm_sub_rev c y₀] at htriangle
  linarith

private theorem choose_records (Δ : ℕ → ℝ) {v : ℝ} {J : ℕ}
    (hJ : 1 ≤ J) (hhit : Δ J ≤ v) (hfirst : v < Δ 1) :
    ∃ p T, 1 ≤ p ∧ p < T ∧ T ≤ J ∧ Δ T ≤ v ∧
      (∀ j, 1 ≤ j → j < T → v < Δ j ∧ Δ p ≤ Δ j) ∧
      (∀ j, 1 ≤ j → j < p → Δ p < Δ j) := by
  classical
  have hex : ∃ j, 1 ≤ j ∧ Δ j ≤ v := ⟨J, hJ, hhit⟩
  let T := Nat.find hex
  obtain ⟨hT, hTv⟩ := Nat.find_spec hex
  have hprev (j : ℕ) (hj : 1 ≤ j) (hjT : j < T) : v < Δ j := by
    by_contra! hn
    exact (not_le_of_gt hjT) (Nat.find_min' hex ⟨hj, hn⟩)
  have hT₁ : 1 < T := by
    by_contra! h
    have heq : T = 1 := le_antisymm h hT
    exact hfirst.not_ge (heq ▸ hTv)
  let S := Finset.Icc 1 (T - 1)
  have hS : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hmin : ∃ j, 1 ≤ j ∧ j < T ∧ Δ j = S.inf' hS Δ := by
    obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' hS Δ
    have hj' : 1 ≤ j ∧ j ≤ T - 1 := Finset.mem_Icc.mp hj
    exact ⟨j, hj'.1, by omega, heq.symm⟩
  let p := Nat.find hmin
  obtain ⟨hp, hpT, hpmin⟩ := Nat.find_spec hmin
  have hle (j : ℕ) (hj : 1 ≤ j) (hjT : j < T) : Δ p ≤ Δ j := by
    rw [hpmin]
    exact Finset.inf'_le Δ (show j ∈ S from Finset.mem_Icc.mpr ⟨hj, by omega⟩)
  refine ⟨p, T, hp, hpT, Nat.find_min' hex ⟨hJ, hhit⟩, hTv,
    fun j hj hjT => ⟨hprev j hj hjT, hle j hj hjT⟩, ?_⟩
  intro j hj hjp
  have hjT := hjp.trans hpT
  refine lt_of_le_of_ne (hle j hj hjT) ?_
  intro heq
  exact hjp.not_ge (Nat.find_min' hmin ⟨hj, hjT, heq.symm.trans hpmin⟩)

private theorem minimum_eq_of_minimizer (c x : ℂ) (r : ℝ) (Q i p : ℕ)
    (hp : 1 ≤ p) (hpi : p ≤ i)
    (hmin : ∀ j, 1 ≤ j → j ≤ i →
      ‖rescaledLagPoint c x r Q p - rescaledLagPoint c x r Q 0‖ ≤
      ‖rescaledLagPoint c x r Q j - rescaledLagPoint c x r Q 0‖) :
    minimumReturnDistance c x r Q i =
      ‖rescaledLagPoint c x r Q p - rescaledLagPoint c x r Q 0‖ := by
  rw [minimumReturnDistance, dite_eq_left (hp.trans hpi)]
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hp, hpi⟩))
    (Finset.le_inf' _ _ fun j hj => hmin j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)

private def threshold (h : ℕ) : ℝ := ((max 1 h : ℕ) : ℝ)⁻¹

private theorem threshold_pos (h : ℕ) : 0 < threshold h :=
  inv_pos.mpr (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 h))

private theorem threshold_le_one (h : ℕ) : threshold h ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast le_max_left 1 h)

private theorem threshold_tendsto : Tendsto threshold atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_natCast_atTop_atTop.congr' <|
    (eventually_ge_atTop (1 : ℕ)).mono fun h hh => by simp [max_eq_right hh]

private theorem consecutiveReturnRecords_conditional
    (separated : LSeparated.effectiveReturnDistancesSeparated_type)
    (small : LSmallReturns.smallReturns_type)
    (width : L233.closestReturnWidth_type) :
    LRecordPair.consecutiveReturnRecords_type := by
  classical
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m w x hx V
  let Q n := orbitFirstEntryTime c r α n (x n)
  let a n := rescaledFirstEntry c r α n (x n)
  let Δ n j := ‖rescaledLagPoint c (x n) (r n) (Q n) j - a n‖
  let F := jointFilter (freeFilter V) (freeFilter U)
  let : NeBot (freeFilter U) := inferInstanceAs (NeBot U.1.toFilter)
  let : NeBot (freeFilter V) := inferInstanceAs (NeBot V.1.toFilter)
  have ha₀ (n : ℕ) : rescaledLagPoint c (x n) (r n) (Q n) 0 = a n := by
    exact rescaledLagPoint_firstEntry c r α n (x n)
  have hdist (n j : ℕ) :
      ‖rescaledLagPoint c (x n) (r n) (Q n) j -
        rescaledLagPoint c (x n) (r n) (Q n) 0‖ = Δ n j := by
    rw [ha₀]
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∃ J ∈ effectiveTimes c U r, ∀ᶠ n in freeFilter U,
        1 ≤ J n ∧ J n ≤ Q n ∧ Δ n (J n) < ε := by
    let η (h : ℕ) : ℝ := ((h : ℝ) + 1)⁻¹
    have hηpos (h : ℕ) : 0 < η h := by dsimp [η]; positivity
    have hηanti : Antitone η := by
      intro i j hij
      exact inv_anti₀ (by positivity : 0 < (i : ℝ) + 1) (by exact_mod_cast Nat.succ_le_succ hij)
    have hηlim : Tendsto η atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    obtain ⟨i, D, γ, d, hd, hD, hγ, hconv, _, _⟩ :=
      small hreg hΓ hr hE hα hν m hx V η hηpos hηanti hηlim
    have h0 : (0 : ℂ) ∈ disk 0 d := Metric.mem_ball_self hd
    have hcenter := (hconv.tendsto_at h0).eventually (Metric.ball_mem_nhds _ zero_lt_one)
    have hηF : ∀ᶠ k in F, η k.1 < ε :=
      eventually_curry_iff.mpr (((hηlim.eventually (gt_mem_nhds hε)).filter_mono V.2).mono
        fun _ hh => Eventually.of_forall fun _ => hh)
    have hbound : ∀ᶠ k in F, Δ k.2 (D k.1 k.2) < ε := by
      filter_upwards [hcenter, hγ, hηF] with k hk hkγ hkη
      change dist ((γ k (a k.2 + (η k.1 : ℂ) * 0) - a k.2) / (η k.1 : ℂ)) 0 < 1 at hk
      simp only [mul_zero, add_zero, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (hηpos k.1).le] at hk
      have hmark : γ k (a k.2) = rescaledLagPoint c (x k.2) (r k.2) (Q k.2)
          (D k.1 k.2) := hkγ.2.1
      rw [hmark, div_lt_iff₀ (hηpos k.1), one_mul] at hk
      exact hk.trans hkη
    obtain ⟨h, hh⟩ := (eventually_curry_iff.mp hbound).exists
    exact ⟨D h, (hD h).2.1, ((hD h).2.2.and hh).mono fun n ⟨hn, hb⟩ =>
      ⟨hn.1, hn.2.1.trans hn.2.2.1, hb⟩⟩
  have hseparated (J : ℕ → ℕ) (hJ : J ∈ effectiveTimes c U r)
      (hJpos : ∀ᶠ n in freeFilter U, 1 ≤ J n) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in freeFilter U, ∀ j, 1 ≤ j → j ≤ J n → δ < Δ n j := by
    let d n := minimumReturnDistance c (x n) (r n) (Q n) (J n)
    obtain ⟨hpos, hlim⟩ := separated hreg hΓ hr hE hα hν m hx J hJ hJpos
    obtain ⟨δ, hδ, hlt⟩ := EReal.exists_between_coe_real hpos
    refine ⟨δ, EReal.coe_lt_coe_iff.mp hδ, ?_⟩
    have hlow : ∀ᶠ n in freeFilter U, δ < d n := by
      have he := hlim.eventually (lt_mem_nhds hlt)
      exact he.mono fun n hn => EReal.coe_lt_coe_iff.mp hn
    filter_upwards [hlow, hJpos] with n hdn hjn j hj hjJ
    apply hdn.trans_le
    rw [← hdist n j]
    simp only [d, minimumReturnDistance, dite_eq_left hjn]
    exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hj, hjJ⟩)
  have hraw (h : ℕ) :
      ∃ (p T : ℕ → ℕ), p ∈ effectiveTimes c U r ∧ T ∈ effectiveTimes c U r ∧
        ∀ᶠ n in freeFilter U, 1 ≤ p n ∧ p n < T n ∧ T n ≤ Q n ∧
          Δ n (T n) ≤ threshold h ∧
          (∀ j, 1 ≤ j → j < T n → threshold h < Δ n j ∧ Δ n (p n) ≤ Δ n j) ∧
          (∀ j, 1 ≤ j → j < p n → Δ n (p n) < Δ n j) := by
    obtain ⟨J, hJ, hJgood⟩ := hsmall (threshold h) (threshold_pos h)
    have hfar := firstLag_far hreg.1.1 hr hx.2.2
    have hex (n : ℕ) :
        ∃ p T, (1 ≤ J n ∧ J n ≤ Q n ∧ Δ n (J n) < threshold h ∧
          (1 ≤ Q n → 1 < Δ n 1)) →
          1 ≤ p ∧ p < T ∧ T ≤ J n ∧ Δ n T ≤ threshold h ∧
          (∀ j, 1 ≤ j → j < T → threshold h < Δ n j ∧ Δ n p ≤ Δ n j) ∧
          (∀ j, 1 ≤ j → j < p → Δ n p < Δ n j) := by
      by_cases hg : 1 ≤ J n ∧ J n ≤ Q n ∧ Δ n (J n) < threshold h ∧
          (1 ≤ Q n → 1 < Δ n 1)
      · obtain ⟨p, T, h⟩ := choose_records (Δ n) hg.1 hg.2.2.1.le
          ((threshold_le_one h).trans_lt (hg.2.2.2 (hg.1.trans hg.2.1)))
        exact ⟨p, T, fun _ => h⟩
      · exact ⟨0, 0, fun h => (hg h).elim⟩
    choose p T hpT using hex
    have hpair := (hJgood.and hfar).mono fun n ⟨hn, hf⟩ =>
      hpT n ⟨hn.1, hn.2.1, hn.2.2, hf⟩
    refine ⟨p, T, effective_of_eventually_le hJ (hpair.mono fun _ hn => hn.2.1.le.trans hn.2.2.1),
      effective_of_eventually_le hJ (hpair.mono fun _ hn => hn.2.2.1), ?_⟩
    exact (hpair.and hJgood).mono fun _ ⟨hn, hj⟩ =>
      ⟨hn.1, hn.2.1, hn.2.2.1.trans hj.2.1, hn.2.2.2⟩
  choose p₀ T₀ hrecords using hraw
  -- Any fixed positive effective time precedes the threshold hit once the threshold is small.
  have hbefore (J : ℕ → ℕ) {δ v : ℝ} {l : ℕ → ℕ} (hv : v ≤ δ)
      (hbound : ∀ᶠ n in freeFilter U, ∀ j, 1 ≤ j → j ≤ J n → δ < Δ n j)
      (hl : ∀ᶠ n in freeFilter U, 1 ≤ l n ∧ Δ n (l n) ≤ v) :
      ∀ᶠ n in freeFilter U, J n < l n := by
    filter_upwards [hbound, hl] with n hb ht
    exact lt_of_not_ge fun h => (hb (l n) ht.1 h).not_ge (ht.2.trans hv)
  obtain ⟨J, hJ, hJgood⟩ := hsmall 1 zero_lt_one
  obtain ⟨δ, hδ, hδgood⟩ := hseparated J hJ (hJgood.mono fun _ h => h.1)
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp (threshold_tendsto.eventually (gt_mem_nhds hδ))
  let H := max 1 H₀
  let p (k : ℕ × ℕ) := p₀ (max H k.1) k.2
  let T (k : ℕ × ℕ) := T₀ (max H k.1) k.2
  let u (k : ℕ × ℕ) := Δ k.2 (p k)
  let e (k : ℕ × ℕ) := relativeWidth c Γ (x k.2) (Q k.2) m (T k)
  let s (h : ℕ) := (limUnder (freeFilter U) fun n => (u (h, n) : EReal)).toReal
  have hrow (h : ℕ) := hrecords (max H h)
  have hrowBound (h : ℕ) : ∀ᶠ n in freeFilter U, u (h, n) ≤ 1 := by
    have hJlt := hbefore J (hH₀ _ ((le_max_right 1 H₀).trans (le_max_left H h))).le hδgood
      ((hrow h).2.2.mono fun _ hn => ⟨hn.1.trans hn.2.1.le, hn.2.2.2.1⟩)
    filter_upwards [(hrow h).2.2, hJlt, hJgood] with n hn hlt hj
    exact ((hn.2.2.2.2.1 (J n) hj.1 hlt).2.trans hj.2.2.le)
  have hscale (h : ℕ) : 0 < s h ∧
      Tendsto (fun n => u (h, n)) (freeFilter U) (𝓝 (s h)) ∧
      Tendsto (fun n => u (h, n) / s h) (freeFilter U) (𝓝 1) := by
    let j n := p (h, n)
    let d n := (minimumReturnDistance c (x n) (r n) (Q n) (j n) : EReal)
    obtain ⟨hdpos, hdlim⟩ :=
      separated hreg hΓ hr hE hα hν m hx j (hrow h).1 ((hrow h).2.2.mono fun _ hn => hn.1)
    have heq : d =ᶠ[freeFilter U] fun n => (u (h, n) : EReal) := by
      filter_upwards [(hrow h).2.2] with n hn
      have hmin := minimum_eq_of_minimizer c (x n) (r n) (Q n) (j n) (j n) hn.1 le_rfl
        (fun k hk hkj => by
          rw [hdist, hdist]
          exact (hn.2.2.2.2.1 k hk (hkj.trans_lt hn.2.1)).2)
      exact congrArg (fun t : ℝ => (t : EReal)) (hmin.trans (hdist n (j n)))
    have hlim := hdlim.congr' heq
    have htop : limUnder (freeFilter U) d ≠ ⊤ := by
      have hb : limUnder (freeFilter U) d ≤ ((1 : ℝ) : EReal) :=
        le_of_tendsto hlim ((hrowBound h).mono fun _ hn => EReal.coe_le_coe_iff.mpr hn)
      exact ne_of_lt (hb.trans_lt (EReal.coe_lt_top 1))
    have hbot : limUnder (freeFilter U) d ≠ ⊥ := ne_bot_of_gt hdpos
    have hlim_eq : limUnder (freeFilter U) (fun n => (u (h, n) : EReal)) =
        limUnder (freeFilter U) d := hlim.limUnder_eq
    have hs_eq : s h = (limUnder (freeFilter U) d).toReal := congrArg EReal.toReal hlim_eq
    have hspos : 0 < s h := by
      rw [hs_eq, ← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hbot]
      exact hdpos
    have hslim : Tendsto (fun n => u (h, n)) (freeFilter U) (𝓝 (s h)) := by
      rw [hs_eq]
      simpa only [Function.comp_def, EReal.toReal_coe] using
        (EReal.tendsto_toReal htop hbot).comp hlim
    exact ⟨hspos, hslim, by simpa [hspos.ne'] using hslim.div_const (s h)⟩
  have hthreshold : Tendsto (fun h => threshold (max H h)) atTop (𝓝 0) :=
    threshold_tendsto.congr' ((eventually_ge_atTop H).mono fun _ hh => by simp only [max_eq_right hh])
  have hs : Tendsto s atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK, hKgood⟩ := hsmall (ε / 2) (by positivity)
    obtain ⟨κ, hκ, hKg⟩ := hseparated K hK (hKgood.mono fun _ h => h.1)
    filter_upwards [hthreshold.eventually (gt_mem_nhds hκ)] with h hh
    have hKlt := hbefore K hh.le hKg
      ((hrow h).2.2.mono fun _ hn => ⟨hn.1.trans hn.2.1.le, hn.2.2.2.1⟩)
    have hb : s h ≤ ε / 2 := le_of_tendsto (hscale h).2.1 (by
      filter_upwards [hKlt, hKgood, (hrow h).2.2] with n hlt hk hn
      exact ((hn.2.2.2.2.1 (K n) hk.1 hlt).2.trans hk.2.2.le))
    rw [Real.dist_eq, sub_zero, abs_of_pos (hscale h).1]
    linarith
  have houter {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun k : ℕ × ℕ => f k.1) F (𝓝 0) := by
    intro A hA
    exact eventually_curry_iff.mpr (((hf.mono_left V.2).eventually hA).mono
      fun _ hh => Eventually.of_forall fun _ => hh)
  have hratio : Tendsto (fun k => u k / s k.1) F (𝓝 1) :=
    Tendsto.curry (Eventually.of_forall fun h => (hscale h).2.2)
  have hu : Tendsto u F (𝓝 0) := by
    have hh := hratio.mul (houter hs)
    rw [one_mul] at hh
    exact hh.congr fun k => div_mul_cancel₀ _ (hscale k.1).1.ne'
  have hTlim : Tendsto (fun k => Δ k.2 (T k)) F (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_curry_iff.mpr (Eventually.of_forall fun h =>
        (hrow h).2.2.mono fun _ hn => hn.2.2.2.1)) (houter hthreshold)
  have hpInput (h : ℕ) : (fun n => p (h, n)) ∈ effectiveTimes c U r ∧
      ∀ᶠ n in freeFilter U, 1 ≤ p (h, n) ∧ p (h, n) ≤ Q n ∧
        ∀ j, 1 ≤ j → j < p (h, n) → Δ n (p (h, n)) < Δ n j :=
    ⟨(hrow h).1, (hrow h).2.2.mono fun _ hn => ⟨hn.1, hn.2.1.le.trans hn.2.2.1, hn.2.2.2.2.2⟩⟩
  have hTInput (h : ℕ) : (fun n => T (h, n)) ∈ effectiveTimes c U r ∧
      ∀ᶠ n in freeFilter U, 1 ≤ T (h, n) ∧ T (h, n) ≤ Q n ∧
        ∀ j, 1 ≤ j → j < T (h, n) → Δ n (T (h, n)) < Δ n j :=
    ⟨(hrow h).2.1, (hrow h).2.2.mono fun _ hn =>
      ⟨hn.1.trans hn.2.1.le, hn.2.2.1, fun j hj hjT =>
        hn.2.2.2.1.trans_lt (hn.2.2.2.2.1 j hj hjT).1⟩⟩
  have hTthreshold : ∀ᶠ k in F, 0 < u k ∧ Δ k.2 (T k) ≤ u k ∧
      ∀ j, 1 ≤ j → j < T k → u k ≤ Δ k.2 j := by
    apply eventually_curry_iff.mpr
    exact Eventually.of_forall fun h => (hrow h).2.2.mono fun n hn => by
      have hmin := hn.2.2.2.2.1 (p (h, n)) hn.1 hn.2.1
      exact ⟨(threshold_pos _).trans hmin.1, hn.2.2.2.1.trans hmin.1.le,
        fun j hj hjT => (hn.2.2.2.2.1 j hj hjT).2⟩
  have hpthreshold : ∀ᶠ k in F, 0 < u k ∧ Δ k.2 (p k) ≤ u k ∧
      ∀ j, 1 ≤ j → j < p k → u k ≤ Δ k.2 j := by
    apply eventually_curry_iff.mpr
    exact Eventually.of_forall fun h => (hrow h).2.2.mono fun n hn => by
      have hmin := hn.2.2.2.2.1 (p (h, n)) hn.1 hn.2.1
      exact ⟨(threshold_pos _).trans hmin.1, le_rfl,
        fun j hj hjp => (hn.2.2.2.2.2 j hj hjp).le⟩
  obtain ⟨hbT, heT, hueT, hwidthT⟩ :=
    width hreg hΓ hr hE hα hν m hx V T u hTInput hTlim hTthreshold
  obtain ⟨_, _, _, hwidthp⟩ :=
    width hreg hΓ hr hE hα hν m hx V p u hpInput hu hpthreshold
  have hse : Tendsto (fun k => s k.1 / e k) F (𝓝 0) := by
    have hi := tendsto_const_nhds (x := (1 : ℝ)) (f := F) |>.div hratio one_ne_zero
    have hh := hi.mul hueT
    simp only [div_one, mul_zero] at hh
    apply hh.congr'
    filter_upwards [hTthreshold] with k hk
    change 1 / (u k / s k.1) * (u k / e k) = s k.1 / e k
    rw [one_div, inv_div]
    by_cases he : e k = 0
    · simp [he]
    · field_simp [hk.1.ne', he]
  refine ⟨H, le_max_left _ _, p, T, s, ?_, hrow, hscale, hs, ⟨hbT, heT, hse⟩,
    hwidthp, hwidthT, ?_⟩
  · intro h hh
    have hh' : max H h = H := max_eq_left hh.le
    refine ⟨fun n => ⟨?_, ?_⟩, ?_⟩
    · simp [p, hh']
    · simp [T, hh']
    · simp [s, u, p, hh']
  · intro ε hε
    have hlo := hratio.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))
    filter_upwards [hlo, hTthreshold] with k hk ht j hj hjT
    exact ((lt_div_iff₀ (hscale k.1).1).mp hk).le.trans (ht.2.2 j hj hjT)

theorem consecutiveReturnRecords : LRecordPair.consecutiveReturnRecords_type :=
  consecutiveReturnRecords_conditional effectiveReturnDistancesSeparated smallReturns closestReturnWidth

end YeChenExp
