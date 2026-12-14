import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Sample
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Empirical
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SampleUniform
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.Sample

open ResponsesSpec SampleUniformSpec SampleSpec Classical

noncomputable section

open private entropy_bound sample_with_nets concentration_budget union_bound_budget
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Empirical
open private exp_le_short_power constant_exp_pow_le count_tail
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SampleUniform

theorem controlled_nets.{u} : controlledNetsStatement.{u} := by
  intro ι l t h P k factors J A C E hg hA hC hE
  obtain ⟨F, hF, hnet⟩ := entropy_bound hg k factors J hA hC hE
  exact ⟨F, hF, hnet.mono fun x hx L D₀ D₁ S hL hD hS => hx L D₀ D₁ hL hD S hS⟩

theorem omitted_mass : omittedMassStatement := by
  intro primes m P ν s hband
  have hc : Fintype.card (Inside s) ≤ m := by
    let e : Inside s ≃ Set.range s :=
      Equiv.subtypeEquivRight (fun _ => Classical.not_not)
    rw [Fintype.card_congr e]
    simpa using Fintype.card_range_le s
  calc
    _ ≤ ∑ _q : Inside s, 2 / (primes.card : ℝ) :=
      Finset.sum_le_sum fun q _ => (hband.2 q.val.val q.val.prop).2.2.2.2
    _ = (Fintype.card (Inside s) : ℝ) * (2 / (primes.card : ℝ)) := by simp
    _ ≤ (m : ℝ) * (2 / (primes.card : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by ring

private theorem restrict_net {S : Set IntegerSequence} {N L K : ℕ} {δ : ℝ}
    {center : Fin K → IntegerSequence}
    (hnet : NetSpec.IsInternalNet S (-1) L δ center) (hNL : N ≤ L) :
    NetSpec.IsInternalNet S (-1) N δ center := by
  refine ⟨hnet.1, fun a ha => ?_⟩
  obtain ⟨j, hj⟩ := hnet.2 a ha
  exact ⟨j, fun i => hj ⟨i.val, i.isLt.trans_le hNL⟩⟩

private theorem responseSup_bounds {T : Set IntegerSequence} {f : IntegerSequence → ℂ}
    {U : ℝ} (hU : 0 ≤ U) (hf : ∀ B ∈ T, ‖f B‖ ≤ U) :
    (∀ B ∈ T, ‖f B‖ ≤ sSup ((fun B => ‖f B‖) '' T)) ∧
    0 ≤ sSup ((fun B => ‖f B‖) '' T) ∧ sSup ((fun B => ‖f B‖) '' T) ≤ U := by
  have hb : BddAbove ((fun B => ‖f B‖) '' T) :=
    ⟨U, by rintro _ ⟨B, hB, rfl⟩; exact hf B hB⟩
  refine ⟨fun B hB => le_csSup hb ⟨B, hB, rfl⟩, ?_, ?_⟩
  · by_cases h : T.Nonempty
    · obtain ⟨B, hB⟩ := h
      exact (norm_nonneg _).trans (le_csSup hb ⟨B, hB, rfl⟩)
    · simp [Set.not_nonempty_iff_eq_empty.mp h]
  · exact Real.sSup_le (by rintro _ ⟨B, hB, rfl⟩; exact hf B hB) hU

private theorem responseSup_le_add {T : Set IntegerSequence}
    {f g : IntegerSequence → ℂ} {U ε : ℝ}
    (hU : 0 ≤ U) (hε : 0 ≤ ε) (hg : ∀ B ∈ T, ‖g B‖ ≤ U)
    (he : ∀ B ∈ T, ‖f B - g B‖ ≤ ε) :
    sSup ((fun B => ‖f B‖) '' T) ≤ sSup ((fun B => ‖g B‖) '' T) + ε := by
  have hb := responseSup_bounds hU hg
  exact Real.sSup_le (by
    rintro _ ⟨B, hB, rfl⟩
    exact (norm_le_norm_sub_add (f B) (g B)).trans (by linarith [he B hB, hb.1 B hB]))
    (by linarith [hb.2.1])

private theorem transfer {primes : Finset ℕ} {m N : ℕ} {P D₀ D₁ ξ ρ : ℝ}
    {ν : ℕ → ℝ} {rs : Residues primes} {Wc : ℕ → ℝ}
    {a b a' : Rows primes} {s : Sample primes m}
    {tests : (q : Label primes) → Fin q.val → Set IntegerSequence}
    (hband : QuantSpec.PrimeBandLaw P primes ν) (hqN : ∀ q : Label primes, q.val ≤ N)
    (hD₀ : 1 ≤ D₀) (hD₁ : 1 ≤ D₁) (hξ : 0 < ξ) (he : 5 * ξ ≤ massConstant * D₀ * D₁)
    (hW : ClippedWeight N D₀ Wc) (hc : Count N ν rs D₁)
    (ha : ∀ p, OneBoundedOnIntegers (a p)) (hT : ∀ q r, ∀ B ∈ tests q r, OneBoundedOnIntegers B)
    (hb : ∀ q, b q ∈ tests q (rs q))
    (happrox : ∀ q, absent s q → ∀ r : Fin q.val, ∀ B ∈ tests q r,
      ‖empiricalResponse N s rs Wc a' q r B - response N ν rs Wc a q r B‖ ≤ 5 * ξ)
    (hdisc : |discrepancy N ν s rs Wc a' D₀ D₁ tests| ≤ ξ)
    (homit : (2 * (m : ℝ) / primes.card) * (massConstant * D₀ * D₁) + 11 * ξ ≤ ρ / 2)
    (hpair : ρ ≤ ‖offDiagonal N ν rs Wc a b‖) :
    ρ / 2 ≤ allResidueMean N ν rs Wc a tests := by
  let U := massConstant * D₀ * D₁
  have hU : 0 ≤ U := by dsimp [U, massConstant]; positivity
  let F (q : Label primes) (r : Fin q.val) := responseSup N ν rs Wc a q r (tests q r)
  let Z (q : Label primes) (r : Fin q.val) := clippedResponse N s rs Wc a' D₀ D₁ q r (tests q r)
  let avg (q : Label primes) (f : Fin q.val → ℝ) := (q.val : ℝ)⁻¹ * ∑ r, f r
  let w (q : Label primes) := ν q.val
  have hw (q : Label primes) : 0 ≤ w q := hband.1.1 _ q.prop
  have hmass : ∑ q : Label primes, w q = 1 :=
    (Finset.sum_coe_sort primes ν).trans hband.1.2
  have hnorm (q : Label primes) (r : Fin q.val) (B) (hB : B ∈ tests q r) :
      ‖response N ν rs Wc a q r B‖ ≤ U :=
    (Responses.norm_response_le_absoluteMass primes N ν rs Wc a q r B).trans
      (Responses.absoluteMass_le primes N ν rs Wc a q r B D₀ D₁ (hqN q)
        (by positivity) (by positivity) hband.1.1 hW hc ha (hT q r B hB))
  have hF (q : Label primes) (r : Fin q.val) : 0 ≤ F q r :=
    (responseSup_bounds hU (hnorm q r)).2.1
  have hclose (q : Outside s) (r : Fin q.val.val) :
      F q.val r ≤ Z q.val r + 5 * ξ ∧ Z q.val r ≤ F q.val r + 5 * ξ := by
    let g := empiricalResponse N s rs Wc a' q.val r
    let f := response N ν rs Wc a q.val r
    have hg (B) (hB : B ∈ tests q.val r) : ‖g B‖ ≤ U + 5 * ξ :=
      (norm_le_norm_sub_add (g B) (f B)).trans (by
        linarith [happrox q.val q.prop r B hB, hnorm q.val r B hB])
    have hz : Z q.val r = sSup ((fun B => ‖g B‖) '' tests q.val r) := by
      unfold Z clippedResponse
      apply min_eq_right
      have hu := (responseSup_bounds (by linarith : 0 ≤ U + 5 * ξ) hg).2.2
      change 5 * ξ ≤ U at he
      calc
        _ ≤ U + 5 * ξ := hu
        _ ≤ 4 * massConstant * D₀ * D₁ := by dsimp [U] at *; linarith
    rw [hz]
    exact ⟨responseSup_le_add (by linarith : 0 ≤ U + 5 * ξ) (by positivity) hg
        (fun B hB => by simpa only [norm_sub_rev] using happrox q.val q.prop r B hB),
      responseSup_le_add hU (by positivity) (hnorm q.val r) (happrox q.val q.prop r)⟩
  have havg (q : Outside s) : avg q.val (Z q.val) ≤ avg q.val (F q.val) + 5 * ξ := by
    have hq : (q.val.val : ℝ) ≠ 0 := by
      exact_mod_cast (hband.2 q.val.val q.val.prop).1.ne_zero
    calc
      _ ≤ (q.val.val : ℝ)⁻¹ * ∑ r : Fin q.val.val, (F q.val r + 5 * ξ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => (hclose q r).2) (by positivity)
      _ = _ := by
        simp [avg, Finset.sum_add_distrib, mul_add, ← mul_assoc, hq]
  have hsplit (f : Label primes → ℝ) :
      (∑ q : Outside s, f q.val) + (∑ q : Inside s, f q.val) = ∑ q, f q :=
    Fintype.sum_subtype_add_sum_subtype (absent s) f
  have hwout : ∑ q : Outside s, w q.val ≤ 1 := by
    have hi : 0 ≤ ∑ q : Inside s, w q.val := Finset.sum_nonneg fun q _ => hw q.val
    linarith [hsplit w, hmass]
  have houtConst : (∑ q : Outside s, w q.val) * (5 * ξ) ≤ 5 * ξ := by
    simpa using mul_le_mul_of_nonneg_right hwout (show 0 ≤ 5 * ξ by positivity)
  have hdisc' := (le_abs_self _).trans hdisc
  change (∑ q : Outside s, w q.val * (Z q.val (rs q.val) - avg q.val (Z q.val))) ≤ ξ at hdisc'
  simp only [mul_sub, Finset.sum_sub_distrib] at hdisc'
  have hobs : ∑ q : Outside s, w q.val * ‖response N ν rs Wc a q.val (rs q.val) (b q.val)‖ ≤
      (∑ q : Outside s, w q.val * Z q.val (rs q.val)) + 5 * ξ := by
    calc
      _ ≤ ∑ q : Outside s, w q.val * (Z q.val (rs q.val) + 5 * ξ) := by
        apply Finset.sum_le_sum
        intro q _
        exact mul_le_mul_of_nonneg_left
          (((responseSup_bounds hU (hnorm q.val (rs q.val))).1 _ (hb q.val)).trans
            (hclose q (rs q.val)).1) (hw q.val)
      _ ≤ _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        linarith
  have hmean : ∑ q : Outside s, w q.val * avg q.val (Z q.val) ≤
      allResidueMean N ν rs Wc a tests + 5 * ξ := by
    calc
      _ ≤ ∑ q : Outside s, w q.val * (avg q.val (F q.val) + 5 * ξ) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (havg q) (hw q.val)
      _ ≤ _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        have hs := hsplit (fun q => w q * avg q (F q))
        have hi : 0 ≤ ∑ q : Inside s, w q.val * avg q.val (F q.val) :=
          Finset.sum_nonneg fun q _ =>
            mul_nonneg (hw q.val) (mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => hF q.val r))
        change _ + _ = allResidueMean N ν rs Wc a tests at hs
        linarith
  have hin : ∑ q : Inside s, w q.val * ‖response N ν rs Wc a q.val (rs q.val) (b q.val)‖ ≤
      (2 * (m : ℝ) / primes.card) * U := calc
    _ ≤ ∑ q : Inside s, w q.val * U := Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left (hnorm q.val (rs q.val) _ (hb q.val)) (hw q.val)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (omitted_mass P ν s hband) hU
  have hp : ρ ≤ ∑ q : Label primes, w q * ‖response N ν rs Wc a q (rs q) (b q)‖ := by
    refine hpair.trans ((norm_sum_le _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun q _ => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw q)]
  rw [← hsplit] at hp
  change (2 * (m : ℝ) / primes.card) * U + 11 * ξ ≤ ρ / 2 at homit
  linarith

set_option maxHeartbeats 750000 in
theorem sampling.{u} : samplingStatement.{u} := by
  intro ι l t h P X primes ν A C c J hscale hA hC hc E hE
  obtain ⟨hg, C₀, hC₀, hscale⟩ := hscale
  obtain ⟨b, hb, hlogP⟩ := Quant.log_powers_qBound l t h P hg 1
  let G := max (A + 1) (max C (max C₀ (max b E)))
  have hGA : A + 1 ≤ G := le_max_left ..
  have hGC : C ≤ G := (le_max_left ..).trans (le_max_right ..)
  have hGC₀ : C₀ ≤ G := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hGb : b ≤ G := (le_max_left ..).trans ((le_max_right ..).trans
    ((le_max_right ..).trans (le_max_right ..)))
  have hGE : E ≤ G := (le_max_right ..).trans ((le_max_right ..).trans
    ((le_max_right ..).trans (le_max_right ..)))
  have hG : 1 ≤ G := by linarith
  have hsmall := (Quant.comparison_length l t h P hg).eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hg.2.1, hscale, hlogP, hsmall,
    exp_le_short_power hg (G + 1) (1 / 8) (by norm_num),
    hg.1.eventually_ge_atTop (max 2061 (max (1 + 4 / c) (max (2 / c) (2 * ((J : ℝ) + 2)))))]
    with x hx hscale hlogP hsmall hshort ht
  have ht0 : (2061 : ℝ) ≤ t x := (le_max_left ..).trans ht
  have ht1 : 1 ≤ t x := by linarith
  have htx : 0 < t x := by linarith
  let Q := Real.exp (t x ^ G)
  let R := h x ^ (1 / 8 : ℝ)
  let M : ℕ := (primes x).card
  let m := sampleSize (P x) (h x)
  let ρ := Real.exp (-(t x ^ A))
  let ξ := ρ / 1000
  have hQt : t x ≤ Q := calc
    _ ≤ t x ^ G := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 hG
    _ ≤ _ := by linarith [Real.add_one_le_exp (t x ^ G)]
  have hQ : 16 ≤ Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hQR : 2048 * Q ^ 12 ≤ R :=
    (constant_exp_pow_le ht1 (by linarith : 0 ≤ G) (by norm_num : (0 : ℝ) ≤ 2048) 12
      (by norm_num; linarith)).trans hshort
  have hpowR : Q ^ 12 ≤ R := le_trans (by nlinarith [pow_nonneg hQ0.le 12]) hQR
  have hQleR : Q ≤ R := by
    have h : Q ≤ Q ^ 12 := by simpa using pow_le_pow_right₀ hQ1 (show 1 ≤ (12 : ℕ) by decide)
    exact h.trans hpowR
  have hR0 : 0 < R := hQ0.trans_le hQleR
  have hR1 : 1 ≤ R := hQ1.trans hQleR
  have hR4 : 4 ≤ R := by linarith
  have hBR : 2 * ((J : ℝ) + 2) ≤ R :=
    ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ht))).trans
      (hQt.trans hQleR)
  have hR8 : R ^ 8 = h x := by
    dsimp [R]
    rw [← Real.rpow_mul_natCast (by linarith [hx.1] : 0 ≤ h x)]
    norm_num
  have hhP : h x ≤ P x := by
    simpa using (div_le_iff₀ (zero_lt_one.trans hx.2)).mp hsmall
  have hmR : (m : ℝ) ≤ P x / R ^ 4 := by
    have heq : h x ^ (-(1 / 2 : ℝ)) = (R ^ 4)⁻¹ := by
      dsimp [R]
      rw [Real.rpow_neg (by linarith [hx.1] : 0 ≤ h x),
        ← Real.rpow_mul_natCast (by linarith [hx.1] : 0 ≤ h x)]
      norm_num
    exact (Nat.floor_le (mul_nonneg (by linarith [hx.2] : 0 ≤ P x)
      (Real.rpow_nonneg (by linarith [hx.1]) _))).trans_eq (by rw [heq, div_eq_mul_inv])
  have hhQ : Q ^ 12 ≤ h x ^ (1 / 2 : ℝ) := by
    have heq : R ^ 4 = h x ^ (1 / 2 : ℝ) := by
      dsimp [R]
      rw [← Real.rpow_mul_natCast (by linarith [hx.1] : 0 ≤ h x)]
      norm_num
    rw [← heq]
    exact hpowR.trans (by simpa using pow_le_pow_right₀ hR1 (show 1 ≤ (4 : ℕ) by decide))
  have hξ0 : 0 < ξ := by dsimp [ξ, ρ]; positivity
  have hξ1 : ξ ≤ 1 := by
    have he : ρ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    dsimp [ξ]
    linarith
  have hξQ : ξ⁻¹ ≤ Q := by
    dsimp [ξ, ρ, Q]
    rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1000), ← Real.exp_add]
    rw [Real.exp_le_exp]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le ht1 hGA)
    rw [Real.rpow_add htx, Real.rpow_one]
    have hl := Real.log_le_sub_one_of_pos (x := 1000) (by norm_num)
    have ha := Real.one_le_rpow ht1 hA.le
    nlinarith [mul_nonneg (show 0 ≤ t x - 1001 by linarith) (show 0 ≤ t x ^ A - 1 by linarith)]
  have hexpQ (e : ℝ) (he : e ≤ G) : Real.exp (t x ^ e) ≤ Q :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht1 he)
  have hPlog : Real.log (P x) ≤ Q := by
    rw [Real.rpow_one] at hlogP
    exact ((le_abs_self _).trans hlogP).trans (hexpQ b hGb)
  have hPmass : P x ≤ (M : ℝ) * Q := by
    have hPM : P x ≤ (M : ℝ) * Real.exp (t x ^ C₀) := by
      rw [← div_inv_eq_mul, ← Real.exp_neg]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr hscale.2.2.2
    exact hPM.trans (mul_le_mul_of_nonneg_left (hexpQ C₀ hGC₀) (by positivity))
  have hband := hscale.2.2.1
  have hM0 : (0 : ℝ) < M :=
    (mul_pos (zero_lt_one.trans hx.2) (Real.exp_pos _)).trans_le hscale.2.2.2
  have hMlog : Real.log (M : ℝ) ≤ 2 * R := by
    have hsub : primes x ⊆ Finset.Icc 1 ⌊2 * P x⌋₊ := fun p hp =>
      Finset.mem_Icc.mpr ⟨(hband.2 p hp).1.one_le, Nat.le_floor (hband.2 p hp).2.2.1⟩
    have hcard : M ≤ ⌊2 * P x⌋₊ := by simpa [M] using Finset.card_le_card hsub
    have hcard' : (M : ℝ) ≤ 2 * P x :=
      ((Nat.cast_le (α := ℝ)).mpr hcard).trans (Nat.floor_le (by linarith [hx.2]))
    refine (Real.log_le_log hM0 hcard').trans ?_
    rw [Real.log_mul (by norm_num) (by linarith [hx.2])]
    linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num), hPlog.trans hQleR]
  intro L K H D₀ D₁ S T center test hL hD hS hT
  dsimp only
  intro hcenter htest hK hH Wc tests htests
  change NetSpec.IsInternalNet S (-1) L (mesh D₀ D₁ ξ) center at hcenter
  change NetSpec.IsInternalNet T (-1) L (mesh D₀ D₁ ξ) test at htest
  have hD' : CutoffBounds D₀ D₁ Q :=
    ⟨hD.1, hD.2.1.trans (hexpQ C hGC), hD.2.2.1, hD.2.2.2.trans (hexpQ C hGC)⟩
  have hD₀ : 0 < D₀ := by linarith [hD.1]
  have hD₁ : 0 < D₁ := by linarith [hD.2.2.1]
  have hDprod : 1 ≤ D₀ * D₁ := one_le_mul_of_one_le_of_one_le hD.1 hD.2.2.1
  have hξmass : 5 * ξ ≤ massConstant * D₀ * D₁ := by
    have he : ρ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    dsimp [ξ, massConstant]
    linarith
  let B := exceptional m L (ν x) Wc tests center D₀ D₁ ξ
  change (residueMeasure (primes x)).real B ≤ _ ∧ _
  have hLlog : Real.log (L : ℝ) ≤ J * R := by
    by_cases hzero : L = 0
    · simp [hzero, mul_nonneg (Nat.cast_nonneg J) hR0.le]
    have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
    refine (Real.log_le_log hL0 hL).trans ?_
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (hPlog.trans hQleR) (by positivity)
  have htail : P x / R ≤ (M : ℝ) * ξ ^ 2 / (2048 * (D₀ * D₁) ^ 2) := by
    have hden : 2048 * (D₀ * D₁) ^ 2 * ξ⁻¹ ^ 2 * Q ≤ R := calc
      _ ≤ 2048 * (Q * Q) ^ 2 * Q ^ 2 * Q := by gcongr <;> first | exact hD'.2.1 | exact hD'.2.2.2
      _ = 2048 * Q ^ 7 := by ring
      _ ≤ 2048 * Q ^ 12 := by
        gcongr
        norm_num
      _ ≤ _ := hQR
    let V := (M : ℝ) * ξ ^ 2 / (2048 * (D₀ * D₁) ^ 2)
    have hcancel : V * (2048 * (D₀ * D₁) ^ 2 * ξ⁻¹ ^ 2 * Q) = (M : ℝ) * Q := by
      dsimp [V]
      field_simp
    apply (div_le_iff₀ hR0).mpr
    exact hPmass.trans (hcancel ▸ mul_le_mul_of_nonneg_left hden (by dsimp [V]; positivity))
  refine ⟨(SampleUniform.union (primes x) (P x) (ν x) hband m L K center Wc
    tests D₀ D₁ ξ hD.1 hD.2.2.1 hξ0 hξ1).trans ?_, ?_⟩
  · unfold tail
    refine count_tail hR4 hBR (hR8.trans_le hhP) hmR htail ?_ hLlog hMlog
      (hK.trans ((hexpQ C hGC).trans hQleR))
    exact (by linarith [Real.add_one_le_exp (t x ^ E)] : t x ^ E ≤ Real.exp (t x ^ E)).trans
      ((hexpQ E hGE).trans hQleR)
  intro n rs hgood
  let N := n.val + 1
  intro hlen hW hcount a ha
  have hNL : N ≤ L := n.isLt
  have hcQ : 1 + 4 / c ≤ Q :=
    ((le_max_left ..).trans ((le_max_right ..).trans ht)).trans hQt
  have hqN (q : Label (primes x)) : q.val ≤ N := by
    have hc2 : 2 ≤ c * h x := by
      rw [mul_comm]
      apply (div_le_iff₀ hc).mp
      have hh : R ≤ h x := by
        rw [← hR8]
        simpa using pow_le_pow_right₀ hR1 (show 1 ≤ (8 : ℕ) by decide)
      exact (((le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ht))).trans
        (hQt.trans hQleR)).trans hh
    exact (Nat.cast_le (α := ℝ)).mp <| calc
      _ ≤ 2 * P x := (hband.2 _ q.prop).2.2.1
      _ ≤ (c * h x) * P x := mul_le_mul_of_nonneg_right hc2 (by linarith [hx.2])
      _ ≤ _ := by rwa [mul_assoc]
  obtain ⟨hm, hexponent⟩ := concentration_budget hx.2 hx.1 hc hhP hQ hcQ hhQ hD' hξ0 hξ1 hξQ
  have hunion := union_bound_budget (primes := primes x) hx.2 hQ hPlog
    (fun p hp => ⟨(hband.2 p hp).1, (hband.2 p hp).2.2.1⟩) (hH.trans (hexpQ C hGC))
  obtain ⟨s, j, b', hb', hgrid, hap⟩ := sample_with_nets
    (ε := ξ) (δ := mesh D₀ D₁ ξ)
    (zero_lt_one.trans hx.2) (zero_lt_one.trans hx.1) hc hlen hband hqN hD.1 hD.2.2.1
    hξ0 (by linarith) rfl hW hcount hS hT ha hm (restrict_net hcenter hNL)
    (restrict_net htest hNL) hexponent hunion
  have hnetRows (v : Fin m) : netRows s center j (s v) = b' (s v) :=
    SampleUniform.netRows_eq_of_sampled s center j (s v) (fun h => h ⟨v, rfl⟩)
      (b' (s v)) (fun w hw => (hb' w).symm.trans (congrArg b' hw))
  have hresp (q : Label (primes x)) (r : Fin q.val) (f : IntegerSequence) :
      empiricalResponse N s rs (Wc n) (netRows s center j) q r f =
        empiricalResponse N s rs (Wc n) b' q r f :=
    Responses.empiricalResponse_congr _ _ N s rs rs (netRows s center j) b' (Wc n) q r f
      (fun _ => rfl) hnetRows
  have hap' (q : Label (primes x)) (hq : absent s q) (r : Fin q.val) (f) (hf : f ∈ T) :
      ‖empiricalResponse N s rs (Wc n) (netRows s center j) q r f -
        response N (ν x) rs (Wc n) a q r f‖ ≤ 5 * ξ := by
    rw [hresp]
    exact (hap q hq r).2 f hf
  refine ⟨⟨s, j, hgrid, fun q hq r => ⟨(hap q hq r).1, hap' q hq r⟩⟩, ?_⟩
  have hdisc : |discrepancy N (ν x) s rs (Wc n) (netRows s center j) D₀ D₁ (tests n)| ≤ ξ :=
    le_of_not_gt fun h => hgood ⟨n, s, j, h⟩
  have homit : (2 * (m : ℝ) / M) * (massConstant * D₀ * D₁) ≤ ξ := by
    have hmM : (m : ℝ) / M ≤ Q / R ^ 4 := by
      apply (div_le_div_iff₀ hM0 (by positivity)).mpr
      have hmR' := (le_div_iff₀ (by positivity : 0 < R ^ 4)).mp hmR
      simpa [mul_comm] using hmR'.trans hPmass
    calc
      _ = 4 * ((m : ℝ) / M) * D₀ * D₁ := by unfold massConstant; ring
      _ ≤ 4 * (Q / R ^ 4) * Q * Q := by gcongr <;> first | exact hD'.2.1 | exact hD'.2.2.2
      _ = 4 * Q ^ 3 / R ^ 4 := by ring
      _ ≤ Q⁻¹ := by
        apply (div_le_iff₀ (by positivity)).mpr
        have hmul : 4 * Q ^ 4 ≤ R ^ 4 := calc
          _ ≤ Q ^ 5 := by
            rw [pow_succ Q 4, mul_comm (Q ^ 4) Q]
            exact mul_le_mul_of_nonneg_right (by linarith only [hQ]) (pow_nonneg hQ0.le 4)
          _ ≤ Q ^ 12 := pow_le_pow_right₀ hQ1 (by decide)
          _ ≤ R := hpowR
          _ ≤ _ := by simpa using pow_le_pow_right₀ hR1 (show 1 ≤ (4 : ℕ) by decide)
        have hh' := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hQ0.le)
        convert hh' using 1
        field_simp
      _ ≤ ξ := by rwa [inv_le_comm₀ hQ0 hξ0]
  intro b hb hpair
  exact transfer hband hqN hD.1 hD.2.2.1 hξ0 hξmass hW hcount
    (fun p => hS _ (ha p)) (fun q r B hB => hT B (htests n q r hB)) hb
    (fun q hq r B hB => hap' q hq r B (htests n q r hB)) hdisc
    (by
      change (2 * (m : ℝ) / M) * (massConstant * D₀ * D₁) + 11 * ξ ≤ ρ / 2
      change (2 * (m : ℝ) / M) * (massConstant * D₀ * D₁) ≤ ρ / 1000 at homit
      change (2 * (m : ℝ) / M) * (massConstant * D₀ * D₁) + 11 * (ρ / 1000) ≤ ρ / 2
      have hρ : 0 < ρ := Real.exp_pos _
      linarith only [homit, hρ]) hpair

end
end LocalUniformity.Sample
