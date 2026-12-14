import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Lognorm
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Loglaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalGowers
open Filter MeasureTheory
open scoped Topology

namespace LocalUniformity.Lognorm

noncomputable section

open LognormSpec

noncomputable def localNorm_conditional : localNormType := localNorm

noncomputable def dyadicSup_conditional : dyadicSupType := dyadicSup

private def realNorm (r L : ℕ) (x : ℝ) : ℝ :=
  CubeSpec.intervalGowers r ⟨x, (L : ℝ)⟩ (zeroExtend liouville)

private theorem realNorm_eq_of_mem {r L m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1)) :
    realNorm r L x = localNorm r L m := by
  have hm : ⌊x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr (by exact_mod_cast hx)
  have hL : ⌊x + (L : ℝ)⌋ = (m : ℤ) + (L : ℤ) := by
    change ⌊x + ((L : ℤ) : ℝ)⌋ = _
    rw [Int.floor_add_intCast, hm]
  have hEnd : ⌊(m : ℝ) + (L : ℝ)⌋ = (m : ℤ) + (L : ℤ) := by
    change ⌊((m : ℤ) : ℝ) + ((L : ℤ) : ℝ)⌋ = _
    rw [← Int.cast_add, Int.floor_intCast]
  unfold realNorm localNorm CubeSpec.intervalGowers CubeSpec.intervalCubeMean
    CubeSpec.intervalCubes ShortInterval.integers
  simp only [hm, hL, hEnd, Int.floor_natCast]

private theorem liouville_norm_le (n : ℤ) : ‖zeroExtend liouville n‖ ≤ 1 := by
  by_cases hn : 0 < n
  · rw [zeroExtend, ite_eq_left hn, liouville_eq_parity _ (by omega), norm_pow]
    simp
  · simp [zeroExtend, hn]

private theorem localNorm_nonneg {r : ℕ} (hr : 2 ≤ r) (L m : ℕ) :
    0 ≤ localNorm r L m :=
  Real.rpow_nonneg (Box.intervalCube_nonneg (j := r) _ _ (by omega)).2 _

private theorem localNorm_le_one {r : ℕ} (hr : 2 ≤ r) (L m : ℕ) :
    localNorm r L m ≤ 1 := by
  let I : ShortInterval := ⟨(m : ℝ), (L : ℝ)⟩
  let f := zeroExtend liouville
  let S := CubeSpec.intervalCubes r I
  let g (c : ℤ × (Fin r → ℤ)) := CubeSpec.cornerProduct (fun _ => f) c.1 c.2
  have hg (c) : ‖g c‖ ≤ 1 := by
    change ‖∏ ω : CubeVertex r, CubeSpec.conjugateAt ω (f (CubeSpec.position c.1 c.2 ω))‖ ≤ 1
    rw [Complex.norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => by
      unfold CubeSpec.conjugateAt
      split <;> simpa [conjugate] using liouville_norm_le (CubeSpec.position c.1 c.2 ω)
  have hmean : ‖finiteAverage S g‖ ≤ 1 := by
    by_cases hS : S.Nonempty
    · exact (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le hS fun c _ => hg c)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS, finiteAverage]
  change (finiteAverage S g).re ^ ((2 ^ r : ℝ)⁻¹) ≤ 1
  apply Real.rpow_le_one
  · exact (Box.intervalCube_nonneg (j := r) I f (by omega)).2
  · exact (Complex.re_le_norm _).trans hmean
  · positivity

private theorem integral_eq_dyadicSum (r L Y : ℕ) :
    (∫ x in Set.Icc (Y : ℝ) (2 * (Y : ℝ)), realNorm r L x) =
      ∑ m ∈ Finset.Ico Y (2 * Y), localNorm r L m := by
  have hcell (m : ℕ) :
      IntervalIntegrable (realNorm r L) volume (m : ℝ) ((m : ℝ) + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith)]
    exact (integrableOn_congr_fun (fun x hx => realNorm_eq_of_mem hx)
      measurableSet_Ico).2 (integrableOn_const (by simp [Real.volume_Ico]))
  have hle : Y ≤ 2 * Y := by omega
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun m : ℕ => (m : ℝ)) hle
    (fun m _ => by simpa only [Nat.cast_add, Nat.cast_one] using hcell m)
  rw [intervalIntegral.integral_of_le (by exact_mod_cast hle), Nat.cast_mul,
    Nat.cast_ofNat] at hsum
  rw [integral_Icc_eq_integral_Ioc, ← hsum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_of_le (by linarith),
    ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico (fun x hx => realNorm_eq_of_mem hx)]
  simp

private theorem dyadicMean_bounds {r : ℕ} (hr : 2 ≤ r) (L Y : ℕ) :
    0 ≤ dyadicMean r L Y ∧ dyadicMean r L Y ≤ 1 := by
  unfold dyadicMean
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun m _ => localNorm_nonneg hr L m) (by positivity)
  · by_cases hY : Y = 0
    · simp [hY]
    apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hY)).2
    have h := Finset.sum_le_sum (s := Finset.Ico Y (2 * Y))
      (fun m _ => localNorm_le_one hr L m)
    simpa [Nat.card_Ico, show 2 * Y - Y = Y by omega] using h

private theorem dyadicMean_bddAbove {r : ℕ} (hr : 2 ≤ r) (L : ℕ) :
    BddAbove (dyadicMean r L '' Set.Ici L) :=
  ⟨1, by rintro _ ⟨Y, _, rfl⟩; exact (dyadicMean_bounds hr L Y).2⟩

private theorem dyadicSup_nonneg {r : ℕ} (hr : 2 ≤ r) (L : ℕ) : 0 ≤ dyadicSup r L :=
  (dyadicMean_bounds hr L L).1.trans
    (le_csSup (dyadicMean_bddAbove hr L) ⟨L, Set.mem_Ici.mpr le_rfl, rfl⟩)

theorem dyadicVanishes_conditional (mean : LocalGowersSpec.meanLocalGowersStatement) :
    dyadicVanishesStatement := by
  intro r hr
  apply tendsto_order.2
  refine ⟨fun c hc => Eventually.of_forall fun L => hc.trans_le (dyadicSup_nonneg hr L), ?_⟩
  intro c hc
  have hc' : 0 < c / 2 := by positivity
  obtain ⟨X₀, H₀, h⟩ := mean r hr liouville (Or.inl rfl) (c / 2) hc'
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (max X₀ H₀)))] with L hL
  have hL₁ : 0 < L := by omega
  have hL₂ : max X₀ H₀ ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hL)
  have hs : dyadicSup r L ≤ c / 2 := by
    unfold dyadicSup
    refine csSup_le (Set.Nonempty.image _ ⟨L, Set.mem_Ici.mpr le_rfl⟩) ?_
    rintro _ ⟨Y, hY, rfl⟩
    have hY' : (L : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have hsmall := h (Y : ℝ) (L : ℝ) ((le_max_left _ _).trans (hL₂.trans hY'))
      ((le_max_right _ _).trans hL₂) ⟨⟨by exact_mod_cast hL₁, hY'⟩, by positivity⟩
    change (∫ x in Set.Icc (Y : ℝ) (2 * (Y : ℝ)), realNorm r L x) / (Y : ℝ) <
      c / 2 at hsmall
    rw [integral_eq_dyadicSum] at hsmall
    exact hsmall.le
  exact hs.trans_lt (by linarith)


private def blockMass (a b : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹

private def blockSum (u : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico a b, u n / (n : ℝ)

private theorem blockMass_nonneg (a b : ℕ) : 0 ≤ blockMass a b :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- A full doubling block has harmonic mass at least one half. -/
private theorem half_le_blockMass (a : ℕ) (ha : 0 < a) :
    1 / 2 ≤ blockMass a (2 * a) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  calc
    (1 : ℝ) / 2 = ∑ _n ∈ Finset.Ico a (2 * a), (2 * (a : ℝ))⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * a - a = a by omega]
      field_simp
    _ ≤ blockMass a (2 * a) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hn).1
      apply inv_anti₀ (ha'.trans_le hn')
      exact_mod_cast (Finset.mem_Ico.1 hn).2.le

private theorem partial_block_le {u : ℕ → ℝ} {e : ℝ} {a b : ℕ}
    (hu : ∀ n, 0 ≤ u n) (ha : 0 < a) (hb : b ≤ 2 * a)
    (hsmall : ∑ n ∈ Finset.Ico a (2 * a), u n ≤ (a : ℝ) * e) :
    blockSum u a b ≤ e := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  calc
    blockSum u a b ≤ ∑ n ∈ Finset.Ico a b, u n / (a : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hn).1
      exact div_le_div_of_nonneg_left (hu n) ha' hn'
    _ ≤ ∑ n ∈ Finset.Ico a (2 * a), u n / (a : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico le_rfl hb) fun n _ _ => div_nonneg (hu n) ha'.le
    _ ≤ e := by
      rw [← Finset.sum_div]
      exact (div_le_iff₀ ha').2 (by simpa [mul_comm] using hsmall)

/-- Charge full doubling blocks to their harmonic mass and the last partial block to `e`. -/
private theorem weighted_blocks {u : ℕ → ℝ} {e : ℝ} {K : ℕ}
    (hu : ∀ n, 0 ≤ u n) (he : 0 ≤ e) (hK : 0 < K)
    (hsmall : ∀ a, K ≤ a → ∑ n ∈ Finset.Ico a (2 * a), u n ≤ (a : ℝ) * e)
    (a b : ℕ) (ha : K ≤ a) :
    blockSum u a b ≤ 2 * e * blockMass a b + e := by
  suffices ∀ d a b, b - a = d → K ≤ a →
      blockSum u a b ≤ 2 * e * blockMass a b + e from this (b - a) a b rfl ha
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b hd ha
    have ha' : 0 < a := hK.trans_le ha
    by_cases hab : b ≤ 2 * a
    · exact (partial_block_le hu ha' hab (hsmall a ha)).trans
        (le_add_of_nonneg_left (by positivity [blockMass_nonneg a b]))
    · have h₂a : a ≤ 2 * a := by omega
      have h₂b : 2 * a ≤ b := by omega
      have hfirst := partial_block_le hu ha' le_rfl (hsmall a ha)
      have hmass := half_le_blockMass a ha'
      have htail := ih (b - 2 * a) (by omega) (2 * a) b rfl (ha.trans h₂a)
      have hsum : blockSum u a (2 * a) + blockSum u (2 * a) b = blockSum u a b :=
        Finset.sum_Ico_consecutive _ h₂a h₂b
      have hm : blockMass a (2 * a) + blockMass (2 * a) b = blockMass a b :=
        Finset.sum_Ico_consecutive _ h₂a h₂b
      have hcharge : e ≤ 2 * e * blockMass a (2 * a) := by
        nlinarith [mul_nonneg he (sub_nonneg.mpr hmass)]
      rw [← hsum, ← hm]
      linarith

private theorem early_block_le {u : ℕ → ℝ} {K a b : ℕ} (hb : b ≤ K)
    (hu : ∀ n, u n ≤ 1) : blockSum u a b ≤ (K : ℝ) := by
  calc
    blockSum u a b ≤ ∑ _n ∈ Finset.Ico a b, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : n = 0
      · simp [hn]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      apply (div_le_iff₀ (by linarith : 0 < (n : ℝ))).2
      simpa only [one_mul] using (hu n).trans hn'
    _ ≤ (K : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
      exact_mod_cast (Nat.sub_le b a).trans hb

private theorem weighted_range {u : ℕ → ℝ} {e : ℝ} {K : ℕ}
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1) (he : 0 ≤ e) (hK : 0 < K)
    (hsmall : ∀ a, K ≤ a → ∑ n ∈ Finset.Ico a (2 * a), u n ≤ (a : ℝ) * e)
    (a b : ℕ) :
    blockSum u a b ≤ 2 * e * blockMass a b + ((K : ℝ) + e) := by
  have herr : 0 ≤ 2 * e * blockMass a b := by positivity [blockMass_nonneg a b]
  by_cases hb : b ≤ K
  · linarith [early_block_le hb (fun n => (hu n).2) (a := a)]
  by_cases ha : K ≤ a
  · have h := weighted_blocks (fun n => (hu n).1) he hK hsmall a b ha
    linarith [show 0 ≤ (K : ℝ) by positivity]
  have hak : a ≤ K := by omega
  have hkb : K ≤ b := by omega
  have hsum : blockSum u a K + blockSum u K b = blockSum u a b :=
    Finset.sum_Ico_consecutive _ hak hkb
  have hm : blockMass a K + blockMass K b = blockMass a b :=
    Finset.sum_Ico_consecutive _ hak hkb
  have hpre := early_block_le (K := K) (a := a) le_rfl (fun n => (hu n).2)
  have htail := weighted_blocks (fun n => (hu n).1) he hK hsmall K b le_rfl
  have hnon : 0 ≤ 2 * e * blockMass a K := by positivity [blockMass_nonneg a K]
  rw [← hsum, ← hm]
  linarith


private theorem expectation_re (X ω : ℝ) (u : ArithmeticSequence) :
    (LoglawSpec.harmonicExpectation X ω u).re =
      (∑ n ∈ logWindow X ω, (u n).re / (n : ℝ)) / LoglawSpec.harmonicMass X ω := by
  simp only [LoglawSpec.harmonicExpectation, Complex.div_ofReal_re, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]

private theorem logLocalMean_bounds {r : ℕ} (hr : 2 ≤ r) (L A : ℕ)
    (p : ℝ × ℝ) (hp : LogAdmissible p.1 p.2) :
    0 ≤ logLocalMean r L A p ∧ logLocalMean r L A p ≤ 1 := by
  have hmass := (Loglaw.probability p.1 p.2 hp).1
  rw [logLocalMean, expectation_re]
  simp only [Complex.ofReal_re]
  refine ⟨div_nonneg (Finset.sum_nonneg fun n _ => ?_) hmass.le, ?_⟩
  · exact div_nonneg (localNorm_nonneg hr L (A * n)) (by positivity)
  · rw [div_le_iff₀ hmass, one_mul, LoglawSpec.harmonicMass]
    exact Finset.sum_le_sum fun n _ => by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (localNorm_le_one hr L (A * n)) (by positivity)

private theorem eventual_logAdmissible :
    ∀ᶠ p in logWindows, LogAdmissible p.1 p.2 :=
  eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)

private theorem logWindows_neBot : NeBot logWindows := by
  have h : Tendsto (fun ω : ℝ => (ω, ω)) atTop logWindows := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id, tendsto_principal.2 ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with ω hω
    exact ⟨hω, le_rfl⟩
  exact h.neBot

private theorem mass_tendsto :
    Tendsto (fun p : ℝ × ℝ => LoglawSpec.harmonicMass p.1 p.2) logWindows atTop := by
  have hsnd : Tendsto Prod.snd logWindows (atTop : Filter ℝ) :=
    tendsto_comap_iff.1 (show Tendsto id logWindows (comap Prod.snd atTop) from inf_le_left)
  obtain ⟨C, _, hC⟩ := Loglaw.massEstimate
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(Real.tendsto_log_atTop.comp hsnd).eventually_ge_atTop (b + C),
    eventual_logAdmissible] with p hb hp
  have hm := (abs_le.mp (hC p.1 p.2 hp)).1
  change b + C ≤ Real.log p.2 at hb
  linarith

private theorem logLocalMean_le_of_dilation {r L A : ℕ} (hr : 2 ≤ r) {C : ℝ}
    (hC : ∀ (X ω : ℝ) (u : ArithmeticSequence),
      LogAdmissible X ω → OneBounded u →
      ‖LoglawSpec.harmonicExpectation X ω
          (fun n => if A ∣ n then (A : ℂ) * u (n / A) else 0) -
        LoglawSpec.harmonicExpectation X ω u‖ ≤ C / LoglawSpec.harmonicMass X ω)
    {p : ℝ × ℝ} (hp : LogAdmissible p.1 p.2) :
    logLocalMean r L A p ≤ (A : ℝ) * logLocalMean r L 1 p +
      C / LoglawSpec.harmonicMass p.1 p.2 := by
  let u : ArithmeticSequence := fun n => (localNorm r L (A * n) : ℂ)
  let v : ArithmeticSequence := fun n => if A ∣ n then (A : ℂ) * u (n / A) else 0
  have hu : OneBounded u := by
    intro n _
    rw [show ‖u n‖ = localNorm r L (A * n) from Complex.norm_of_nonneg
      (localNorm_nonneg hr L (A * n))]
    exact localNorm_le_one hr L (A * n)
  have hd := hC p.1 p.2 u hp hu
  have hdiff := (Complex.re_le_norm
    (LoglawSpec.harmonicExpectation p.1 p.2 u -
      LoglawSpec.harmonicExpectation p.1 p.2 v)).trans
    (by simpa only [v, norm_sub_rev] using hd)
  rw [Complex.sub_re] at hdiff
  have hv : (LoglawSpec.harmonicExpectation p.1 p.2 v).re ≤
      (A : ℝ) * logLocalMean r L 1 p := by
    rw [logLocalMean, expectation_re, expectation_re]
    simp only [one_mul, Complex.ofReal_re]
    rw [← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Loglaw.probability p.1 p.2 hp).1.le
    apply Finset.sum_le_sum
    intro n _
    by_cases hn : A ∣ n
    · simp [v, u, hn, Nat.mul_div_cancel' hn, Complex.mul_re, mul_div_assoc]
    · simp [v, hn]
      positivity [localNorm_nonneg hr L n]
  change (LoglawSpec.harmonicExpectation p.1 p.2 u).re ≤ _
  linarith

private theorem logLocalMean_one_le {r L : ℕ} (hr : 2 ≤ r) {p : ℝ × ℝ}
    (hp : LogAdmissible p.1 p.2) :
    logLocalMean r L 1 p ≤ 2 * dyadicSup r L +
      ((max 1 L : ℕ) + dyadicSup r L) / LoglawSpec.harmonicMass p.1 p.2 := by
  let a := max 1 (Nat.ceil (p.1 / p.2))
  let b := Nat.floor p.1 + 1
  have hw : logWindow p.1 p.2 = Finset.Ico a b := by
    unfold logWindow a b
    exact (Finset.Ico_add_one_right_eq_Icc _ _).symm
  have hm : LoglawSpec.harmonicMass p.1 p.2 = blockMass a b := by
    rw [LoglawSpec.harmonicMass, hw, blockMass]
  have hp' := (Loglaw.probability p.1 p.2 hp).1
  have hsmall (Y : ℕ) (hY : max 1 L ≤ Y) :
      ∑ n ∈ Finset.Ico Y (2 * Y), localNorm r L n ≤ (Y : ℝ) * dyadicSup r L := by
    have hsup : dyadicMean r L Y ≤ dyadicSup r L :=
      le_csSup (dyadicMean_bddAbove hr L) ⟨Y, Set.mem_Ici.mpr (by omega), rfl⟩
    have hY' : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    simpa only [mul_comm] using (div_le_iff₀ hY').1 hsup
  have h := weighted_range
    (fun n => ⟨localNorm_nonneg hr L n, localNorm_le_one hr L n⟩)
    (dyadicSup_nonneg hr L) (by omega : 0 < max 1 L) hsmall a b
  rw [logLocalMean, expectation_re, hw]
  simp only [one_mul, Complex.ofReal_re]
  change blockSum (localNorm r L) a b / LoglawSpec.harmonicMass p.1 p.2 ≤ _
  rw [← hm] at h
  exact (div_le_div_of_nonneg_right h hp'.le).trans_eq (by
    rw [add_div, mul_div_cancel_right₀ _ hp'.ne'])

theorem logarithmicVanishes_conditional (mean : LocalGowersSpec.meanLocalGowersStatement) :
    logarithmicVanishesStatement := by
  intro r hr A hA
  let _ : NeBot logWindows := logWindows_neBot
  obtain ⟨C, _, hC⟩ := Loglaw.dilation A (by omega)
  have hbnd (L : ℕ) : ∀ᶠ p in logWindows, 0 ≤ logLocalMean r L A p ∧
      logLocalMean r L A p ≤ 1 :=
    eventual_logAdmissible.mono (logLocalMean_bounds hr L A)
  have hlower (L : ℕ) : 0 ≤ limsup (logLocalMean r L A) logWindows :=
    le_limsup_of_frequently_le ((hbnd L).mono fun _ h => h.1).frequently
      ⟨1, (hbnd L).mono fun _ h => h.2⟩
  have hupper (L : ℕ) : limsup (logLocalMean r L A) logWindows ≤
      (2 * (A : ℝ)) * dyadicSup r L := by
    let D : ℝ := (A : ℝ) * ((max 1 L : ℕ) + dyadicSup r L) + C
    have ht : Tendsto (fun p : ℝ × ℝ => D / LoglawSpec.harmonicMass p.1 p.2)
        logWindows (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp mass_tendsto)
    apply le_of_forall_sub_le
    intro δ hδ
    have hδlim : limsup (logLocalMean r L A) logWindows ≤
        2 * (A : ℝ) * dyadicSup r L + δ := by
      apply limsup_le_of_le
        (isCoboundedUnder_le_of_eventually_le logWindows ((hbnd L).mono fun _ h => h.1))
      filter_upwards [eventual_logAdmissible, (tendsto_order.1 ht).2 δ hδ] with p hp hsmall
      have h₁ := logLocalMean_le_of_dilation hr hC hp (L := L)
      have h₂ := mul_le_mul_of_nonneg_left (logLocalMean_one_le hr hp (L := L))
        (show 0 ≤ (A : ℝ) by positivity)
      change D / LoglawSpec.harmonicMass p.1 p.2 < δ at hsmall
      unfold D at hsmall
      rw [add_div, mul_div_assoc] at hsmall
      rw [mul_add] at h₂
      linarith
    linarith
  have hzero : Tendsto (fun L => 2 * (A : ℝ) * dyadicSup r L) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (dyadicVanishes_conditional mean r hr)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero hlower hupper

end
end LocalUniformity.Lognorm

noncomputable def _root_.«LocalUniformity».«Lognorm».«dyadicSup» : _root_.«LocalUniformity».«LognormSpec».«dyadicSupType» :=
  @_root_.«LocalUniformity».«Lognorm».«dyadicSup_conditional»
theorem _root_.«LocalUniformity».«Lognorm».«dyadicVanishes» : _root_.«LocalUniformity».«LognormSpec».«dyadicVanishesStatement» :=
  @_root_.«LocalUniformity».«Lognorm».«dyadicVanishes_conditional» (@_root_.«LocalUniformity».«LocalGowers».«meanLocalGowers»)
noncomputable def _root_.«LocalUniformity».«Lognorm».«localNorm» : _root_.«LocalUniformity».«LognormSpec».«localNormType» :=
  @_root_.«LocalUniformity».«Lognorm».«localNorm_conditional»
theorem _root_.«LocalUniformity».«Lognorm».«logarithmicVanishes» : _root_.«LocalUniformity».«LognormSpec».«logarithmicVanishesStatement» :=
  @_root_.«LocalUniformity».«Lognorm».«logarithmicVanishes_conditional» (@_root_.«LocalUniformity».«LocalGowers».«meanLocalGowers»)
