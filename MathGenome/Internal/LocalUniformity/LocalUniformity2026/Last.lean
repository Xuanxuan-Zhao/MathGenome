import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Last
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.BinStep
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Loc8
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dil
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.Coprime.Lemmas

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonSpectrum
open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace LocalUniformity.Last

open LastSpec BinStepSpec DownSpec TerminalDataSpec SpScaleSpec Loc8Spec
open Bands

noncomputable section

universe u v

private theorem terminalAdmissible_bounds {T : TerminalParameters}
    (hT : IsAdmissible T) : 1 < T.b₁ ∧ 0 < T.B ∧ 10 * T.B₁ + 2 ≤ K T := by
  rcases hT with ⟨hbg, hC, _, hb₁, _, h₁, h₂, h₃, _, _, _, _, _⟩
  have hG : 0 < G₀ T.C := by unfold G₀; linarith
  have hrho : 0 ≤ rho := by
    unfold rho WidthSpec.rho0 WidthSpec.delta
    norm_num
  have hfrac : 0 ≤ 100 * (G₀ T.C + T.C + 10) / rho :=
    div_nonneg (by linarith) hrho
  have hb : 1 < T.b₁ := by linarith
  exact ⟨hb, by linarith, by unfold K; linarith⟩

theorem terminalSpectrum_conditional
    (main : CommonSpectrumSpec.commonSpectrumStatement.{u,v}) :
    terminalSpectrumStatement.{u,v} := by
  intro D k Δ hD hΔ
  obtain ⟨bg, C, C₁, hbg, hC, hC₁, hs⟩ := main D k Δ hD hΔ
  refine ⟨bg, C, C₁, hbg, hC, hC₁, ?_⟩
  intro Cpieces dim hp hd N M basis F hF T hT hb X Y h P ν r α hdata hinput
  obtain ⟨_, ⟨hX, hY, E₀, E, _, hE, hsize⟩, hw⟩ := hdata
  have hL : ∀ᶠ j in atTop, 1 < L (X j) := Real.tendsto_log_atTop.comp hX |>.eventually_gt_atTop 1
  have hscale : SpecdefSpec.IsTerminalScale atTop T.B₁ X Y h := by
    refine ⟨hX, hY, E, hE, ?_⟩
    filter_upwards [hL, hinput, hsize] with j hLj hj hhi
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hLj.le (terminalAdmissible_bounds hT).2.2).trans
      hj.2.1, hhi.2⟩
  have hr : ∀ᶠ j in atTop, OneBounded (r j) ∧
      SpDivideSpec.PrimeRelation (SpecdefSpec.logPrimeBand (X j) T.b₁ T.B₁) (r j) (α j) := by
    filter_upwards [hL, hinput] with j hj h
    refine ⟨h.1.1, ?_⟩
    intro p hp
    obtain ⟨hprime, _, hp⟩ := (mem_completePrimeBand _ _ _).mp hp
    exact h.1.2 p hprime (hp.trans (Real.rpow_le_rpow_of_exponent_le hj.le
      (by have h₁ := hT.2.2.2.2.2.2.1; have h₂ := hT.2.2.2.2.2.2.2.1; linarith)))
  have ht : ∀ᶠ j in atTop, 2 ≤ tStar (X j) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp hX))).eventually_ge_atTop 2
  have hinput' : ∀ᶠ j in atTop, (spectralEnvelope 2 (X j))⁻¹ ≤
      ∫ y in Icc ((1 / 2 : ℝ) * Y j) (4 * Y j),
        hullCorrelation F (W T (X j) (P j) (ν j)) (r j) (movingWindow true (Y j) (h j) y) / y := by
    filter_upwards [ht, hinput] with j hj h
    have he : (tStar (X j)) ^ (1 / 4 : ℝ) + 1 ≤ (tStar (X j)) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      have hmono := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ tStar (X j))
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rw [Real.rpow_one] at hmono
      nlinarith
    calc
      _ ≤ Real.exp (-(tStar (X j) ^ (1 / 4 : ℝ)) - 1) := by
        rw [spectralEnvelope, ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (-(tStar (X j) ^ (1 / 4 : ℝ))) / 2 := by
        rw [sub_eq_add_neg, Real.exp_add, div_eq_mul_inv, Real.exp_neg 1]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]))
          (Real.exp_nonneg _)
      _ ≤ _ := by simpa only [TerminalBias, div_eq_mul_inv, one_mul, mul_comm (Y j)] using h.2.2
  obtain ⟨c, lo, hi, llo, lhi, err, hc, hlo, hhi, hllo, hlhi, he, hs⟩ :=
    hs Cpieces (by exact_mod_cast hp) dim hd N M basis F hF X Y h P ν T.aStar T.b₁ T.B₁ T.sStar
      (some (T.b₂, T.B)) hb hw hscale r α hr true (1 / 2) 4 2
      (by norm_num) (by norm_num) (by norm_num) hinput'
  refine ⟨c, lo, hi, llo, lhi, err, by linarith, hlo, hhi, hllo, hlhi, he, ?_⟩
  apply hs.mono
  intro j hj
  unfold CommonSpectrumSpec.HasCommonSpectrumReal at hj
  rw [Real.rpow_natCast] at hj
  exact hj
open private pullSample pullSample_mem from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Down
open private sampled_dilation scale_location_restrict pairing_integrand_measurable
  pairing_integrand_integrable location_integral_range mem_bin stage_primes_subset
  stage_ends band_primes from MathGenome.Internal.LocalUniformity.LocalUniformity2026.BinStep

private theorem unitTest_divide {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} {F : M.Quotient → ℂ}
    {θ Y A B : ℝ} {b : Representative} {d : ℕ} (hd : 0 < d)
    (hb : isUnitTest F θ Y 1 1 A B b) :
    isUnitTest F θ (Y / d) 1 1 A B (dilatedTest b d) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨fun n => (hb.1 _).comp (measurable_const.mul measurable_id), ?_, ?_⟩
  · intro y hy n hn
    apply hb.2.1 _ _ _ ((Down.scaledMem θ y d n hd).mp hn)
    intro hz
    apply hy
    simp only [QuantSpec.locationRange, levelScale, pow_zero, mul_one, mem_Icc] at hz ⊢
    constructor
    · rw [← mul_div_assoc]
      exact (div_le_iff₀ hd').mpr (by simpa [mul_comm] using hz.1)
    · rw [← mul_div_assoc]
      exact (le_div_iff₀ hd').mpr (by simpa [mul_comm] using hz.2)
  · intro y hy
    have he : pullSample θ y d hd 1 (sampleOn (window θ ((d : ℝ) * y)) (b ((d : ℝ) * y))) =
        sampleOn (window θ y) (dilatedTest b d y) := by
      funext n
      change (1 : ℂ) * b ((d : ℝ) * y) ((d : ℤ) * n) = _
      rw [one_mul]
      rfl
    rw [← he]
    exact pullSample_mem F θ y d hd 1 (by simp) _ (hb.2.2 _ (mul_pos hd' hy))

private theorem divisor_change (θ : ℝ) (d : ℕ) (hd : 0 < d)
    (W : ℕ → ℝ) (r : ArithmeticSequence) (a : ℂ) (b : Representative)
    (hb : measurableRepresentative b)
    (hW : ∀ n, W (d * n) = W n)
    (hr : ∀ n > 0, r (d * n) = a * r n) :
    correlation θ (fun n => W n * (if d ∣ n then (d : ℝ) else 0)) r b =
      a * correlation θ W r (dilatedTest b d) := by
  let g := pairingIntegrand θ (fun n => W n.toNat *
    (if d ∣ n.toNat then (d : ℝ) else 0)) (fun _ => zeroExtend r) b
  let μ := QuantSpec.locationMeasure.restrict (Ioi 0)
  have hm : Measurable g := pairing_integrand_measurable θ _ _ b (fun _ => measurable_const) hb
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmap := scale_location_restrict _ hd'
  change (∫ y, g y ∂μ) = a * _
  have hmeas : Measurable (fun y : ℝ => (d : ℝ) * y) := measurable_const.mul measurable_id
  rw [← show Measure.map (fun y : ℝ => (d : ℝ) * y) μ = μ from hmap,
    integral_map hmeas.aemeasurable hm.aestronglyMeasurable]
  change (∫ y in Ioi 0, g ((d : ℝ) * y) ∂QuantSpec.locationMeasure) = _
  rw [correlation, pairing, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change g ((d : ℝ) * y) = a * _
  have hh := sampled_dilation θ y d hd hy W (fun _ => 1) r a b
    (fun n => ⟨hW n, rfl⟩) hr
  rw [← show _ = g ((d : ℝ) * y) from by simpa only [mul_one] using hh]
  unfold pairingIntegrand ShortInterval.average
  simp only [Complex.ofReal_one, mul_one, dilatedTest, conjugate, star_mul, star_star,
    div_eq_mul_inv]
  rw [← mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  ring

open private hullCorrelation_eq measurable_atomCorrelation atomCorrelation_bounds
  terminalWeight_nonneg spectral_sq_le_logPower atomCorrelation correlationSum_le from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Loc8

private theorem hull_bound {N : NilpotentLieGroup.{u,v}} {k dim : ℕ}
    {M : FilteredNilmanifold N k} {basis : AdaptedIntegralBasis M dim}
    {F : M.Quotient → ℂ} (hF : AtomSpec.IsFixedObservable basis F)
    {T : TerminalParameters} {X P : ℝ} {ν : ℕ → ℝ}
    (hν : IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) ν)
    {r : ArithmeticSequence} (hr : OneBounded r)
    {θ Y : ℝ} (hθ : 0 < θ) (hY : 0 < Y) {b : Representative}
    (hb : isUnitTest F θ Y 1 1 (1 / 2) 4 b) :
    ‖correlation θ (W T X P ν) r b‖ ≤
      ∫ y in Icc (Y / 2) (4 * Y),
        hullCorrelation F (W T X P ν) r (movingWindow true Y (θ * Y) y) / y := by
  let V := W T X P ν
  let A := Y / 2
  let B := 4 * Y
  let g := pairingIntegrand θ (fun n => V n.toNat) (fun _ => zeroExtend r) b
  have hA : 0 < A := by dsimp [A]; positivity
  have hpos : Icc A B ⊆ Ioi (0 : ℝ) := fun y hy => hA.trans_le hy.1
  have hs : supportedOn θ b (Icc A B) := by
    simpa [A, B, QuantSpec.locationRange, levelScale, div_eq_mul_inv, mul_comm] using hb.2.1
  have hrest : correlation θ V r b = ∫ y in Icc A B, g y ∂QuantSpec.locationMeasure := by
    apply Down.pairingRestrict _ _ _ _ _ measurableSet_Icc hpos
    intro y _ hy
    unfold pairingIntegrand ShortInterval.average
    rw [Finset.sum_eq_zero (fun n hn => by simp [hs y hy n hn, conjugate]), zero_div]
  have hw : ∀ n, 0 ≤ SpecdefSpec.intervalWeight V n :=
    terminalWeight_nonneg (X := X) (s := T.sStar) (b := T.b₁) (B := T.B₁)
      (second := some (T.b₂, T.B)) hν
  have hwin (y : ℝ) : movingWindow true Y (θ * Y) y = window θ y := by
    unfold movingWindow window
    congr 1
    simp [← mul_assoc, hY.ne', mul_comm y θ]
  have hpoint y (hy : y ∈ Icc A B) :
      ‖g y‖ ≤ hullCorrelation F V r (window θ y) := by
    let I := window θ y
    have hy₀ := hpos hy
    have hI : 0 < I.length := mul_pos hθ hy₀
    have hweights (n : ℤ) (hn : n ∈ I.integers) : SpecdefSpec.intervalWeight V n = V n.toNat := by
      have hn₀ : 0 < n := by exact_mod_cast hy₀.trans (mem_integers I n |>.mp hn).1
      simp [SpecdefSpec.intervalWeight, hn₀]
    let z : AtomSpec.closedAtomHull F I := ⟨sampleOn I (b y), hb.2.2 y hy₀⟩
    let term (z : AtomSpec.closedAtomHull F I) : ℂ :=
      ∑ n : I.integers, (SpecdefSpec.intervalWeight V n : ℂ) *
        (zeroExtend r n * conjugate (z.1 n))
    have hterm (z : AtomSpec.closedAtomHull F I) :
        ‖term z / (I.length : ℂ)‖ ≤
          (∑ n ∈ I.integers, SpecdefSpec.intervalWeight V n) / I.length := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hI.le]
      apply div_le_div_of_nonneg_right _ hI.le
      let a : IntegerSequence := fun n => if hn : n ∈ I.integers then z.1 ⟨n, hn⟩ else 0
      have ha n (hn : n ∈ I.integers) : ‖a n‖ ≤ 1 := by
        simpa only [a, dite_eq_left hn] using
          Atoms.closedAtomHullUnitBound basis F I hF z.1 z.2 ⟨n, hn⟩
      have heq : term z =
          ∑ n ∈ I.integers, (SpecdefSpec.intervalWeight V n : ℂ) *
            (zeroExtend r n * conjugate (a n)) := by
        rw [← Finset.sum_coe_sort I.integers
          (fun n => (SpecdefSpec.intervalWeight V n : ℂ) * (zeroExtend r n * conjugate (a n)))]
        apply Finset.sum_congr rfl
        intro n _
        simp only [a, dite_eq_left n.property]
      rw [heq]
      exact correlationSum_le hw hr _ ha
    have hbound : BddAbove (range fun z : AtomSpec.closedAtomHull F I => ‖term z / (I.length : ℂ)‖) :=
      ⟨_, forall_mem_range.mpr hterm⟩
    have heq : g y = term z / (I.length : ℂ) := by
      change (∑ n ∈ I.integers, (V n.toNat : ℂ) *
          (zeroExtend r n * conjugate (b y n))) / (I.length : ℂ) = _
      congr 1
      rw [← Finset.sum_coe_sort I.integers
        (fun n => (V n.toNat : ℂ) * (zeroExtend r n * conjugate (b y n)))]
      apply Finset.sum_congr rfl
      intro n _
      rw [hweights n n.property]
      rfl
    rw [heq]
    exact le_ciSup hbound z
  have hg : IntegrableOn g (Icc A B) QuantSpec.locationMeasure :=
    (pairing_integrand_integrable θ A B hθ hA _ _ _ hb.1 hs
      (fun y hy n hn => by
        simpa [sampleOn] using Atoms.closedAtomHullUnitBound basis F (window θ y) hF
          (sampleOn (window θ y) (b y)) (hb.2.2 y hy) ⟨n, hn⟩)).mono_set hpos
  rw [hrest, location_integral_range hA]
  simp_rw [hwin]
  have hi : IntegrableOn (fun y => hullCorrelation F V r (window θ y) / y) (Icc A B) := by
    let J := window θ
    have hm := measurable_atomCorrelation F (SpecdefSpec.intervalWeight V) r J
      measurable_id (measurable_const.mul measurable_id)
    let f : ℝ → ℝ := fun y => atomCorrelation F (SpecdefSpec.intervalWeight V) r
      (J y).integers / (θ * y) / y
    have heq y (hy : y ∈ Icc A B) :
        f y = hullCorrelation F V r (window θ y) / y := by
      rw [hullCorrelation_eq hF hw hr _ (mul_pos hθ (hpos hy))]
      rfl
    apply IntegrableOn.congr_fun _ heq measurableSet_Icc
    let U := Finset.Icc (0 : ℤ) ⌊B + θ * B⌋
    apply IntegrableOn.of_bound (C := ((∑ n ∈ U, SpecdefSpec.intervalWeight V n) / (θ * A)) / A)
      measure_Icc_lt_top (hm.div (measurable_const.mul measurable_id) |>.div measurable_id
        |>.aestronglyMeasurable)
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [] with y hy
    have hy₀ := hpos hy
    have hsub : (J y).integers ⊆ U := by
      intro n hn
      obtain ⟨hn₁, hn₂⟩ := (mem_integers (J y) n).mp hn
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (hy₀.trans hn₁).le,
        Int.le_floor.mpr (hn₂.trans (add_le_add hy.2 (mul_le_mul_of_nonneg_left hy.2 hθ.le)))⟩
    have ha := atomCorrelation_bounds hF.2.2 hw hr (J y).integers
    have hsum := ha.2.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hw n))
    have hnon := Finset.sum_nonneg (fun n (_ : n ∈ U) => hw n)
    change ‖atomCorrelation F (SpecdefSpec.intervalWeight V) r (J y).integers / (θ * y) / y‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (div_nonneg ha.1 (mul_nonneg hθ.le hy₀.le)) hy₀.le)]
    calc
      _ ≤ (∑ n ∈ U, SpecdefSpec.intervalWeight V n) / (θ * y) / y :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum (mul_nonneg hθ.le hy₀.le)) hy₀.le
      _ ≤ (∑ n ∈ U, SpecdefSpec.intervalWeight V n) / (θ * A) / y :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left hnon (mul_pos hθ hA)
            (mul_le_mul_of_nonneg_left hy.1 hθ.le)) hy₀.le
      _ ≤ _ := div_le_div_of_nonneg_left (div_nonneg hnon (mul_nonneg hθ.le hA.le)) hA hy.1
  have hg' : IntegrableOn (fun y => y⁻¹ • g y) (Icc A B) := by
    rw [QuantSpec.locationMeasure, IntegrableOn, restrict_withDensity measurableSet_Icc,
      integrable_withDensity_iff_integrable_smul'] at hg
    · apply hg.congr
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [] with y hy
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hpos hy).le)]
    · fun_prop
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  apply (norm_integral_le_integral_norm _).trans
  apply setIntegral_mono_on hg'.norm hi measurableSet_Icc
  intro y hy
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos hy).le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hpoint y hy) (inv_nonneg.mpr (hpos hy).le)

set_option maxHeartbeats 1200000 in
private theorem choose_divisor {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} {F : M.Quotient → ℂ}
    {dim : ℕ} {basis : AdaptedIntegralBasis M dim}
    (hF : AtomSpec.IsFixedObservable basis F)
    {e : Stage} {history : ℕ → ℕ} {U : ℕ → ℝ} {W : ℕ → ℝ}
    {r α : ArithmeticSequence} {b : Representative} {R δ : ℝ}
    (hδ : 0 < δ) (hθ : 0 < e.heat) (hY : 0 < finalScale e history)
    (hb : isUnitTest F e.heat (finalScale e history) 1 1 (1 / 2) 4 b)
    (hr : DilSpec.ExactPrimeDilations R r α)
    (hp : ∀ i ∈ Finset.Ico 1 e.m, ∀ p ∈ e.primes i (history i), p.Prime ∧ (p : ℝ) ≤ R)
    (hS : ∀ i ∈ Finset.Ico 1 e.m, (e.primes i (history i)).Nonempty)
    (hdis : ((Finset.Ico 1 e.m : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i => e.primes i (history i)))
    (hU : ∀ i ∈ Finset.Ico 1 e.m, ∀ p ∈ e.primes i (history i), (p : ℝ) ≤ U i)
    (hW : ∀ i ∈ Finset.Ico 1 e.m, ∀ p ∈ e.primes i (history i), ∀ n, W (p * n) = W n)
    (hc : δ ≤ ‖correlation e.heat (fun n => e.past e.m history n * W n) r b‖) :
    ∃ d : ℕ, 0 < d ∧ EarlierDivisor e history d ∧
      (d : ℝ) ≤ (∏ i ∈ Finset.Ico 1 e.m, U i) ^ 2 ∧
      δ / 2 ≤ ‖correlation e.heat W r (dilatedTest b d)‖ := by
  classical
  let I := Finset.Ico 1 e.m
  let S (i : I) := e.primes i (history i)
  let T (i : I) := Fintype.piFinset fun _ : Fin 2 => S i
  let J := Fintype.piFinset T
  let D (q : I → Fin 2 → ℕ) : ℕ := ∏ i, ∏ l, q i l
  let c (q : I → Fin 2 → ℕ) : ℝ := ∏ i, ∏ l, harmonicLaw (S i) (q i l)
  have hq (q) (hq : q ∈ J) (i : I) (l : Fin 2) : q i l ∈ S i :=
    Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hq i) l
  have hprob (i : I) : IsProbabilityWeight (S i) (harmonicLaw (S i)) :=
    harmonicLaw_isProbabilityWeight _ (hS i i.2) (fun p hp' => (hp i i.2 p hp').1)
  have hcn (q) (hm : q ∈ J) : 0 ≤ c q :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun l _ => (hprob i).1 _ (hq q hm i l)
  have hcs : ∑ q ∈ J, c q = 1 := by
    change (∑ q ∈ Fintype.piFinset T, ∏ i, ∏ l, harmonicLaw (S i) (q i l)) = 1
    rw [← Finset.prod_univ_sum T (fun i (q : Fin 2 → ℕ) => ∏ l, harmonicLaw (S i) (q l))]
    simp only [T, Finset.sum_prod_piFinset, fun i => (hprob i).2, Finset.prod_const_one]
  have hd (q) (hm : q ∈ J) : 0 < D q :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun l _ => (hp i i.2 _ (hq q hm i l)).1.pos
  have hw (q) (hm : q ∈ J) : ∀ n, W (D q * n) = W n := by
    have prodInvariant {ι : Type} (s : Finset ι) (f : ι → ℕ)
        (hf : ∀ i ∈ s, ∀ n, W (f i * n) = W n) :
        ∀ n, W ((∏ i ∈ s, f i) * n) = W n := by
      revert hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        intro hf n
        rw [Finset.prod_insert hi, mul_assoc, hf _ (Finset.mem_insert_self _ _),
          ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
    apply prodInvariant
    intro i _
    exact prodInvariant _ _ (fun l _ => hW i i.2 _ (hq q hm i l))
  have hD (q) (hm : q ∈ J) : (D q : ℝ) ≤ (∏ i ∈ I, U i) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_coe_sort I (fun i => U i ^ 2)]
    simp only [D, Nat.cast_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    simpa using (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin 2)))
      (fun l _ => Nat.cast_nonneg (q i l)) (fun l _ => hU i i.2 _ (hq q hm i l)))
  have hexp (n : ℕ) : e.past e.m history n =
      ∑ q ∈ J, c q * (if D q ∣ n then (D q : ℝ) else 0) := by
    unfold Stage.past
    rw [← Finset.prod_coe_sort I (fun i => primeDrawWeight (e.primes i (history i))
      (harmonicLaw (e.primes i (history i))) 2 n)]
    change (∏ i : I, primeDrawWeight (S i) (harmonicLaw (S i)) 2 n) = _
    simp only [primeDrawWeight, weightedAverage, smul_eq_mul]
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro q hm
    simp only [Finset.prod_mul_distrib, c]
    congr 1
    have hcop (i j : I) (hij : i ≠ j) : (∏ l, q i l).Coprime (∏ l, q j l) := by
      apply Nat.Coprime.prod_left
      intro l _
      apply Nat.Coprime.prod_right
      intro l' _
      have hne : q i l ≠ q j l' := by
        intro he
        exact Finset.disjoint_left.mp (hdis i.2 j.2 (fun h => hij (Subtype.ext h)))
          (hq q hm i l) (he ▸ hq q hm j l')
      exact (hp i i.2 _ (hq q hm i l)).1.coprime_iff_not_dvd.mpr
        (fun h => hne (((hp j j.2 _ (hq q hm j l')).1.dvd_iff_eq (hp i i.2 _ (hq q hm i l)).1.ne_one).mp h |>.symm))
    by_cases hdvd : D q ∣ n
    · have hdiv i : (∏ l, q i l) ∣ n :=
        (Finset.dvd_prod_of_mem (fun i : I => ∏ l, q i l) (Finset.mem_univ i)).trans hdvd
      rw [ite_eq_left hdvd]
      simp only [hdiv, ite_eq_left, D, Nat.cast_prod]
    · have hn : ∃ i : I, ¬ (∏ l, q i l) ∣ n := by
        by_contra! hn
        apply hdvd
        apply Int.natCast_dvd_natCast.mp
        simp only [D, Nat.cast_prod (f := fun i : I => ∏ l, q i l)]
        exact Fintype.prod_dvd_of_coprime (R := ℤ)
          (s := fun i : I => ((∏ l, q i l : ℕ) : ℤ))
          (fun i j hij => (hcop i j hij).isCoprime) (fun i => Int.natCast_dvd_natCast.mpr (hn i))
      obtain ⟨i, hi⟩ := hn
      rw [ite_eq_right hdvd]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  let V (q : I → Fin 2 → ℕ) (n : ℕ) : ℝ := W n * (if D q ∣ n then (D q : ℝ) else 0)
  have hlin : correlation e.heat (fun n => e.past e.m history n * W n) r b =
      ∑ q ∈ J, (c q : ℂ) * correlation e.heat (V q) r b := by
    let μ := QuantSpec.locationMeasure.restrict (Ioi 0)
    let g (q : I → Fin 2 → ℕ) :=
      pairingIntegrand e.heat (fun n => V q n.toNat) (fun _ => zeroExtend r) b
    have he y : pairingIntegrand e.heat (fun n => e.past e.m history n.toNat * W n.toNat)
        (fun _ => zeroExtend r) b y = ∑ q ∈ J, (c q : ℂ) * g q y := by
      unfold g pairingIntegrand ShortInterval.average
      simp only [hexp, Complex.ofReal_mul, Complex.ofReal_sum, div_eq_mul_inv,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro n _
      simp only [V, Complex.ofReal_mul]
      ring
    have hgi q : Integrable (g q) μ :=
      pairing_integrand_integrable _ _ _ hθ (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hY)
        _ _ _ hb.1 (by simpa [QuantSpec.locationRange, levelScale] using hb.2.1)
        (fun y hy n hn => by
          simpa [sampleOn] using Atoms.closedAtomHullUnitBound basis F (window e.heat y) hF
            (sampleOn (window e.heat y) (b y)) (hb.2.2 y hy) ⟨n, hn⟩)
    change (∫ y, _ ∂μ) = ∑ q ∈ J, (c q : ℂ) * ∫ y, g q y ∂μ
    simp_rw [he]
    rw [integral_finsetSum _ (fun q _ => (hgi q).const_mul _)]
    simp_rw [integral_const_mul]
  by_contra! hfail
  suffices hupper : ‖correlation e.heat (fun n => e.past e.m history n * W n) r b‖ ≤ δ / 2 by
    linarith
  rw [hlin]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ q ∈ J, c q * (δ / 2) := by
      apply Finset.sum_le_sum
      intro q hm
      have hpr p (hp' : p.Prime) (hdvd : p ∣ D q) : (p : ℝ) ≤ R := by
        obtain ⟨i, _, hi⟩ := (hp'.prime.dvd_finsetProd_iff _).mp hdvd
        obtain ⟨l, _, hl⟩ := (hp'.prime.dvd_finsetProd_iff _).mp hi
        have he := ((hp i i.2 _ (hq q hm i l)).1.dvd_iff_eq hp'.ne_one).mp hl
        rw [← he]
        exact (hp i i.2 _ (hq q hm i l)).2
      obtain ⟨ha, har⟩ := Dil.dilationOfProduct R r α (D q) hr (hd q hm) hpr
      rw [divisor_change _ _ (hd q hm) W r _ b hb.1 (hw q hm) har,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcn q hm), norm_mul]
      apply mul_le_mul_of_nonneg_left _ (hcn q hm)
      apply (mul_le_of_le_one_left (norm_nonneg _) ha).trans
      exact (hfail _ (hd q hm) ⟨q, hq q hm, rfl⟩ (hD q hm)).le
    _ = δ / 2 := by rw [← Finset.sum_mul, hcs, one_mul]

open private scheduleGrowth lastEndpoints monoStages interiorEndpoints from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sched

private theorem extend_law {P : ℝ} {S : Finset ℕ} {s : ℕ}
    (h : QuantSpec.PrimeBandLaw P S (harmonicLaw S)) :
    IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) (terminalLaw S) ∧
      ∀ n, SpecdefSpec.initialWeight P (terminalLaw S) s n =
        primeDrawWeight S (terminalLaw S) s n := by
  classical
  let D := SpecdefSpec.dyadicPrimeBand P
  have hSD : S ⊆ D := by
    intro p hp
    obtain ⟨hprime, hl, hu, _⟩ := h.2 p hp
    exact Finset.mem_filter.mpr ⟨(mem_primesUpTo _ _).mpr ⟨hprime, hu⟩, hl⟩
  refine ⟨⟨fun p _ => ?_, ?_⟩, ?_⟩
  · by_cases hp : p ∈ S
    · simpa [terminalLaw, hp] using h.1.1 p hp
    · simp [terminalLaw, hp]
  · rw [← Finset.sum_subset hSD (fun p _ hp => by simp [terminalLaw, hp])]
    simpa [terminalLaw] using h.1.2
  · intro n
    unfold SpecdefSpec.initialWeight primeDrawWeight weightedAverage
    symm
    apply Finset.sum_subset (fun q hq => Fintype.mem_piFinset.mpr
      (fun i => hSD (Fintype.mem_piFinset.mp hq i)))
    intro q _ hq
    have hi : ∃ i, q i ∉ S := by
      by_contra! hn
      exact hq (Fintype.mem_piFinset.mpr hn)
    obtain ⟨i, hi⟩ := hi
    dsimp only
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [terminalLaw, hi]), zero_smul]

set_option maxHeartbeats 1800000 in
theorem removePast_conditional : removePastStatement.{u,v} := by
  classical
  intro T hT N k dim M basis F hF X H m t hSch r α history b e P ν hin
  have hX := hSch.1.1
  have hL : ∀ᶠ j in atTop, 1 < L (X j) :=
    (Real.tendsto_log_atTop.comp hX).eventually_gt_atTop 1
  have ht := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hX))
  have htTop : Tendsto (fun j => tStar (X j)) atTop atTop := Real.tendsto_log_atTop.comp ht
  obtain ⟨hb₁, _, _⟩ := terminalAdmissible_bounds hT
  have hT' := hT
  obtain ⟨_, _, _, _, _, hbB, hB₁₂, hb₂B, _, ha, ha', hs, hKs⟩ := hT
  have hexp : SchedSpec.fixedExponents T.b₁ T.B₁ T.b₂ T.B T.aStar :=
    ⟨by linarith, hbB, hB₁₂, hb₂B, ha, ha'⟩
  have hTop : ∀ᶠ j in atTop, t j (m j) = tStar (X j) :=
    hSch.2.2.mono (fun j hj => hj.2.1)
  have haSmall : ∀ᶠ j in atTop, Real.exp (-(t j (m j) / 2)) ≤ T.aStar := by
    have hz := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (htTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [hz.eventually (eventually_le_nhds ha), hTop] with j hj he
    rw [he]
    exact hj
  have hgood : ∀ᶠ j in atTop, 1 ≤ m j ∧ m j ≤ m j ∧ (e j).good (m j) (history j (m j)) ∧
      ∀ i ∈ Finset.Ico 1 (m j), (e j).good i (history j i) := by
    filter_upwards [hSch.2.2, hin] with j hj hi
    exact ⟨hj.1, le_rfl, hi.2.1 _ (Finset.mem_Icc.mpr ⟨hj.1, le_rfl⟩), fun i hi' =>
      hi.2.1 _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi').1, (Finset.mem_Ico.mp hi').2.le⟩)⟩
  obtain ⟨hloc, hlocal, ⟨C, hC, hsize⟩, _⟩ :=
    BinStep.scale T.b₁ T.B₁ T.b₂ T.B T.aStar hexp X H m t hSch m (fun j => history j (m j)) history hgood
  obtain ⟨_, C₀, _, hlaw⟩ := hloc
  obtain ⟨hbands, hprod, _⟩ :=
    Sched.bandAsymptotics T.b₁ T.B₁ T.b₂ T.B T.aStar hexp X H m t hSch
  let U (j i : ℕ) := ((e j).ends i).2
  let V j := ∏ i ∈ Finset.Ico 1 (m j), U j i
  have hV : QuantSpec.Subpower atTop V (fun j => L (X j)) := by
    have heq j : V j = ∏ i ∈ Finset.Ico 2 (m j + 1),
          (SchedSpec.endpoints T.b₁ T.B₁ T.b₂ T.B T.aStar (X j) (m j) (t j) i).2 := by
      rw [← Finset.prod_Ico_add _ 1 (m j) 1]
      simp only [V, U, Stage.ends, e, sequenceStage, Nat.add_comm 1]
    change QuantSpec.Subpower atTop (fun j => V j) (fun j => Real.log (X j))
    simpa only [← heq] using hprod
  have hP : ∀ᶠ j in atTop, L (X j) ^ T.aStar ≤ P j ∧
      P j ≤ L (X j) ^ (1 / 10 : ℝ) ∧
      IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand (P j)) (ν j) := by
    filter_upwards [hL, hSch.2.2, hlocal, hlaw] with j hLj hj hloc hlaw'
    have he : ((e j).ends (m j)).1 = L (X j) ^ T.aStar := by
      unfold Stage.ends
      exact congrArg Prod.fst (lastEndpoints (b₁ := T.b₁) (B₁ := T.B₁)
        (b₂ := T.b₂) (B := T.B) (a := T.aStar) (X := X j) (t := t j) hj.1)
    refine ⟨?_, hloc.2.2.1, (extend_law (s := T.sStar) hlaw'.2.2.1).1⟩
    change _ ≤ (e j).left (m j) _
    unfold Stage.left binLeft
    rw [he]
    exact le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _)
      (one_le_pow₀ (le_add_of_nonneg_right (Real.exp_nonneg _)))
  have hwData : SpecdefSpec.IsTerminalWeightData atTop T.aStar T.b₁ T.B₁ T.sStar
      (some (T.b₂, T.B)) X P ν := by
    refine ⟨ha, ha', hb₁, hbB, by omega, ⟨hB₁₂, hb₂B⟩, hP, ?_⟩
    intro ε hε
    refine ⟨4, by norm_num, ?_⟩
    filter_upwards [hlaw, hTop, htTop.eventually_ge_atTop 1, hL,
      hX.eventually (spectral_sq_le_logPower C₀ ε hε)] with j hj htj ht₁ hLj he p hp
    let S := (e j).primes (m j) (history j (m j))
    change (p : ℝ) * terminalLaw S p ≤ _
    by_cases hpS : p ∈ S
    · have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p, hpS⟩)
      have hband : QuantSpec.PrimeBandLaw (P j) S (harmonicLaw S) := hj.2.2.1
      obtain ⟨_, _, hpP, _, hν⟩ := hband.2 p hpS
      have he' : spectralEnvelope C₀ (X j) ≤ L (X j) ^ ε := by
        apply (le_self_pow₀ _ (by norm_num : 2 ≠ 0)).trans he
        exact Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
      have hratio : P j / (S.card : ℝ) ≤ spectralEnvelope C₀ (X j) := by
        apply (div_le_iff₀ hcard).mpr
        have hh : P j * Real.exp (-(t j (m j) ^ C₀)) ≤ (S.card : ℝ) := hj.2.2.2
        rw [htj, Real.exp_neg] at hh
        simpa [spectralEnvelope, mul_comm] using (mul_inv_le_iff₀ (Real.exp_pos (tStar (X j) ^ C₀))).mp hh
      rw [terminalLaw, ite_eq_left hpS]
      calc
        _ ≤ (2 * P j) * (2 / (S.card : ℝ)) := by
          exact mul_le_mul hpP hν (hband.1.1 _ hpS) (by linarith)
        _ = 4 * (P j / (S.card : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hratio.trans he') (by norm_num)
    · rw [terminalLaw, ite_eq_right hpS, mul_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_lt_one.trans hLj).le _)
  have hchoose : ∀ᶠ j in atTop, ∃ d : ℕ, 0 < d ∧ EarlierDivisor (e j) (history j) d ∧
      (d : ℝ) ≤ V j ^ 2 ∧
      Real.exp (-(t j (m j) ^ (1 / 4 : ℝ))) / 2 ≤
        ‖correlation (e j).heat (W T (X j) (P j) (ν j)) (r j) (dilatedTest (b j) d)‖ := by
    filter_upwards [hL, hSch.2.2, haSmall, scheduleGrowth hSch 4, hgood, hin,
      hsize, hlocal, hP, hlaw, hbands] with j hLj hsj has hg hgj hj hy hθ hp hl hbd
    let E := e j
    have hEm : E.m = m j := rfl
    let S (i : ℕ) := E.primes i (history j i)
    have hes i (hi : i ∈ Finset.Ico 1 (m j + 1)) :
        1 < (E.ends i).1 ∧ (E.ends i).2 ≤ L (X j) ^ (1 / 10 : ℝ) := by
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      exact stage_ends (e := E) hexp hLj hsj (fun l hl => (by norm_num : (1 : ℝ) ≤ 4).trans
        ((le_max_right _ _).trans (hg.1 l hl))) hg.2 has hi₁ (by omega)
    have hsub i (hi : i ∈ Finset.Ico 1 (m j + 1)) : S i ⊆ E.band (i + 1) :=
      stage_primes_subset (by linarith [(hes i hi).1])
    have hdis i j' (hi : i < m j + 2) (hj' : j' < m j + 2) (hne : i ≠ j') :
        Disjoint (E.band i) (E.band j') :=
      hbd.1 (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj') hne
    have hweight n : W T (X j) (P j) (ν j) n =
        primeDrawWeight (S (m j)) (ν j) T.sStar n *
          bandWeight (E.band 0) n * bandWeight (E.band 1) n := by
      have hinit : SpecdefSpec.initialWeight (P j) (ν j) T.sStar n =
          primeDrawWeight (S (m j)) (ν j) T.sStar n :=
        (extend_law (s := T.sStar) hl.2.2.1).2 n
      change SpecdefSpec.initialWeight (P j) (ν j) T.sStar n *
          bandWeight (E.band 1) n * bandWeight (E.band 0) n = _
      rw [hinit, mul_right_comm]
    have hY : 0 < finalScale E (history j) := mul_pos hy.1
      (pow_pos (Real.rpow_pos_of_pos (by linarith) _ |>.trans_le hp.1) _)
    apply choose_divisor (e := E) (history := history j) (U := U j)
      hF (Real.exp_pos (-(t j (m j) ^ (1 / 4 : ℝ)))) hθ.1 hY hj.2.2.1 hj.1.2
    · intro i hi p hp'
      have hi' : i ∈ Finset.Ico 1 (m j + 1) := by
        simp only [Finset.mem_Ico] at hi ⊢
        omega
      obtain ⟨hpr, _, hu, _⟩ := mem_bin.mp hp'
      exact ⟨hpr, hu.trans ((hes i hi').2.trans
        (Real.rpow_le_rpow_of_exponent_le hLj.le (by linarith)))⟩
    · intro i hi
      exact (hgj.2.2.2 i hi).1
    · intro i hi l hli hne
      have hi' := Finset.mem_Ico.mp hi
      have hl' := Finset.mem_Ico.mp hli
      exact (hdis (i + 1) (l + 1) (by omega) (by omega) (by omega)).mono
        (hsub i (Finset.mem_Ico.mpr ⟨hi'.1, by omega⟩))
        (hsub l (Finset.mem_Ico.mpr ⟨hl'.1, by omega⟩))
    · intro i hi p hp'
      exact (mem_bin.mp hp').2.2.1
    · intro i hi p hp' n
      have hi' := Finset.mem_Ico.mp hi
      have hpB := hsub i (Finset.mem_Ico.mpr ⟨hi'.1, by omega⟩) hp'
      have hpr := (mem_bin.mp hp').1
      have hcop q (hq : q.Prime) j' (hj' : j' < m j + 2) (hne : i + 1 ≠ j')
          (hqB : q ∈ E.band j') : q.Coprime p :=
        hq.coprime_iff_not_dvd.mpr (fun h =>
          Finset.disjoint_left.mp (hdis (i + 1) j' (by omega) hj' hne) hpB
            (by rwa [(hpr.dvd_iff_eq hq.ne_one).mp h]))
      simp only [hweight]
      rw [primeDrawWeight_coprime_dilation (S (m j)) (ν j) T.sStar p n (fun q hq =>
          hcop q (mem_bin.mp hq).1 (m j + 1) (by omega) (by omega)
            (hsub (m j) (Finset.mem_Ico.mpr ⟨hsj.1, by omega⟩) hq)),
        bandWeight_coprime_dilation (E.band 0) p n (fun q hq =>
          hcop q (band_primes hq) 0 (by omega) (by omega) hq),
        bandWeight_coprime_dilation (E.band 1) p n (fun q hq =>
          hcop q (band_primes hq) 1 (by omega) (by omega) hq)]
    · have heq : (fun n => E.past E.m (history j) n * W T (X j) (P j) (ν j) n) =
          (fun n => E.past E.m (history j) n * primeDrawWeight (S (m j)) (ν j) T.sStar n *
            bandWeight (E.band 0) n * bandWeight (E.band 1) n) := by
        funext n
        rw [hweight]
        ring
      rw [heq]
      exact hj.2.2.2
  let d : ℕ → ℕ := fun j => if h : ∃ d : ℕ, 0 < d ∧ EarlierDivisor (e j) (history j) d ∧
      (d : ℝ) ≤ V j ^ 2 ∧
      Real.exp (-(t j (m j) ^ (1 / 4 : ℝ))) / 2 ≤
        ‖correlation (e j).heat (W T (X j) (P j) (ν j)) (r j) (dilatedTest (b j) d)‖ then
      Classical.choose h else 1
  have hd : ∀ᶠ j in atTop, 0 < d j ∧ EarlierDivisor (e j) (history j) (d j) ∧
      (d j : ℝ) ≤ V j ^ 2 ∧
      Real.exp (-(t j (m j) ^ (1 / 4 : ℝ))) / 2 ≤
        ‖correlation (e j).heat (W T (X j) (P j) (ν j)) (r j) (dilatedTest (b j) (d j))‖ :=
    hchoose.mono (fun j hj => by simpa only [d, dite_eq_left hj] using Classical.choose_spec hj)
  have hdSub : QuantSpec.Subpower atTop (fun j => (d j : ℝ)) (fun j => L (X j)) := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hd, hL] with j hj hLj
      exact ⟨Nat.cast_pos.mpr hj.1, hLj⟩
    · have hlim : Tendsto (fun j => 2 * (Real.log (V j) / Real.log (L (X j))))
          atTop (𝓝 0) := by simpa only [mul_zero] using hV.2.const_mul 2
      apply squeeze_zero' _ _ hlim
      · filter_upwards [hL, hd] with j hLj hj
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hj.1)) (Real.log_pos hLj).le
      · filter_upwards [hL, hd, hV.1] with j hLj hj hv
        have hle := div_le_div_of_nonneg_right
          (Real.log_le_log (Nat.cast_pos.mpr hj.1) hj.2.2.1) (Real.log_pos hLj).le
        simpa only [Real.log_pow, Nat.cast_ofNat, mul_div_assoc] using hle
  let Y j := finalScale (e j) (history j) / (d j : ℝ)
  let h j := (e j).heat * Y j
  have hdL : ∀ᶠ j in atTop, (d j : ℝ) ≤ L (X j) := by
    filter_upwards [hdSub.1, hdSub.2.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))]
      with j hj hle
    exact Real.log_le_log_iff hj.1 (by linarith [hj.2]) |>.mp
      (by simpa using (div_le_iff₀ (Real.log_pos hj.2)).mp hle)
  have h₀ : ∀ᶠ j in atTop, StartSpec.stageLength (t j 0) ≤ L (X j) := by
    filter_upwards [hSch.2.2, hL, scheduleGrowth hSch 4] with j hj hLj hg
    have hm := monoStages (fun i hi => (by norm_num : (1 : ℝ) ≤ 4).trans
      ((le_max_right _ _).trans (hg.1 i hi))) hg.2 (Nat.zero_le _) (le_refl (m j))
    unfold StartSpec.stageLength
    rw [← Real.exp_log (by linarith : 0 < L (X j))]
    apply Real.exp_le_exp.mpr
    refine (Real.exp_le_exp.mpr hm).trans ?_
    have htop : t j (m j) = tStar (X j) := hj.2.1
    rw [htop]
    exact (Real.exp_log (Real.log_pos hLj)).le
  let w : ℝ := (T.sStar - 1 : ℕ)
  have hw₀ : 0 ≤ w := Nat.cast_nonneg _
  have hw : w = (T.sStar : ℝ) - 1 := by dsimp [w]; rw [Nat.cast_sub (by omega)]; norm_num
  have hscales : ∀ᶠ j in atTop, 0 < Y j ∧
      L (X j) ^ (-(C + w + 1)) ≤ Y j / X j ∧ Y j / X j ≤ L (X j) ^ (C + w + 1) ∧
      L (X j) ^ K T ≤ h j ∧ h j ≤ L (X j) ^ (C + w + 1) := by
    filter_upwards [hd, hdL, hP, hL, hsize, h₀, hX.eventually_gt_atTop 0, hSch.2.2] with j hj hdl hp hLj hy h0 hx hsj
    let Z := (e j).scale (m j) (history j)
    have hl : 0 < L (X j) := by linarith
    have hdp : 0 < (d j : ℝ) := Nat.cast_pos.mpr hj.1
    have hd1 : 1 ≤ (d j : ℝ) := by exact_mod_cast hj.1
    have hP1 : 1 ≤ P j := (Real.one_le_rpow hLj.le ha.le).trans hp.1
    have hz : 0 < Z := hy.1
    have hp₀ : 0 < P j := zero_lt_one.trans_le hP1
    have hy0 : 0 < Y j := div_pos (mul_pos hz (pow_pos hp₀ _)) hdp
    have hlo : L (X j) ^ (T.aStar * w) ≤ P j ^ (T.sStar - 1) := by
      change L (X j) ^ (T.aStar * ((T.sStar - 1 : ℕ) : ℝ)) ≤ _
      rw [Real.rpow_mul hl.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hl.le _) hp.1 _
    have hhi : P j ^ (T.sStar - 1) ≤ L (X j) ^ w := by
      rw [show w = ((T.sStar - 1 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
      have hPle : P j ≤ L (X j) := hp.2.1.trans (by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hLj.le (by norm_num : (1 / 10 : ℝ) ≤ 1))
      exact pow_le_pow_left₀ (by linarith) hPle _
    have hylo : L (X j) ^ (-(C + 1)) ≤ Y j / X j := by
      rw [show -(C + 1) = -C - 1 by ring, Real.rpow_sub hl, Real.rpow_one]
      change _ ≤ (Z * P j ^ (T.sStar - 1) / (d j : ℝ)) / X j
      apply (le_div_iff₀ hx).2
      calc
        _ = (X j * L (X j) ^ (-C)) / L (X j) := by ring
        _ ≤ (X j * L (X j) ^ (-C)) / (d j : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg hx.le (Real.rpow_nonneg hl.le _)) hdp hdl
        _ ≤ _ := div_le_div_of_nonneg_right
          (hy.2.1.trans (le_mul_of_one_le_right hz.le (one_le_pow₀ hP1))) hdp.le
    have hyhi : Y j / X j ≤ L (X j) ^ (C + w) := by
      change Z * P j ^ (T.sStar - 1) / (d j : ℝ) / X j ≤ _
      rw [div_le_iff₀ hx, Real.rpow_add hl]
      calc
        _ ≤ Z * P j ^ (T.sStar - 1) := div_le_self (mul_nonneg hz.le (pow_nonneg hp₀.le _)) hd1
        _ ≤ (X j * L (X j) ^ C) * L (X j) ^ w :=
          mul_le_mul hy.2.2 hhi (by positivity) (by positivity)
        _ = _ := by ring
    have hh : h j = StartSpec.stageLength (t j 0) * (Y j / X j) := by
      change StartSpec.stageLength (t j 0) / X j * Y j = _
      ring
    refine ⟨hy0, (Real.rpow_le_rpow_of_exponent_le hLj.le (by linarith)).trans hylo,
      hyhi.trans (Real.rpow_le_rpow_of_exponent_le hLj.le (by linarith)), ?_, ?_⟩
    · have hprev : 1 ≤ ∏ i ∈ Finset.Ico 1 (m j), (e j).left i (history j i) := by
        apply Finset.one_le_prod₀
        intro i hi
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
        have he : ((e j).ends i).1 = StartSpec.stageLength (t j i) := by
          unfold Stage.ends
          rw [show (e j).m = m j from rfl, interiorEndpoints (by omega) (by omega)]
          rfl
        unfold Stage.left binLeft
        rw [he]
        exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (Real.exp_nonneg _))
          (one_le_pow₀ (le_add_of_nonneg_right (Real.exp_nonneg _)))
      have hZ : X j ≤ Z := le_mul_of_one_le_right hx.le hprev
      have hh' : L (X j) ^ (T.aStar * w - 1) ≤ Y j / X j := by
        rw [Real.rpow_sub hl, Real.rpow_one]
        change _ ≤ (Z * P j ^ (T.sStar - 1) / (d j : ℝ)) / X j
        apply (le_div_iff₀ hx).2
        calc
          _ = (X j * L (X j) ^ (T.aStar * w)) / L (X j) := by ring
          _ ≤ (X j * L (X j) ^ (T.aStar * w)) / (d j : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg hx.le (Real.rpow_nonneg hl.le _)) hdp hdl
          _ ≤ _ := div_le_div_of_nonneg_right
            (mul_le_mul hZ hlo (Real.rpow_nonneg hl.le _) hz.le) hdp.le
      rw [hh]
      exact ((Real.rpow_le_rpow_of_exponent_le hLj.le (by rw [hw]; linarith)).trans hh').trans
        (le_mul_of_one_le_left (div_nonneg hy0.le hx.le)
          (Real.one_le_exp (Real.exp_nonneg _)))
    · rw [hh]
      calc
        _ ≤ L (X j) * L (X j) ^ (C + w) := mul_le_mul h0 hyhi (by positivity) hl.le
        _ = _ := by
          rw [show C + w + 1 = 1 + (C + w) by ring]
          simpa only [Real.rpow_one] using (Real.rpow_add hl 1 (C + w)).symm
  refine ⟨d, hdSub, ⟨hT', ⟨hX, ⟨C + w + 1, by rw [hw]; linarith,
    hscales.mono (fun _ hj => ⟨hj.2.1, hj.2.2.1⟩)⟩, 1, C + w + 1, by norm_num,
      by rw [hw]; linarith, hscales.mono (fun _ hj => by simpa using hj.2.2.2)⟩, hwData⟩, ?_⟩
  filter_upwards [hd, hscales, hP, hlocal, hin] with j hj hy hp hθ hh
  have hb := unitTest_divide hj.1 hh.2.2.1
  exact ⟨hj.2.1, hy.2.2.2.1, hb, hj.2.2.2,
    hj.2.2.2.trans (hull_bound hF hp.2.2 hh.1.1 hθ.1 hy.1 hb)⟩

end
end LocalUniformity.Last

universe v8_closure_610b6655cfadf77f_u0 v8_closure_610b6655cfadf77f_u1
theorem _root_.«LocalUniformity».«Last».«removePast» : _root_.«LocalUniformity».«LastSpec».«removePastStatement».{v8_closure_610b6655cfadf77f_u0, v8_closure_610b6655cfadf77f_u1} :=
  @_root_.«LocalUniformity».«Last».«removePast_conditional».{v8_closure_610b6655cfadf77f_u0, v8_closure_610b6655cfadf77f_u1}
theorem _root_.«LocalUniformity».«Last».«terminalSpectrum» : _root_.«LocalUniformity».«LastSpec».«terminalSpectrumStatement».{v8_closure_610b6655cfadf77f_u0, v8_closure_610b6655cfadf77f_u1} :=
  @_root_.«LocalUniformity».«Last».«terminalSpectrum_conditional».{v8_closure_610b6655cfadf77f_u0, v8_closure_610b6655cfadf77f_u1} (@_root_.«LocalUniformity».«CommonSpectrum».«commonSpectrum».{v8_closure_610b6655cfadf77f_u0, v8_closure_610b6655cfadf77f_u1})
