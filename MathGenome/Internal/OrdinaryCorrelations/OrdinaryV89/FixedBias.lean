import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FixedBias
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelLocal
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ScalarDistance
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RoughDensity
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimePowers
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ModelLocal
open Filter MeasureTheory Set
open LocalUniformity
open LocalUniformity.AtomSpec (IsFixedObservable localCorrelation localUniformity nilsequence)
open LocalUniformity.ModelSpec (coefficient model remainder)

namespace OrdinaryV89.FixedBias

universe u v

open private positive_polynomials window_bdd correlation_integrable
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimePowers

variable {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}

private theorem uniformity_decomposition (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ)
    (hF : IsFixedObservable B F) (f b g : ArithmeticSequence) (c : ℂ) {X H : ℝ}
    (had : ShortAdmissible X H) (hdecomp : ∀ n, f n = b n + c * g n) :
    localUniformity F f X H ≤ localUniformity F b X H + ‖c‖ * localUniformity F g X H := by
  let := positive_polynomials B
  have hi (a : ArithmeticSequence) :
      IntegrableOn (fun x => localCorrelation F a x H) (Icc X (2 * X)) :=
    correlation_integrable B F hF a had.1 had.2
  unfold localUniformity
  rw [← integral_const_mul, ← integral_add (hi b) ((hi g).const_mul ‖c‖)]
  apply setIntegral_mono_on (hi f) ((hi b).add ((hi g).const_mul ‖c‖)) measurableSet_Icc
  intro x _
  let J : ShortInterval := ⟨x, H⟩
  let S (a : ArithmeticSequence) (p : M.AdaptedPolynomial) :=
    ∑ n ∈ J.integers, zeroExtend a n * nilsequence F p n
  change (⨆ p, ‖S f p‖) ≤ (⨆ p, ‖S b p‖) + ‖c‖ * (⨆ p, ‖S g p‖)
  apply ciSup_le
  intro p
  have he (n : ℤ) : zeroExtend f n = zeroExtend b n + c * zeroExtend g n := by
    by_cases hn : 0 < n
    · simp [LocalUniformity.zeroExtend, hn, hdecomp]
    · simp [LocalUniformity.zeroExtend, hn]
  have hs : S f p = S b p + c * S g p := by
    simp only [S, he, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hs]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add (le_ciSup (window_bdd F hF.2.2 b J) p)
    (mul_le_mul_of_nonneg_left (le_ciSup (window_bdd F hF.2.2 g J) p) (norm_nonneg c))

private theorem one_bounded_uniformity_le (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ)
    (hF : IsFixedObservable B F) (g : ArithmeticSequence) (hg : OneBounded g) {X H : ℝ}
    (had : ShortAdmissible X H) : localUniformity F g X H ≤ X * (H + 1) := by
  let := positive_polynomials B
  have hX : 0 < X := had.1.trans_le had.2
  unfold localUniformity
  calc
    _ ≤ ∫ _ in Icc X (2 * X), H + 1 := by
      apply setIntegral_mono_on (correlation_integrable B F hF g had.1 had.2)
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro x _
      apply ciSup_le
      intro p
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _n ∈ (ShortInterval.mk x H).integers, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro n _
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hF.2.2 _)).trans
            (OrdinaryV89.zeroExtend_mem_K g hg n)
        _ ≤ H + 1 := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ShortInterval.integers, Int.card_Ioc]
          have hfloor : 0 ≤ ⌊x + H⌋ - ⌊x⌋ :=
            sub_nonneg.mpr (Int.floor_mono (by linarith [had.1]))
          have hcast : ((⌊x + H⌋ - ⌊x⌋).toNat : ℝ) = ((⌊x + H⌋ - ⌊x⌋ : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hfloor
          rw [hcast, Int.cast_sub]
          linarith [Int.floor_le (x + H), Int.lt_floor_add_one x]
    _ = X * (H + 1) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
      simp only [smul_eq_mul]
      ring

theorem modelBias_conditional
    (hlocal : ModelLocalSpec.localCorrelationsStatement.{u,v}) :
    FixedBiasSpec.modelBiasStatement.{u,v} := by
  intro η hη
  obtain ⟨K, hK, hdist⟩ := ScalarDistance.distanceBoundOfCoefficient (η / 3) (by positivity)
  have hlarge := hdist.and (RoughDensity.coefficient_size 1 one_pos)
  obtain ⟨Xc, hXc⟩ := eventually_atTop.mp hlarge
  refine ⟨K, hK, ?_⟩
  intro N k dim M B F hF
  obtain ⟨Xl, Hl, hloc⟩ := hlocal B F hF (η / 2) (by positivity)
  refine ⟨max Xc Xl, max 2 Hl, ?_⟩
  intro X H f a hX hH had hf hm ha hbias
  have hXpos := had.1.trans_le had.2
  have hXH := mul_pos hXpos had.1
  have hrem := hloc X H f a ((le_max_right _ _).trans hX) ((le_max_right _ _).trans hH)
    had hf hm ha
  have herr := (div_lt_iff₀ hXH).mp (lt_of_abs_lt hrem)
  let c := coefficient f X a
  let g := model f X a
  have hg : OneBounded g := (ModelDefs.model_one_bounded f X a hf).1
  have hsplit := uniformity_decomposition B F hF f (remainder f X a) g c had
    (fun n => (sub_add_cancel (f n) (c * g n)).symm)
  have hprod : η / 2 * (X * H) ≤ ‖c‖ * localUniformity F g X H := by
    linarith
  have hH2 : 2 ≤ H := (le_max_left _ _).trans hH
  have hgUpper : localUniformity F g X H ≤ (3 / 2) * (X * H) := by
    have h := one_bounded_uniformity_le B F hF g hg had
    nlinarith [mul_nonneg hXpos.le (sub_nonneg.mpr hH2)]
  have hc : η / 3 ≤ ‖c‖ := by
    have h := hprod.trans (mul_le_mul_of_nonneg_left hgUpper (norm_nonneg c))
    rw [← mul_assoc ‖c‖] at h
    linarith [le_of_mul_le_mul_right h hXH]
  have hm' : Multiplicative f := by
    rcases (OrdinaryV89.multiplicative_dichotomy f).mp hm with hmult | hzero
    · exact hmult
    · have hz : ModelSpec.ZeroOnPositive f := hzero
      simp [c, coefficient, hz] at hc
      linarith
  obtain ⟨hd, hcap⟩ := hXc X ((le_max_left _ _).trans hX)
  have hgnonneg : 0 ≤ localUniformity F g X H :=
    nonneg_of_mul_nonneg_right ((mul_pos (half_pos hη) hXH).le.trans hprod)
      ((div_pos hη (by norm_num : (0 : ℝ) < 3)).trans_le hc)
  have h := hprod.trans (mul_le_mul_of_nonneg_right (hcap f a hf (Or.inl hm') ha) hgnonneg)
  exact ⟨hc, hd f a hf (Or.inl hm') ha hc, by linarith⟩

end OrdinaryV89.FixedBias

universe v8_closure_8049dddc680580cb_u0 v8_closure_8049dddc680580cb_u1
theorem _root_.«OrdinaryV89».«FixedBias».«modelBias» : _root_.«OrdinaryV89».«FixedBiasSpec».«modelBiasStatement».{v8_closure_8049dddc680580cb_u0, v8_closure_8049dddc680580cb_u1} :=
  @_root_.«OrdinaryV89».«FixedBias».«modelBias_conditional».{v8_closure_8049dddc680580cb_u0, v8_closure_8049dddc680580cb_u1} (@_root_.«OrdinaryV89».«ModelLocal».«localCorrelations».{v8_closure_8049dddc680580cb_u0, v8_closure_8049dddc680580cb_u1})
