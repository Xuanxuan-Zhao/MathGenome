import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ParityExample
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ParityExample
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Circle

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OrdinaryV89.ParityExample

noncomputable section

open OrdinaryV89.ParityExampleSpec

abbrev paritySign := ParityExampleSpec.paritySign
abbrev dyadicTwist := @ParityExampleSpec.dyadicTwist

private theorem paritySign_eq :
    ParityExampleSpec.paritySign = LocalUniformity.ParityExampleSpec.paritySign := by
  funext n
  rcases Nat.even_or_odd n with hn | hn
  · simp [ParityExampleSpec.paritySign, LocalUniformity.ParityExampleSpec.paritySign,
      hn, pow_succ, hn.neg_one_pow]
  · simp [ParityExampleSpec.paritySign, LocalUniformity.ParityExampleSpec.paritySign,
      Nat.not_even_iff_odd.mpr hn, pow_succ, hn.neg_one_pow]

private theorem dyadicTwist_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (X τ : ℝ) : dyadicTwist χ X τ = LocalUniformity.ParityExampleSpec.dyadicTwist χ X τ := by
  unfold dyadicTwist ParityExampleSpec.dyadicTwist
  rw [paritySign_eq]
  rfl

theorem multiplicative : multiplicativeStatement := by
  have h := LocalUniformity.ParityExample.multiplicative
  rcases h with ⟨hm, hb⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simpa only [paritySign_eq] using hb
  · norm_num [ParityExampleSpec.paritySign]
  · simpa only [paritySign_eq] using hm
  · intro hc
    have hmul := hc.2 2 2 (by decide) (by decide)
    norm_num [ParityExampleSpec.paritySign] at hmul

theorem linearCorrelation : linearCorrelationStatement := by
  simpa only [linearCorrelationStatement, paritySign_eq,
    LocalUniformity.ParityExampleSpec.linearCorrelationStatement] using
    LocalUniformity.ParityExample.linearCorrelation

private theorem localPolynomialBias (j : ℕ) (hj : 2 ≤ j) (x H : ℝ) (hx : 0 ≤ x)
    (hH : 0 ≤ H) :
    H - 1 ≤ LocalUniformity.CircleSpec.localPolynomialCorrelation j paritySign x H := by
  let s := (LocalUniformity.ShortInterval.mk x H).integers
  have hpos (n : ℤ) (hn : n ∈ s) : 0 < n := by
    have hxn := Int.floor_lt.mp (show ⌊x⌋ < n from (Finset.mem_Ioc.mp hn).1)
    exact_mod_cast hx.trans_lt hxn
  let P : Polynomial ℝ := Polynomial.monomial 1 (1 / 2)
  have hP : P.natDegree ≤ j - 1 :=
    (Polynomial.natDegree_monomial_le _).trans (by omega)
  let value (Q : {Q : Polynomial ℝ // Q.natDegree ≤ j - 1}) :=
    ‖∑ n ∈ s, LocalUniformity.zeroExtend paritySign n *
      LocalUniformity.additivePhase (Q.val.eval (n : ℝ))‖
  have hbdd : BddAbove (Set.range value) := by
    refine ⟨(s.card : ℝ), ?_⟩
    rintro _ ⟨Q, rfl⟩
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ s, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' : 0 < n.toNat := Int.pos_iff_toNat_pos.mp (hpos n hn)
        have hphase (t : ℝ) : ‖LocalUniformity.additivePhase t‖ = 1 := by
          simp [LocalUniformity.additivePhase, Complex.norm_exp, Complex.mul_re]
        simpa only [norm_mul, hphase, mul_one, zeroExtend, LocalUniformity.zeroExtend,
          ite_eq_left (hpos n hn)] using multiplicative.1 n.toNat hn'
      _ = (s.card : ℝ) := by simp
  have hvalue : value ⟨P, hP⟩ = (s.card : ℝ) := by
    have hterm (n : ℤ) (hn : n ∈ s) :
        LocalUniformity.zeroExtend paritySign n *
            LocalUniformity.additivePhase (P.eval (n : ℝ)) = -1 := by
      have hn' := hpos n hn
      have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hn'.le
      simpa [LocalUniformity.zeroExtend, hn', P, div_eq_mul_inv, mul_comm, hcast] using
        linearCorrelation.1 n.toNat (Int.pos_iff_toNat_pos.mp hn')
    change ‖∑ n ∈ s, LocalUniformity.zeroExtend paritySign n *
      LocalUniformity.additivePhase (P.eval (n : ℝ))‖ = _
    rw [Finset.sum_congr rfl hterm]
    simp [nsmul_eq_mul]
  have hcard : (s.card : ℝ) = (⌊x + H⌋ : ℝ) - (⌊x⌋ : ℝ) := by
    have h := Int.card_Ioc_of_le ⌊x⌋ ⌊x + H⌋ (Int.floor_mono (by linarith))
    change ((Finset.Ioc ⌊x⌋ ⌊x + H⌋).card : ℝ) = _
    exact_mod_cast h
  calc
    H - 1 ≤ (s.card : ℝ) := by
      rw [hcard]
      linarith [Int.floor_le x, Int.lt_floor_add_one (x + H)]
    _ = value ⟨P, hP⟩ := hvalue.symm
    _ ≤ _ := le_ciSup hbdd ⟨P, hP⟩

theorem linearBias : linearBiasStatement := by
  intro j hj X hX
  obtain ⟨_, _, _, _, hcircle⟩ := LocalUniformity.Circle.polynomialCircle j hj
  have hint := ((hcircle paritySign).2.2 X X hX le_rfl).1
  have h := setIntegral_mono_on
    (integrableOn_const (C := X - 1) measure_Icc_lt_top.ne)
    hint measurableSet_Icc
    (fun x hx => localPolynomialBias j hj x X (hX.le.trans hx.1) hX.le)
  rw [setIntegral_const, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h
  unfold LocalUniformity.CircleSpec.polynomialCorrelation
  calc
    1 - 1 / X = (1 / (X * X)) * ((2 * X - X) * (X - 1)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem primitiveVanishing : primitiveVanishingStatement := by
  intro Q C hQ hC ε hε
  obtain ⟨X₀, _, hX₀⟩ := LocalUniformity.ParityExample.primitiveVanishing Q C hQ hC ε hε
  filter_upwards [eventually_ge_atTop X₀] with X hX q _ χ τ hχ hq hτ
  simpa only [dyadicTwist_eq] using hX₀ X q χ τ hX hχ hq hτ

theorem principalDetection : principalDetectionStatement := by
  simpa only [principalDetectionStatement, dyadicTwist_eq,
    LocalUniformity.ParityExampleSpec.principalDetectionStatement] using
    LocalUniformity.ParityExample.principalDetection

theorem allTwistsFail : allTwistsFailStatement := by
  intro h
  have hsmall := h (1 / 4) (by norm_num)
  have hlarge :
      ∀ᶠ X : ℝ in atTop, (1 / 4 : ℝ) < ‖dyadicTwist (1 : DirichletCharacter ℂ 2) X 0‖ := by
    apply (continuous_norm.continuousAt.tendsto.comp principalDetection.2).eventually_const_lt
    norm_num [norm_div]
  obtain ⟨X, hs, hl⟩ := (hsmall.and hlarge).exists
  exact (not_lt_of_ge hl.le) (hs 2 (1 : DirichletCharacter ℂ 2) 0 le_rfl (by simp))

theorem eulerFactor : eulerFactorStatement := by
  simpa only [eulerFactorStatement, paritySign_eq,
    LocalUniformity.ParityExampleSpec.eulerFactorStatement] using
    LocalUniformity.ParityExample.eulerFactor

end
end OrdinaryV89.ParityExample
