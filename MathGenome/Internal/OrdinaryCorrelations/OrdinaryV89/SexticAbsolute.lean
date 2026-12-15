import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticAbsolute
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.NumberTheory.DirichletCharacter.Bounds

namespace OrdinaryV89

noncomputable section

namespace SexticAbsolute

abbrev sexticVonMangoldtTerm {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (v : ℝ) (m n : ℕ) : ℂ :=
  OrdinaryV89.sexticVonMangoldtTerm ψ v m n

end SexticAbsolute

private def primePowerEquiv : (Nat.Primes × ℕ+) ≃ {n : ℕ // IsPrimePow n} :=
  (Equiv.prodCongr (Equiv.refl _) Equiv.pnatEquivNat).trans Nat.Primes.prodNatEquiv

private def primePower (pa : Nat.Primes × ℕ+) : ℕ := (pa.1 : ℕ) ^ (pa.2 : ℕ)

private theorem primePowerEquiv_val (pa : Nat.Primes × ℕ+) :
    (primePowerEquiv pa : ℕ) = primePower pa := by
  rcases pa with ⟨p, a⟩
  change (p : ℕ) ^ (Equiv.pnatEquivNat a + 1) = (p : ℕ) ^ (a : ℕ)
  congr
  exact Nat.sub_add_cancel a.pos

private theorem primePower_injective : Function.Injective primePower := by
  intro a b hab
  apply primePowerEquiv.injective
  exact Subtype.ext (by simpa only [primePowerEquiv_val] using hab)

private theorem primePower_pos (pa : Nat.Primes × ℕ+) : 0 < primePower pa :=
  pow_pos pa.1.prop.pos _

private theorem twist_norm (v : ℝ) (n : ℕ) :
    ‖LocalUniformity.archimedeanTwist v n‖ = 1 := by
  rw [LocalUniformity.archimedeanTwist, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, Real.exp_zero]

private theorem coefficientTerm_norm_le {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (v : ℝ) (m : ℕ) (pa : Nat.Primes × ℕ+) :
    ‖sexticCoefficientTerm ψ v m pa.1 pa.2‖ ≤
      Real.log (primePower pa : ℝ) ^ m / (primePower pa : ℝ) ^ 2 := by
  have hn := primePower_pos pa
  have hlog := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ (primePower pa : ℝ))
  have ha : (1 : ℝ) ≤ (pa.2 : ℕ) := by exact_mod_cast pa.2.pos
  have hχ : ‖characterSequence ψ (pa.1 : ℕ)‖ ≤ 1 := ψ.norm_le_one _
  unfold sexticCoefficientTerm
  simp only [norm_div, norm_mul, norm_pow, twist_norm, mul_one, Complex.norm_real,
    Complex.norm_natCast]
  change ‖characterSequence ψ (pa.1 : ℕ)‖ ^ (pa.2 : ℕ) *
    ‖Real.log (primePower pa : ℝ)‖ ^ m /
    ((pa.2 : ℕ) * ((pa.1 : ℕ) : ℝ) ^ (2 * (pa.2 : ℕ))) ≤ _
  have hp : (((pa.1 : ℕ) : ℝ) ^ (pa.2 : ℕ)) = (primePower pa : ℝ) := by
    simp [primePower]
  rw [Real.norm_of_nonneg hlog, mul_comm 2, pow_mul, hp]
  calc
    _ ≤ Real.log (primePower pa : ℝ) ^ m /
        ((pa.2 : ℕ) * (primePower pa : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (pow_nonneg hlog _) (pow_le_one₀ (norm_nonneg _) hχ))
        (by positivity)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (pow_nonneg hlog _)
      · exact pow_pos (by exact_mod_cast hn) _
      · exact le_mul_of_one_le_left (sq_nonneg _) ha

private def exponentialMajorant (r : ℝ) (pa : Nat.Primes × ℕ+) (m : ℕ) : ℝ :=
  ((r * Real.log (primePower pa : ℝ)) ^ m / m.factorial) / (primePower pa : ℝ) ^ 2

private theorem exponentialMajorant_summable {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun i : (Nat.Primes × ℕ+) × ℕ => exponentialMajorant r i.1 i.2) := by
  have hlog (pa : Nat.Primes × ℕ+) :
      0 ≤ Real.log (primePower pa : ℝ) :=
    Real.log_nonneg (by exact_mod_cast primePower_pos pa)
  refine (summable_prod_of_nonneg (fun i => ?_)).2 ⟨fun pa => ?_, ?_⟩
  · exact div_nonneg
      (div_nonneg (pow_nonneg (mul_nonneg hr (hlog i.1)) _) (Nat.cast_nonneg _))
      (sq_nonneg _)
  · change Summable (fun m : ℕ =>
        ((r * Real.log (primePower pa : ℝ)) ^ m / (m.factorial : ℝ)) /
          (primePower pa : ℝ) ^ 2)
    exact (Real.summable_pow_div_factorial (r * Real.log (primePower pa : ℝ))).div_const
      ((primePower pa : ℝ) ^ 2)
  · have hs := ((Real.summable_nat_rpow (p := r - 2)).2 (by linarith)).comp_injective
        primePower_injective
    refine hs.congr ?_
    intro pa
    change (primePower pa : ℝ) ^ (r - 2) = _
    simp_rw [exponentialMajorant]
    have hn : 0 < (primePower pa : ℝ) := by exact_mod_cast primePower_pos pa
    rw [tsum_div_const, Real.rpow_sub hn, Real.rpow_ofNat, Real.rpow_def_of_pos hn,
      mul_comm (Real.log (primePower pa : ℝ)) r]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem coefficientTerm_scaled_norm_le {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (v : ℝ) (z : ℂ) (pa : Nat.Primes × ℕ+) (m : ℕ) :
    ‖sexticCoefficientTerm ψ v m pa.1 pa.2 / (m.factorial : ℂ) * z ^ m‖ ≤
      exponentialMajorant ‖z‖ pa m := by
  rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
  calc
    _ ≤ (Real.log (primePower pa : ℝ) ^ m / (primePower pa : ℝ) ^ 2) /
          m.factorial * ‖z‖ ^ m :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (coefficientTerm_norm_le ψ v m pa) (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by unfold exponentialMajorant; rw [mul_pow]; ring

private theorem jointSummable {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (v : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun i : (Nat.Primes × ℕ+) × ℕ =>
      ‖sexticCoefficientTerm ψ v i.2 i.1.1 i.1.2 / (i.2.factorial : ℂ) * z ^ i.2‖) :=
  (exponentialMajorant_summable (norm_nonneg z) hz).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun i => coefficientTerm_scaled_norm_le ψ v z i.1 i.2)

theorem summable_sexticCoefficientTerms_power : SexticAbsoluteSpec.jointSummableStatement := by
  intro q _ ψ v z hz
  exact (jointSummable ψ v z hz).comp_injective
    (i := fun i : (Nat.Primes × ℕ+) × ℕ+ => (i.1, (i.2 : ℕ)))
    (fun a b h => by
      change (a.1, (a.2 : ℕ)) = (b.1, (b.2 : ℕ)) at h
      exact Prod.ext (congrArg (fun j : (Nat.Primes × ℕ+) × ℕ => j.1) h)
        (Subtype.ext (congrArg (fun j : (Nat.Primes × ℕ+) × ℕ => j.2) h)))

theorem summable_sexticCoefficientTerm : SexticAbsoluteSpec.summablePrimePowersStatement := by
  intro q _ ψ v m _
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  have hs := (jointSummable ψ v (1 / 2) hz).comp_injective
    (i := fun pa : Nat.Primes × ℕ+ => (pa, m))
    (fun _ _ h => congrArg Prod.fst h)
  apply (hs.mul_left ((m.factorial : ℝ) / ‖(1 / 2 : ℂ)‖ ^ m)).congr
  intro pa
  simp only [Function.comp_apply]
  have hfactor : (m.factorial : ℝ) ≠ 0 := by positivity
  have hhalf : ‖(1 / 2 : ℂ)‖ ^ m ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (by norm_num))
  conv_lhs =>
    arg 2
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
  field_simp [hfactor, hhalf]

private theorem vonMangoldtTerm_primePower {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (v : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (pa : Nat.Primes × ℕ+) :
    sexticVonMangoldtTerm ψ v m (primePower pa) =
      sexticCoefficientTerm ψ v m pa.1 pa.2 / (m.factorial : ℂ) := by
  rcases pa with ⟨p, a⟩
  have ha : (a : ℕ) ≠ 0 := a.pos.ne'
  have haC : ((a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ha
  have hlog : Real.log ((((p : ℕ) ^ (a : ℕ)) : ℕ) : ℝ) =
      (a : ℕ) * Real.log ((p : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
  have hχ : characterSequence ψ ((p : ℕ) ^ (a : ℕ)) =
      characterSequence ψ (p : ℕ) ^ (a : ℕ) := by
    change ψ (((p : ℕ) ^ (a : ℕ) : ℕ) : ZMod q) = ψ ((p : ℕ) : ZMod q) ^ (a : ℕ)
    rw [Nat.cast_pow, map_pow]
  have hv : LocalUniformity.archimedeanTwist v ((p : ℕ) ^ (a : ℕ)) =
      LocalUniformity.archimedeanTwist ((a : ℕ) * v) (p : ℕ) := by
    unfold LocalUniformity.archimedeanTwist
    rw [hlog, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
    congr 1
    ring
  have hpow (x : ℂ) : x ^ m = x ^ (m - 1) * x := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    exact pow_succ _ _
  have hpC : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  unfold sexticVonMangoldtTerm sexticCoefficientTerm primePower
  dsimp only
  rw [hχ, hv, ArithmeticFunction.vonMangoldt_apply_pow ha,
    ArithmeticFunction.vonMangoldt_apply_prime p.prop, Nat.cast_pow (α := ℂ),
    ← pow_mul, mul_comm (a : ℕ) 2, hpow]
  rw [hlog, Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp [haC, hpC]

theorem sexticCoefficient_vonMangoldt : SexticAbsoluteSpec.vonMangoldtSeriesStatement := by
  classical
  intro q _ ψ v m hm
  let f := sexticVonMangoldtTerm ψ v m
  have hzero (n : ℕ) (hn : ¬ IsPrimePow n) : f n = 0 := by
    simp [f, sexticVonMangoldtTerm, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
  have hterm (pa : Nat.Primes × ℕ+) :
      f (primePowerEquiv pa) = sexticCoefficientTerm ψ v m pa.1 pa.2 / (m.factorial : ℂ) := by
    rw [primePowerEquiv_val]
    exact vonMangoldtTerm_primePower ψ v m hm pa
  have hNorm : Summable (fun n : {n : ℕ // IsPrimePow n} => ‖f n‖) := by
    apply primePowerEquiv.summable_iff.mp
    refine ((summable_sexticCoefficientTerm ψ v m hm).div_const (m.factorial : ℝ)).congr ?_
    intro pa
    rw [Function.comp_apply, hterm, norm_div, Complex.norm_natCast]
  constructor
  · have hi := (summable_subtype_iff_indicator (s := {n : ℕ | IsPrimePow n})
        (f := fun n : ℕ => ‖f n‖)).mp hNorm
    refine hi.congr (fun n => ?_)
    change ({n : ℕ | IsPrimePow n} : Set ℕ).indicator (fun k => ‖f k‖) n = ‖f n‖
    by_cases hn : n ∈ {k : ℕ | IsPrimePow k}
    · exact Set.indicator_of_mem hn _
    · rw [Set.indicator_of_notMem hn, hzero n hn, norm_zero]
  · have hSupport : Function.support f ⊆ {n : ℕ | IsPrimePow n} :=
      fun n hn => by
        by_contra hnp
        exact hn (hzero n hnp)
    have hSupport₂ : Function.support f ⊆ {n : ℕ | 2 ≤ n} :=
      fun _ hn => (hSupport hn).one_lt
    calc
      sexticCoefficient ψ v m =
          ∑' pa : Nat.Primes × ℕ+, f (primePowerEquiv pa) := by
        simp_rw [hterm, tsum_div_const, sexticCoefficient]
      _ = ∑' n : {n : ℕ // IsPrimePow n}, f n :=
        primePowerEquiv.tsum_eq (fun n : {n : ℕ // IsPrimePow n} => f n)
      _ = ∑' n : ℕ, f n := tsum_subtype_eq_of_support_subset hSupport
      _ = ∑' n : {n : ℕ // 2 ≤ n}, f n := (tsum_subtype_eq_of_support_subset hSupport₂).symm

theorem summable_sexticCoefficient_power : SexticAbsoluteSpec.powerSeriesStatement := by
  intro q _ ψ v z hz
  have h := (summable_sexticCoefficientTerms_power ψ v z hz).comp_injective
    (i := Prod.swap) Prod.swap_injective
  obtain ⟨hRows, hSum⟩ := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).1 h
  apply hSum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
  simp only [Prod.swap_prod_mk] at hRows hSum ⊢
  unfold sexticCoefficient
  rw [← tsum_div_const, ← tsum_mul_right]
  exact norm_tsum_le_tsum_norm (hRows m)

theorem summable_sexticCoefficient_principal : SexticAbsoluteSpec.principalMajorantStatement := by
  intro z hz
  exact summable_sexticCoefficient_power (1 : DirichletCharacter ℂ 1) 0 (‖z‖ : ℂ)
    (by simpa [Complex.norm_real] using hz)

end
end OrdinaryV89
