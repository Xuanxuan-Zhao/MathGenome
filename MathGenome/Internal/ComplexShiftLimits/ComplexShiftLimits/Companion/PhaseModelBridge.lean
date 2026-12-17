import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.AnalyticData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PhaseModelBridge

open LocalUniformity
open scoped BigOperators

namespace ComplexShiftLimits.Companion.PhaseModelBridge

open PhaseModelBridgeSpec

noncomputable section

theorem roughPrime_coprime : roughPrimeCoprimeStatement := by
  intro X a _ hA p hp hR
  have hcut : 1 ≤ modelCutoff X := Real.one_le_exp (sq_nonneg _)
  have hlevel : ((a.xi.level : ℕ) : ℝ) ≤ modelCutoff X := by
    have hc : a.xi.character.conductor = (a.xi.level : ℕ) := a.xi.primitive
    exact (hc ▸ hA.1).trans (Real.sqrt_le_self_iff.mpr (Or.inr hcut))
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hle : (p : ℝ) ≤ ((a.xi.level : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd a.xi.level.pos hd
  exact (not_le_of_gt hR) (hle.trans hlevel)

private theorem twistPhase_eq_at_rough_prime {X : ℝ} {a : ModelPair}
    (hX : ModelSpec.LargeScale X) (hA : AnalyticDataSpec.AdmissiblePair X a)
    {p : ℕ} (hp : p.Prime) (hR : modelCutoff X < (p : ℝ)) :
    (AnalyticDataSpec.twistPhase a.xi a.tau).toArithmeticSequence p =
      characterTwist a.xi.character a.tau p := by
  have hnd := hp.coprime_iff_not_dvd.mp (roughPrime_coprime X a hX hA p hp hR)
  have hc : a.xi.character.conductor = (a.xi.level : ℕ) := a.xi.primitive
  have hχ := (ShiftLimits.Phase.characterStar_apply_prime a.xi p hp).1 (by simpa only [hc] using hnd)
  change ((ShiftLimits.Phase.characterStar a.xi p * ShiftLimits.Phase.twist a.tau p :
    Circle) : ℂ) = _
  rw [Circle.coe_mul, ← ShiftLimits.Phase.toArithmeticSequence_apply,
    ← ShiftLimits.Phase.toArithmeticSequence_apply, hχ,
    ShiftLimits.Phase.twist_toArithmeticSequence _ _ hp.pos]
  rfl

private theorem characterTwist_norm_at_rough_prime {X : ℝ} {a : ModelPair}
    (hX : ModelSpec.LargeScale X) (hA : AnalyticDataSpec.AdmissiblePair X a)
    {p : ℕ} (hp : p.Prime) (hR : modelCutoff X < (p : ℝ)) :
    ‖characterTwist a.xi.character a.tau p‖ = 1 := by
  rw [← twistPhase_eq_at_rough_prime hX hA hp hR]
  exact Circle.norm_coe _

private theorem phase_not_zero (f : ShiftSpec.Phase) :
    ¬ ModelSpec.ZeroOnPositive f.toArithmeticSequence := by
  intro h
  exact Circle.coe_ne_zero (f 1) (h 1 Nat.one_pos)

private theorem phase_apply_pow (f : ShiftSpec.Phase) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    f.toArithmeticSequence (p ^ k) = f.toArithmeticSequence p ^ k := by
  induction k with
  | zero => simp [ShiftLimits.Phase.toArithmeticSequence]
  | succ k ih =>
    change (f (p ^ (k + 1)) : ℂ) = (f p : ℂ) ^ (k + 1)
    change (f (p ^ k) : ℂ) = (f p : ℂ) ^ k at ih
    rw [pow_succ p, f.map_mul (pow_pos hp k) hp, Circle.coe_mul, ih, pow_succ]

theorem model_phase : modelPhaseStatement := by
  intro f X a hX hA
  let v (p : ℕ) : Circle :=
    if (p : ℝ) ≤ modelCutoff X then f p else AnalyticDataSpec.twistPhase a.xi a.tau p
  refine ⟨ShiftSpec.ofPrimeValues v, fun n _ => ?_⟩
  change Circle.coeHom (∏ p ∈ n.primeFactors, v p ^ n.factorization p) =
    ModelSpec.model f.toArithmeticSequence X a n
  rw [ModelSpec.model, ite_eq_right (phase_not_zero f), map_prod]
  unfold modelSequence
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  dsimp only [v]
  by_cases hR : (p : ℝ) ≤ modelCutoff X
  · rw [ite_eq_left hR, ite_eq_left hR, map_pow]
    exact (phase_apply_pow f hp'.pos _).symm
  · rw [ite_eq_right hR, ite_eq_right hR, map_pow]
    exact congrArg (· ^ n.factorization p) (twistPhase_eq_at_rough_prime hX hA hp'
      (lt_of_not_ge hR))

theorem model_prime_pow : modelPrimePowStatement := by
  intro f X a _ _ p k hp hk
  change ModelSpec.model f.toArithmeticSequence X a (p ^ k) = _
  rw [ModelSpec.model, ite_eq_right (phase_not_zero f)]
  exact ModelData.model_prime_pow (modelCutoff X) f.toArithmeticSequence a.xi.character a.tau
    p k hp hk

private theorem conjugate_archimedeanTwist (v : ℝ) (n : ℕ) :
    conjugate (archimedeanTwist v n) = archimedeanTwist (-v) n := by
  simp only [archimedeanTwist, conjugate, RCLike.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1
  ring

private theorem roughDistance_eq_of_norm_one {X : ℝ} {a : ModelPair}
    (hX : ModelSpec.LargeScale X) (hA : AnalyticDataSpec.AdmissiblePair X a)
    {f : ArithmeticSequence}
    (hf : ∀ p : ℕ, p.Prime → modelCutoff X < (p : ℝ) → ‖f p‖ = 1) :
    AnalyticDataSpec.roughDistance X f a =
      2 * roughDistanceSq X (modelCutoff X) f a.xi.character a.tau := by
  unfold AnalyticDataSpec.roughDistance AnalyticDataSpec.roughPrimeDistance roughDistanceSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp, hR⟩ := Finset.mem_filter.mp hp
  have hp' : p.Prime := (Finset.mem_filter.mp hp).2
  have hterm : ‖f p - characterTwist a.xi.character a.tau p‖ ^ 2 =
      2 * (1 - (f p * conjugate (characterSequence a.xi.character p) *
        archimedeanTwist (-a.tau) p).re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hf p hp' hR, characterTwist_norm_at_rough_prime hX hA hp' hR]
    change _ - 2 * (f p * conjugate (characterTwist a.xi.character a.tau p)).re = _
    have hconj : conjugate (characterTwist a.xi.character a.tau p) =
        conjugate (characterSequence a.xi.character p) * archimedeanTwist (-a.tau) p := by
      simp only [characterTwist, conjugate, star_mul']
      exact congrArg (star (characterSequence a.xi.character p) * ·)
        (conjugate_archimedeanTwist a.tau p)
    rw [hconj, ← mul_assoc]
    ring
  rw [hterm, mul_div_assoc]

theorem roughDistance_eq_two_mul : roughDistanceStatement := by
  intro f X a hX hA
  exact roughDistance_eq_of_norm_one hX hA (fun p _ _ => Circle.norm_coe (f p))

theorem roughPairDistance_eq_two_mul : roughPairDistanceStatement := by
  intro X a b hX ha hb
  exact roughDistance_eq_of_norm_one hX hb
    (fun _ hp hR => characterTwist_norm_at_rough_prime hX ha hp hR)

end

end ComplexShiftLimits.Companion.PhaseModelBridge
