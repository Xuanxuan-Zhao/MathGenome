import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.HeightExample
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TaylorConverse
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Separate
import Batteries.Tactic.OpenPrivate

open Filter
open scoped Asymptotics BigOperators

namespace LocalUniformity.HeightExample

open private twist_norm rough_as_distance from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Separate

private theorem twist_multiplicative (t : ℝ) :
    CompletelyMultiplicative (archimedeanTwist t) := by
  intro m n hm hn
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [archimedeanTwist, archimedeanTwist, archimedeanTwist, Nat.cast_mul,
    Real.log_mul hm' hn', Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem twist_cancel (t : ℝ) (n : ℕ) :
    archimedeanTwist t n * archimedeanTwist (-t) n = 1 := by
  simp only [archimedeanTwist, ← Complex.exp_add, Complex.ofReal_neg,
    neg_mul, add_neg_cancel, Complex.exp_zero]

private theorem dyadic_twist_lower (X t : ℝ) (hX : 2 ≤ X) :
    (1 / 2 : ℝ) * X ≤
      ‖∑ n ∈ (ShortInterval.mk X X).integers,
        zeroExtend (archimedeanTwist t) n *
          conjugate (characterSequence (1 : DirichletCharacter ℂ 1) n.toNat) *
          archimedeanTwist (-t) n.toNat‖ := by
  have hc : ((ShortInterval.mk X X).integers.card : ℝ) =
      (⌊X + X⌋ : ℝ) - (⌊X⌋ : ℝ) := by
    have h := Int.card_Ioc_of_le ⌊X⌋ ⌊X + X⌋
      (Int.floor_mono (by linarith))
    exact_mod_cast h
  have hsum :
      (∑ n ∈ (ShortInterval.mk X X).integers,
        zeroExtend (archimedeanTwist t) n *
          conjugate (characterSequence (1 : DirichletCharacter ℂ 1) n.toNat) *
          archimedeanTwist (-t) n.toNat) =
        ∑ _n ∈ (ShortInterval.mk X X).integers, (1 : ℂ) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hx : X < (n : ℝ) := ((mem_integers _ _).mp hn).1
    have hn' : 0 < n := by exact_mod_cast (show 0 < (n : ℝ) by linarith)
    rw [zeroExtend, ite_eq_left hn', characterSequence_mod_one _ _, conjugate, star_one, mul_one]
    exact twist_cancel t n.toNat
  rw [hsum]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  linarith [Int.floor_le X, Int.lt_floor_add_one (X + X)]

private theorem rough_le_full (X R t v : ℝ) {q : ℕ} [NeZero q]
    (ξ : DirichletCharacter ℂ q) :
    roughDistanceSq X R (archimedeanTwist t) ξ v ≤
      pretentiousDistanceSq (archimedeanTwist t) (characterTwist ξ v) X := by
  rw [rough_as_distance, pretentiousDistanceSq]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro p _ _
  apply div_nonneg _ (Nat.cast_nonneg p)
  apply sub_nonneg.mpr
  refine (Complex.re_le_norm _).trans ?_
  simpa [norm_mul, characterTwist, characterSequence, conjugate, twist_norm] using ξ.norm_le_one (p : ZMod q)

theorem heightExample : HeightExampleSpec.heightExampleStatement := by
  intro j hj
  obtain ⟨η, H₀, hη, hH₀, hTaylor⟩ :=
    TaylorConverse.taylorConverse j hj (1 / 2) 1 1 (by norm_num) le_rfl le_rfl
  refine ⟨η, hη, ?_⟩
  intro X H hX hH hsmall
  dsimp only
  let τ : ℕ → ℝ := fun i => (X i / H i) ^ j
  have hhalf : ∀ᶠ i in atTop, H i ≤ (1 / 2 : ℝ) * X i := by
    filter_upwards [hsmall.bound (show 0 < (1 / 2 : ℝ) by norm_num),
      hX.eventually_ge_atTop 2, hH.eventually_ge_atTop 1] with i h iX iH
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ H i by linarith),
      abs_of_nonneg (show 0 ≤ X i by linarith)] using h
  have hbounded (t : ℝ) : OneBounded (archimedeanTwist t) :=
    fun n _ => (twist_norm t n).le
  refine ⟨fun i => ⟨hbounded (τ i), twist_multiplicative (τ i)⟩, ?_, ?_⟩
  · filter_upwards [hX.eventually_ge_atTop 2, hH.eventually_ge_atTop H₀, hhalf]
      with i iX iH ih
    have hpos : 0 < H i := by linarith
    have ht : 0 ≤ τ i := pow_nonneg (div_nonneg (by linarith) hpos.le) _
    exact hTaylor (X i) (H i) iH (by linarith) _ (hbounded (τ i))
      1 (by norm_num) 1 (τ i) (by simp [abs_of_nonneg ht, τ])
      (dyadic_twist_lower (X i) (τ i) iX)
  · intro Q V hsmallV A
    obtain ⟨γ, hγ, _, hsep⟩ := Separate.separation
    have hlog : Tendsto (fun i => modelLogLog (X i)) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hX)
    have hcut : Tendsto (fun i => Real.sqrt (modelCutoff (X i))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_exp_atTop.comp
        ((tendsto_pow_atTop two_ne_zero).comp hlog))
    have hbound : Tendsto (fun i => 20 * γ * modelLogLog (X i)) atTop atTop :=
      hlog.const_mul_atTop (by positivity)
    filter_upwards [hX.eventually_ge_atTop 2, hH.eventually_ge_atTop 1, hhalf,
      hX.eventually hsep, hlog.eventually_gt_atTop (j : ℝ),
      hcut.eventually_ge_atTop (max 1 Q), hbound.eventually_ge_atTop A,
      hsmallV.bound (show 0 < (1 / 2 : ℝ) by norm_num)] with
      i iX iH ih isep ilog icut iA iV
    intro q _ ξ hprim hcond v hv
    have hratio : 2 ≤ X i / H i := (le_div_iff₀ (by linarith)).2 (by linarith)
    have ht : 2 ≤ τ i := calc
      2 = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ τ i := pow_le_pow_left₀ (by norm_num) hratio _
    have htHeight : τ i < modelHeight (X i) := calc
      τ i ≤ (X i) ^ j := pow_le_pow_left₀ (by linarith) (div_le_self (by linarith) iH) _
      _ < modelHeight (X i) := by
        rw [modelHeight, ← Real.rpow_natCast]
        exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) ilog
    have hvhalf : |v| ≤ τ i / 2 := calc
      |v| ≤ V i := hv
      _ ≤ ‖V i‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ τ i / 2 := by
        rw [show τ i / 2 = (1 / 2 : ℝ) * τ i by ring]
        change ‖V i‖ ≤ (1 / 2 : ℝ) * ‖τ i‖ at iV
        simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ τ i by linarith)] using iV
    have hgap : 1 ≤ |τ i - v| := by
      have h := (abs_le.mp hvhalf).2
      exact (show 1 ≤ τ i - v by linarith).trans (le_abs_self _)
    let χ : DirichletCharacter ℂ 1 := 1
    have hχ := DirichletCharacter.isPrimitive_one_level_one (R := ℂ)
    have hχcond : (χ.conductor : ℝ) ≤ Real.sqrt (modelCutoff (X i)) := by
      change χ.conductor = 1 at hχ
      rw [hχ, Nat.cast_one]
      exact (le_max_left _ _).trans icut
    have hrough := (isep 1 q χ ξ hχ hprim hχcond
      (hcond.trans ((le_max_right _ _).trans icut)) (τ i) v
      (by simpa only [abs_of_nonneg (show 0 ≤ τ i by linarith)] using htHeight.le)
      (hvhalf.trans ((show τ i / 2 ≤ τ i by linarith).trans htHeight.le))).1 (Or.inr hgap)
    have heq : characterTwist χ (τ i) = archimedeanTwist (τ i) := by
      funext n
      rw [characterTwist, characterSequence_mod_one χ n, one_mul]
    rw [heq] at hrough
    exact iA.trans (hrough.trans (rough_le_full (X i) (modelCutoff (X i)) (τ i) v ξ))

end LocalUniformity.HeightExample
