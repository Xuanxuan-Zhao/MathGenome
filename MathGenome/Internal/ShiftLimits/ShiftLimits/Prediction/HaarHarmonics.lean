import MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.HarmonicDistance
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.TorusTests
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.HaarHarmonics
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory
open scoped ComplexConjugate

namespace ShiftLimits

open private harmonic_condExp_iff from MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.HarmonicDistance

noncomputable section

private theorem fourierMoment_circleHaar_of_ne_zero {a : ℤ} (ha : a ≠ 0) :
    fourierMoment circleHaar a = 0 := by
  let c := Circle.exp (Real.pi / (a : ℝ))
  have hcast : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hc : c ^ a ≠ 1 := by
    dsimp [c]
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hcast]
    exact Circle.exp_pi_ne_one
  have hc' : (c : ℂ) ^ a ≠ 1 := by
    intro h
    exact hc (Circle.coe_eq_one.mp ((Circle.coe_zpow c a).trans h))
  let ν := (circleHaar : Measure Circle)
  have : ν.IsMulLeftInvariant := by
    change (Measure.haarMeasure _).IsMulLeftInvariant
    infer_instance
  have h := integral_mul_left_eq_self (μ := ν) (fun z : Circle ↦ (z : ℂ) ^ a) c
  simp only [Circle.coe_mul, mul_zpow, integral_const_mul] at h
  have hzero : ((c : ℂ) ^ a - 1) * (∫ z : Circle, (z : ℂ) ^ a ∂ν) = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc')

private def translate (i : ℤ) : Path Circle ≃ᵐ Path Circle where
  toFun x j := x (j + i)
  invFun x j := x (j - i)
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp
  measurable_toFun := Measurable.of_eval fun j ↦ measurable_pi_apply (j + i)
  measurable_invFun := Measurable.of_eval fun j ↦ measurable_pi_apply (j - i)

private theorem measurePreserving_translate (μ : ProcessLaw Circle) (hμ : Stationary μ)
    (i : ℤ) : MeasurePreserving (translate i) (μ : Measure (Path Circle)) μ := by
  have h₁ : MeasurePreserving (translate 1) (μ : Measure (Path Circle)) μ := by
    refine ⟨(translate 1).measurable, ?_⟩
    exact (ProbabilityMeasure.toMeasure_map _).symm.trans
      (congrArg ProbabilityMeasure.toMeasure hμ)
  have hneg : MeasurePreserving (translate (-1)) (μ : Measure (Path Circle)) μ := by
    simpa only [show ⇑(translate 1).symm = ⇑(translate (-1)) by
      funext x j
      change x (j - 1) = x (j + -1)
      rw [sub_eq_add_neg]] using MeasurePreserving.symm (translate 1) h₁
  induction i using Int.induction_on with
  | zero =>
      simpa only [show ⇑(translate 0) = id by funext x j; change x (j + 0) = x j; rw [add_zero]]
        using (MeasurePreserving.id (μ : Measure (Path Circle)))
  | succ i ih =>
      convert ih.comp h₁ using 1
      funext x j
      change x (j + (i + 1)) = x ((j + i) + 1)
      rw [add_assoc]
  | pred i ih =>
      convert ih.comp hneg using 1
      funext x j
      change x (j + (-(i : ℤ) - 1)) = x ((j + -(i : ℤ)) + -1)
      rw [sub_eq_add_neg, add_assoc]

private theorem zpow_neg_eq_conj (z : Circle) (a : ℤ) :
    (z : ℂ) ^ (-a) = conj ((z : ℂ) ^ a) := by
  rw [← Circle.coe_zpow, zpow_neg, Circle.coe_inv_eq_conj, Circle.coe_zpow]

private theorem originMixedMoment_eq_zero (f : Phase) (μ : ProcessLaw Circle)
    (hμ : IsOrdinaryShiftLimit f.circleExtend μ)
    (hD : ∀ k : ℕ, 0 < k → OrdinaryV89.D (f ^ (k : ℤ)).toArithmeticSequence)
    (a : ℤ) (ha : a ≠ 0) (H : Finset ℤ) (hH : 0 ∉ H) (b : ℤ → ℤ) :
    (∫ x, (x 0 : ℂ) ^ a * circleMonomial H b x ∂(μ : Measure (Path Circle))) = 0 := by
  have hpos (c : ℤ) (hc : 0 < c) (d : ℤ → ℤ) :
      (∫ x, (x 0 : ℂ) ^ c * circleMonomial H d x ∂(μ : Measure (Path Circle))) = 0 := by
    have hDc : OrdinaryV89.D (f ^ c).toArithmeticSequence := by
      simpa only [Int.toNat_of_nonneg hc.le] using hD c.toNat (by omega : 0 < c.toNat)
    exact (harmonic_condExp_iff μ c).mp ((harmonicDistance_iff f c hc.ne').mp hDc μ hμ) H hH d
  rcases lt_or_gt_of_ne ha with hn | hp
  · have h := hpos (-a) (neg_pos.mpr hn) (fun j ↦ -b j)
    have hconj (x : Path Circle) :
        (x 0 : ℂ) ^ (-a) * circleMonomial H (fun j ↦ -b j) x =
          conj ((x 0 : ℂ) ^ a * circleMonomial H b x) := by
      simp only [MomentsSpec.circleMonomial, map_mul, map_prod, zpow_neg_eq_conj]
    simp_rw [hconj, integral_conj] at h
    apply (starRingEnd ℂ).injective
    simpa only [map_zero] using h
  · exact hpos a hp b

private theorem processMoment_eq_zero_of_origin (μ : ProcessLaw Circle) (hμ : Stationary μ)
    (H : Finset ℤ) (a : ℤ → ℤ) (i : ℤ) (hi : i ∈ H)
    (hzero : ∀ (K : Finset ℤ), 0 ∉ K → ∀ b : ℤ → ℤ,
      (∫ x, (x 0 : ℂ) ^ a i * circleMonomial K b x ∂(μ : Measure (Path Circle))) = 0) :
    processMoment μ H a = 0 := by
  let e := (Equiv.addRight (-i)).toEmbedding
  let K := (H.erase i).map e
  have hK : 0 ∉ K := by
    intro h
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp h
    have : j = i := by
      change j + -i = 0 at hji
      omega
    exact Finset.notMem_erase i H (this ▸ hj)
  let b (j : ℤ) := a (j + i)
  rw [← hzero K hK b, ← (measurePreserving_translate μ hμ i).integral_comp']
  apply integral_congr_ae
  filter_upwards with x
  change (∏ j ∈ H, (x j : ℂ) ^ a j) =
    (x (0 + i) : ℂ) ^ a i * ∏ j ∈ K, (x (j + i) : ℂ) ^ a (j + i)
  rw [zero_add, ← Finset.mul_prod_erase H (fun j ↦ (x j : ℂ) ^ a j) hi, Finset.prod_map]
  simp [e]

/-- All ordinary shift limits are independent Haar phases exactly when each
positive power satisfies the strong aperiodicity test. -/
theorem haarHarmonics_iff : HaarHarmonicsSpec.haarHarmonicsStatement := by
  intro f
  constructor
  · intro h k hk
    have hka : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    apply (harmonicDistance_iff f (k : ℤ) hka).mpr
    intro μ hμ
    rw [h μ hμ]
    apply (harmonic_condExp_iff _ _).mpr
    intro H hH b
    let a := Function.update b 0 (k : ℤ)
    have hm := (processLaw_eq_iid_iff_moments (iid circleHaar) circleHaar).mp rfl (insert 0 H) a
    rw [Finset.prod_eq_zero (f := fun j ↦ fourierMoment circleHaar (a j))
      (Finset.mem_insert_self _ _)
      (fourierMoment_circleHaar_of_ne_zero (by simpa [a] using hka))] at hm
    rw [← hm]
    apply integral_congr_ae
    filter_upwards with x
    change (x 0 : ℂ) ^ (k : ℤ) * (∏ i ∈ H, (x i : ℂ) ^ b i) =
      ∏ i ∈ insert 0 H, (x i : ℂ) ^ a i
    rw [Finset.prod_insert hH]
    simp only [a, Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hi0 : i ≠ 0 := fun hi0 ↦ hH (hi0 ▸ hi)
    rw [Function.update_of_ne hi0]
  · intro h μ hμ
    obtain ⟨N, hN⟩ := hμ
    have hstat := stationary_of_isShiftLimitAlong _ N μ hN
    apply (processLaw_eq_iid_iff_moments μ circleHaar).mpr
    intro H a
    by_cases ha : ∃ i ∈ H, a i ≠ 0
    · obtain ⟨i, hi, hai⟩ := ha
      rw [Finset.prod_eq_zero (f := fun j ↦ fourierMoment circleHaar (a j)) hi (fourierMoment_circleHaar_of_ne_zero hai)]
      exact processMoment_eq_zero_of_origin μ hstat H a i hi
        (originMixedMoment_eq_zero f μ ⟨N, hN⟩ h (a i) hai)
    · have hz (i : ℤ) (hi : i ∈ H) : a i = 0 := by
        by_contra hne
        exact ha ⟨i, hi, hne⟩
      rw [Finset.prod_congr rfl (fun i hi ↦ by rw [hz i hi, fourierMoment_zero]),
        Finset.prod_const_one]
      have hprod (x : Path Circle) : circleMonomial H a x = 1 := by
        change (∏ i ∈ H, (x i : ℂ) ^ a i) = 1
        exact Finset.prod_eq_one fun i hi ↦ by rw [hz i hi, zpow_zero]
      change (∫ x, circleMonomial H a x ∂(μ : Measure (Path Circle))) = 1
      simp [hprod]

end
end ShiftLimits
