import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SharpHeight
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.InitialHeight
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineFormula
import Mathlib.LinearAlgebra.Vandermonde

open Filter
open scoped BigOperators Topology Matrix

namespace ComplexShiftLimits

open ShiftSpec (Positive)
open AffineDataSpec (AffineForms AffineRow affineCorrelation affineRatio)
open AffineFactorsSpec (AffineCutoffAdmissible AffineModelsAdmissible)
open ResidueSpec (ModelCharacter)

open private deletePrimes_bound from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineSingle

private theorem exists_affineCutoff {k K : ℕ} (forms : AffineForms k)
    (q₀ : Positive) (C : ℝ) (hk : k ≤ K) :
    ∃ Y : ℕ, AffineCutoffAdmissible forms q₀ K C Y := by
  let slopeSum : ℕ := ∑ j, (forms.slope j).val
  let determinant (i j : Fin k) : ℕ :=
    ((forms.slope i).val * forms.intercept j -
      (forms.slope j).val * forms.intercept i : ℤ).natAbs
  let determinantSum : ℕ := ∑ i, ∑ j, determinant i j
  obtain ⟨y, hy⟩ := exists_nat_gt C
  refine ⟨y + 3 + q₀.val + slopeSum + determinantSum, hk, by omega, ?_, by omega, ?_, ?_⟩
  · exact hy.le.trans (by exact_mod_cast (show y ≤ y + 3 + q₀.val + slopeSum + determinantSum by omega))
  · intro j
    have h : (forms.slope j).val ≤ slopeSum :=
      Finset.single_le_sum (f := fun i => (forms.slope i).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · intro i j _
    have hi : (∑ v, determinant i v) ≤ determinantSum :=
      Finset.single_le_sum (f := fun u => ∑ v, determinant u v) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hj : determinant i j ≤ ∑ v, determinant i v :=
      Finset.single_le_sum (f := determinant i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    change determinant i j < _
    omega

private theorem largePrimeMean_norm_le_one (H : Positive → ℂ) (N : Positive)
    (Y : ℕ) (hH : ∀ n, ‖H n‖ ≤ 1) :
    ‖AffineFactorsSpec.affineLargePrimeMean H N Y‖ ≤ 1 := by
  unfold AffineFactorsSpec.affineLargePrimeMean
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast N.pos), one_mul]
  calc
    _ ≤ ∑ n ∈ (Finset.Icc 1 N.val).attach,
        ‖AffineFactorsSpec.restrictAffinePrimes (fun p => Y < p) H
          ⟨n.val, (Finset.mem_Icc.mp n.property).1⟩‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ (Finset.Icc 1 N.val).attach, (1 : ℝ) :=
      Finset.sum_le_sum fun n _ => deletePrimes_bound Y H hH
        ⟨n.val, (Finset.mem_Icc.mp n.property).1⟩
    _ = (N.val : ℝ) := by simp

private theorem affineMomentBound {k K : ℕ} (forms : AffineForms k) (q₀ : Positive)
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) (hk : k ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : Positive) (row : AffineRow k q₀)
      (χ : Fin k → ModelCharacter) (t : Fin k → ℝ),
      AffineModelsAdmissible row N K C χ t → δ ≤ ‖affineCorrelation forms row N‖ →
      ∀ l : Fin k, |∑ j, t j * affineRatio forms j ^ l.val| ≤ M * (N.val : ℝ) ^ l.val := by
  classical
  obtain ⟨Y, hY⟩ := exists_affineCutoff forms q₀ C hk
  obtain ⟨B, hB, hsing⟩ := SingularProduct.affineSingularProductEstimate k
  obtain ⟨N₀, hformula⟩ := affineFormula forms hY (δ / 2) (half_pos hδ)
  have hsmallIntegral : ∀ᶠ Λ : Fin (K + 1) → ℝ in Bornology.cobounded _,
      ‖combinationIntegral K Λ‖ < δ / (2 * (B + 1)) := by
    have hpos : 0 < δ / (2 * (B + 1)) := by positivity
    exact (tendsto_zero_iff_norm_tendsto_zero.mp (combinationIntegral_decay K)).eventually_lt_const hpos
  obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hsmallIntegral
  let S : ℝ := ∑ l : Fin k, ∑ j, |affineRatio forms j ^ l.val|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let M := max R (C * (N₀ : ℝ) ^ K * S)
  have hM : 0 ≤ M := (by positivity : 0 ≤ C * (N₀ : ℝ) ^ K * S).trans (le_max_right _ _)
  refine ⟨M, hM, ?_⟩
  intro N row χ t hmodel hcorr l
  have hN : 1 ≤ (N.val : ℝ) := by exact_mod_cast N.pos
  by_cases hlarge : N₀ ≤ N.val
  · let Λ := AffineFactorsSpec.affineCoefficients forms N K t
    let H := AffineFactorsSpec.affineUntwisted row χ t
    have hH j n : ‖H j n‖ ≤ 1 := SingularProduct.norm_affineUntwisted_le_one row χ t j n
    have hsingBound : ‖AffineFactorsSpec.affineSingularProduct H Y‖ ≤ B :=
      (hsing H (SingularProduct.affineUntwisted_atOne row χ t) hH Y hY.2.1).2.1
    have hsmall := (SingularProduct.affineSmallPrimeFactors forms row χ t Y).2.2.2
    have hmeans : ‖∏ j, AffineFactorsSpec.affineLargePrimeMean (H j) N Y‖ ≤ 1 :=
      (Finset.norm_prod_le _ _).trans
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          (fun j _ => largePrimeMean_norm_le_one (H j) N Y (hH j)))
    let P : ℂ := (∏ j, (ShiftSpec.twist (t j) ((forms.slope j).val * N.val) : ℂ)) *
      AffineFactorsSpec.affineOscillatoryIntegral forms N K t *
      AffineFactorsSpec.affineSmallPrimeMean forms row χ t Y *
      AffineFactorsSpec.affineSingularProduct H Y *
      ∏ j, AffineFactorsSpec.affineLargePrimeMean (H j) N Y
    have herr : ‖affineCorrelation forms row N - P‖ < δ / 2 :=
      hformula N hlarge row χ t hmodel
    have hPlower : δ / 2 < ‖P‖ := by
      have h := norm_add_le (affineCorrelation forms row N - P) P
      rw [sub_add_cancel] at h
      linarith
    have htwist : ‖∏ j, (ShiftSpec.twist (t j) ((forms.slope j).val * N.val) : ℂ)‖ = 1 := by
      simp [norm_prod]
    have hPupper : ‖P‖ ≤ ‖combinationIntegral K Λ‖ * (B + 1) := by
      simp only [P, norm_mul, htwist, one_mul]
      calc
        _ ≤ (‖combinationIntegral K Λ‖ *
            ‖AffineFactorsSpec.affineSmallPrimeMean forms row χ t Y‖) *
            ‖AffineFactorsSpec.affineSingularProduct H Y‖ :=
          mul_le_of_le_one_right (by positivity) hmeans
        _ ≤ ‖combinationIntegral K Λ‖ * (B + 1) :=
          mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) hsmall)
            (hsingBound.trans (by linarith)) (norm_nonneg _) (norm_nonneg _)
    have hΛ : ‖Λ‖ ≤ R := by
      by_contra! h
      have hi := hR (show R ≤ ‖Λ‖ from h.le)
      have hi' : ‖combinationIntegral K Λ‖ < (δ / 2) / (B + 1) := by
        rwa [div_div]
      have hlt := (lt_div_iff₀ (show 0 < B + 1 by positivity)).mp hi'
      exact (not_lt_of_ge (hPlower.le.trans hPupper)) hlt
    let l' : Fin (K + 1) := ⟨l.val, by omega⟩
    have hl : ‖Λ l'‖ ≤ M := (norm_le_pi_norm Λ l').trans (hΛ.trans (le_max_left _ _))
    change ‖(∑ j, t j * affineRatio forms j ^ l.val) / (N.val : ℝ) ^ l.val‖ ≤ M at hl
    have hp : 0 < (N.val : ℝ) ^ l.val := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp] at hl
    exact hl
  · have hN₀ : (N.val : ℝ) ≤ N₀ := by exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hlarge))
    have hpower : (N.val : ℝ) ^ K ≤ (N₀ : ℝ) ^ K :=
      pow_le_pow_left₀ (by positivity) hN₀ _
    have ht j : |t j| ≤ C * (N₀ : ℝ) ^ K :=
      (hmodel j).2.2.trans (mul_le_mul_of_nonneg_left hpower hC.le)
    have hlS : (∑ j, |affineRatio forms j ^ l.val|) ≤ S :=
      Finset.single_le_sum (f := fun l : Fin k => ∑ j, |affineRatio forms j ^ l.val|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    calc
      _ ≤ ∑ j, |t j * affineRatio forms j ^ l.val| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (C * (N₀ : ℝ) ^ K) * |affineRatio forms j ^ l.val| := by
        simp only [abs_mul]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ht j) (abs_nonneg _)
      _ = (C * (N₀ : ℝ) ^ K) * ∑ j, |affineRatio forms j ^ l.val| := by rw [Finset.mul_sum]
      _ ≤ C * (N₀ : ℝ) ^ K * S := mul_le_mul_of_nonneg_left hlS (by positivity)
      _ ≤ M := le_max_right _ _
      _ ≤ M * (N.val : ℝ) ^ l.val := le_mul_of_one_le_right hM (one_le_pow₀ hN)

private theorem vandermondeMomentBound {k : ℕ} (α : Fin k → ℝ) (hα : Function.Injective α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x : ℝ), 1 ≤ x → ∀ (M : ℝ), 0 ≤ M → ∀ (t : Fin k → ℝ),
      (∀ l : Fin k, |∑ j, t j * α j ^ l.val| ≤ M * x ^ l.val) →
      ∀ j, |t j| ≤ (D * M) * x ^ (k - 1) := by
  classical
  let V := Matrix.vandermonde α
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hα)
  let D : ℝ := ∑ j : Fin k, ∑ l : Fin k, |V⁻¹ l j|
  refine ⟨D, Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  intro x hx M hM t hm j
  have ht : (t ᵥ* V) ᵥ* V⁻¹ = t := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv V hV, Matrix.vecMul_one]
  have hm' (l : Fin k) : |(t ᵥ* V) l| ≤ M * x ^ (k - 1) :=
    (hm l).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) hM)
  have hDj : (∑ l : Fin k, |V⁻¹ l j|) ≤ D :=
    Finset.single_le_sum (f := fun j => ∑ l, |V⁻¹ l j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  calc
    |t j| = |∑ l, (t ᵥ* V) l * V⁻¹ l j| :=
      congrArg (fun v : Fin k → ℝ => |v j|) ht.symm
    _ ≤ ∑ l, |(t ᵥ* V) l * V⁻¹ l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, (M * x ^ (k - 1)) * |V⁻¹ l j| := by
      simp only [abs_mul]
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hm' l) (abs_nonneg _)
    _ = (M * x ^ (k - 1)) * ∑ l, |V⁻¹ l j| := by rw [Finset.mul_sum]
    _ ≤ (M * x ^ (k - 1)) * D := mul_le_mul_of_nonneg_left hDj (by positivity)
    _ = (D * M) * x ^ (k - 1) := by ring

theorem sharpHeight : SharpHeightSpec.sharpHeightStatement := by
  classical
  intro k forms q₀ δ hδ
  obtain ⟨C, hC, hpreliminary⟩ := initialHeight forms q₀ δ hδ
  obtain ⟨M, hM, hmoments⟩ := affineMomentBound forms q₀ C δ hC hδ (le_max_right 2 k)
  obtain ⟨D, _, hfrequency⟩ := vandermondeMomentBound (affineRatio forms) forms.distinctRatios
  let A := max C (max M (D * M))
  have hCA : C ≤ A := le_max_left _ _
  have hMA : M ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hDA : D * M ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, hC.trans_le hCA, ?_⟩
  intro N row hcorr
  choose χ t hχ hd ht using hpreliminary N row hcorr
  have hmodels : AffineModelsAdmissible row N (max 2 k) C χ t := fun j => ⟨hχ j, hd j, ht j⟩
  have hm := hmoments N row χ t hmodels hcorr
  have hN : 1 ≤ (N.val : ℝ) := by exact_mod_cast N.pos
  refine ⟨χ, t, fun j => ⟨(hχ j).trans hCA, (hd j).trans hCA, ?_⟩, fun l => ?_⟩
  · exact (hfrequency (N.val : ℝ) hN M hM t hm j).trans
      (mul_le_mul_of_nonneg_right hDA (by positivity))
  · exact (hm l).trans (mul_le_mul_of_nonneg_right hMA (by positivity))

end ComplexShiftLimits
