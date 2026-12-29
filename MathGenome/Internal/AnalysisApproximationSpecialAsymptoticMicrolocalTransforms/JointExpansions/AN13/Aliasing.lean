import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Periodic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Aliasing

noncomputable section
namespace JointExpansions.AN13.Periodic
open MeasureTheory

abbrev sampleMean := Specs.JointExpansions.AN13.Periodic.sampleMean

theorem sampleMean_mode (n : ℕ) (hn : 1 ≤ n) (k : ℤ) :
    sampleMean n (mode k) = if (n : ℤ) ∣ k then 1 else 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  let c := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    unfold c
    exact mul_ne_zero (mul_ne_zero two_ne_zero hp) Complex.I_ne_zero
  let z := Complex.exp (k * c / n)
  have hz : z ^ n = 1 := by
    unfold z
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn']
    exact Complex.exp_int_mul_two_pi_mul_I k
  have he : z = 1 ↔ (n : ℤ) ∣ k := by
    rw [show z = Complex.exp (k * c / n) from rfl, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨l, hl⟩
      refine ⟨l, ?_⟩
      have h : (k : ℂ) = n * (l : ℂ) := by
        apply mul_right_cancel₀ hc
        rw [(div_eq_iff hn').mp hl]
        unfold c
        ring
      exact_mod_cast h
    · rintro ⟨l, rfl⟩
      refine ⟨l, ?_⟩
      push_cast
      unfold c
      field_simp
  have hj (j : ℕ) :
      mode k ((2 * Real.pi * j / n : ℝ) : Circle) = z ^ j := by
    rw [mode_coe]
    unfold z c
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  unfold sampleMean Specs.JointExpansions.AN13.Periodic.sampleMean
  simp_rw [hj]
  split_ifs with h
  · simp [he.mpr h, hn']
  · rw [geom_sum_eq (mt he.mp h), hz]
    simp

private theorem integral_mode (k : ℤ) :
    (∫ x, mode k x ∂haar) = if k = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) k) 0
  simpa [fourierCoeff, Pi.single_apply, eq_comm, mode, P102.Periodic.mode,
    haar, P102.Periodic.haar] using h

theorem aliasing (n : ℕ) (hn : 1 ≤ n) (a : ℤ → ℂ) (f : Circle → ℂ)
    (ha : Summable (fun k => ‖a k‖))
    (hf : ∀ x, HasSum (fun k => a k * mode k x) (f x)) :
    sampleMean n f - (∫ x, f x ∂haar) =
      ∑' l : {l : ℤ // l ≠ 0}, a (l.val * (n : ℤ)) := by
  have hs : HasSum (fun k => a k * sampleMean n (mode k)) (sampleMean n f) := by
    let t (j : ℕ) : Circle := ((2 * Real.pi * j / n : ℝ) : Circle)
    have h := hasSum_sum (s := Finset.range n)
      (f := fun j k => a k * mode k (t j)) (a := fun j => f (t j))
      (fun j _ => hf (t j))
    refine (h.mul_left (n : ℂ)⁻¹).congr_fun fun k => ?_
    unfold sampleMean Specs.JointExpansions.AN13.Periodic.sampleMean
    rw [← Finset.mul_sum]
    exact mul_left_comm _ _ _
  have hi : HasSum (fun k => a k * (∫ x, mode k x ∂haar)) (∫ x, f x ∂haar) := by
    have hint (k : ℤ) : Integrable (fun x => a k * mode k x) haar :=
      ((mode k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
    have hnorm (k : ℤ) (x : Circle) : ‖mode k x‖ = 1 := _root_.Circle.norm_coe _
    have h := hasSum_integral_of_summable_integral_norm hint (by
      simpa only [norm_mul, hnorm, mul_one, integral_const, probReal_univ, one_smul] using ha)
    simp_rw [fun x => (hf x).tsum_eq, integral_const_mul] at h
    exact h
  let g (l : {l : ℤ // l ≠ 0}) := l.val * (n : ℤ)
  have hn' : (n : ℤ) ≠ 0 := by omega
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (mul_right_cancel₀ hn' h)
  have h := hs.sub hi
  simp_rw [sampleMean_mode n hn, integral_mode] at h
  have h' := (hg.hasSum_iff (f := fun k => a k * (if (n : ℤ) ∣ k then 1 else 0) -
      a k * (if k = 0 then 1 else 0)) (by
        intro k hk
        by_cases h0 : k = 0
        · simp [h0]
        have hd : ¬ (n : ℤ) ∣ k := by
          rintro ⟨l, rfl⟩
          exact hk ⟨⟨l, right_ne_zero_of_mul h0⟩, mul_comm _ _⟩
        simp [hd, h0])).mpr h
  symm
  apply HasSum.tsum_eq
  refine h'.congr_fun fun l => ?_
  simp [Function.comp, g, l.property, Nat.ne_of_gt hn]

end JointExpansions.AN13.Periodic
