import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C01_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Symbols

noncomputable section
namespace FourVolumes.EQ01.C01_07
open Spatial.Spec Symbols.Spec Spec Complex
variable {n : ℕ}

private lemma evaluate (p : Space (n+1)) (f : Index (n+1) 2 → ℂ) :
    (∑ a, f a * complexify (heat n p a 0 0)) =
      f (timeIndex n) - ∑ j : Fin n, f (spaceIndex j) := by
  classical
  simp only [heat, complexify, RCLike.re_to_real, RCLike.im_to_real,
    ofReal_zero, zero_mul, add_zero, ofReal_sub, ofReal_sum,
    mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp [apply_ite Complex.ofReal, mul_ite]

private lemma purePower (z : Space (n+1)) (i : Fin (n+1)) (k : ℕ) :
    frequencyPower (Multiset.replicate k i) z = (I * z i)^k := by
  unfold frequencyPower
  rw [Finset.prod_eq_single i]
  · rw [Multiset.count_replicate_self]
  · intro j _ hj
    simp [Multiset.count_replicate, Ne.symm hj]
  · simp

private lemma spatialSum (τ : ℝ) (ξ : Space n) :
    (∑ j : Fin n, frequencyPower (spaceIndex j).2.val (freq τ ξ)) =
      -(‖ξ‖ : ℂ)^2 := by
  rw [← ofReal_pow, EuclideanSpace.real_norm_sq_eq, ofReal_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change frequencyPower (Multiset.replicate 2 j.succ) _ = _
  rw [purePower, mul_pow, I_sq]
  simp [freq]

private lemma ordinary (p : Space (n+1)) (τ : ℝ) (ξ : Space n) :
    principalSymbol (heat n) p (freq τ ξ) 0 0 = (‖ξ‖ : ℂ)^2 := by
  classical
  unfold principalSymbol degreeSymbol
  rw [Matrix.sum_apply, Finset.sum_filter]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have h := evaluate p (fun a => if a.1.val = 2 then frequencyPower a.2.val (freq τ ξ) else 0)
  simp only [ite_mul, zero_mul] at h
  rw [h]
  simpa [timeIndex, spaceIndex] using congrArg Neg.neg (spatialSum τ ξ)

private lemma full (p : Space (n+1)) (τ : ℝ) (ξ : Space n) :
    heatSymbol p τ ξ = I * τ + (‖ξ‖ : ℂ)^2 := by
  unfold heatSymbol fullSymbol
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [evaluate p (fun a => frequencyPower a.2.val (freq τ ξ)), spatialSum]
  change frequencyPower (Multiset.replicate 1 0) _ - _ = _
  rw [purePower]
  simp [freq]

private lemma conormal (p : Space (n+1)) :
    gradient (time n) p = freq 1 (0 : Space n) := by
  change WithLp.toLp 2 (fun i => fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ)
    (0 : Fin (n+1)))) p (P201Specs.coordinate _ i)) = _
  rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1))).fderiv]
  ext i
  cases i using Fin.cases <;>
    simp [P201Specs.coordinate, P102.U4.coordinateVector, freq, EuclideanSpace.proj]

theorem twoOrders : Spec.twoOrders := by
  intro n p
  refine ⟨ordinary p, ?_, ?_⟩
  · intro hp
    refine ⟨⟨hp, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1))).contDiff.contDiffAt, ?_⟩, ?_⟩
    · rw [conormal]
      intro h
      have := congrArg (fun z : Space (n+1) => z 0) h
      simp [freq] at this
    · intro h
      have hu : IsUnit (principalSymbol (heat n) p (gradient (time n) p)) := h.2
      rw [conormal] at hu
      have hz : principalSymbol (heat n) p (freq 1 0) = 0 := by
        ext i j
        fin_cases i
        fin_cases j
        simpa using ordinary p 1 0
      exact hu.ne_zero hz
  · intro τ ξ
    refine ⟨full p τ ξ, ?_, ?_⟩
    · intro r
      rw [full, full, norm_smul, Real.norm_eq_abs, ofReal_mul, ofReal_mul, mul_pow,
        ← ofReal_pow, sq_abs]
      push_cast
      ring
    · rw [full, ← ofReal_pow]
      constructor
      · intro h
        have hi := congrArg Complex.im h
        have hr := congrArg Complex.re h
        simp [-Complex.ofReal_pow] at hi hr
        exact ⟨hi, hr⟩
      · rintro ⟨rfl, rfl⟩
        simp

end FourVolumes.EQ01.C01_07
