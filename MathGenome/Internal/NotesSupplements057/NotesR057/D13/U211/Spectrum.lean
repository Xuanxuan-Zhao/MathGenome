import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D13.U211.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

namespace NotesR057.D13.U211
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : Type v} [Fintype n] [DecidableEq n]

private theorem transport (A : E →L[ℝ] E) (μ : ℂ) (L : ℂ →L[ℝ] E)
    (h : ∀ z, A (L z) = L (μ * z)) (t : ℝ) (z : ℂ) :
    NormedSpace.exp (t • A) (L z) = L (Complex.exp (t * μ) * z) := by
  let := FiniteDimensional.complete ℝ E
  let R : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).flip z
  have hp (k : ℕ) : ((t • A) ^ k) (L z) = L (((t : ℂ) * μ) ^ k * z) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, smul_apply,
        h, ← map_smul, Complex.real_smul, pow_succ', mul_assoc, mul_assoc]
  rw [Complex.exp_eq_exp_ℂ]
  have ha := (ContinuousLinearMap.apply ℝ E (L z)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  have hb := (L.comp R).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((t : ℂ) * μ))
  simp only [map_smul, ContinuousLinearMap.apply_apply, hp] at ha
  simp only [map_smul, ContinuousLinearMap.comp_apply] at hb
  exact ha.unique hb

private theorem coordinates (b : Module.Basis n ℝ E) (A : E →L[ℝ] E)
    (μ : ℂ) (v : n → ℂ)
    (hv : (Matrix.toLinAlgEquiv' ((LinearMap.toMatrix b b A.toLinearMap).map Complex.ofReal))
      v = μ • v) :
    ∃ L : ℂ →L[ℝ] E, (∀ z i, b.equivFun (L z) i = (z * v i).re) ∧
      ∀ z, A (L z) = L (μ * z) := by
  let L : ℂ →L[ℝ] E := b.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (v i)))
  have hL (z : ℂ) : b.equivFun (L z) = fun i => (z * v i).re :=
    b.equivFun.apply_symm_apply _
  refine ⟨L, fun z i => congrFun (hL z) i, fun z => b.equivFun.injective ?_⟩
  have e := LinearMap.toMatrix_mulVec_repr b b A.toLinearMap (L z)
  change _ = b.equivFun (A (L z)) at e
  rw [← e, hL]
  change (LinearMap.toMatrix b b A.toLinearMap).mulVec (b.equivFun (L z)) = _
  rw [hL]
  ext i
  have hi := congrFun hv i
  rw [Matrix.toLinAlgEquiv'_apply, Pi.smul_apply, smul_eq_mul] at hi
  rw [mul_comm μ z, mul_assoc, ← hi, Matrix.mulVec, Matrix.mulVec, dotProduct,
    dotProduct, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply, mul_left_comm z]
  simp [Complex.mul_re]

private theorem rateBound (a b K r : ℝ) (hr : 0 < r)
    (h : ∀ t : ℝ, 0 ≤ t → Real.exp (t * a) * r ≤ K * Real.exp (b * t)) :
    a ≤ b := by
  have hk : r ≤ K := by simpa using h 0 le_rfl
  by_contra! hab
  have hd := sub_pos.mpr hab
  let t := (K / r) / (a - b)
  have ht : 0 ≤ t := (div_nonneg (div_nonneg (hr.le.trans hk) hr.le) hd.le)
  have he : Real.exp (K / r) ≤ K / r := by
    rw [le_div_iff₀ hr, show K / r = t * a - b * t by
      rw [mul_comm b, ← mul_sub]; exact (div_mul_cancel₀ _ hd.ne').symm,
      Real.exp_sub, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
    exact h t ht
  linarith [Real.add_one_le_exp (K / r)]

theorem spectralBound : Specs.NotesR057.D13.U211.spectralBound.{u,v} := by
  intro E _ _ _ n _ _ b A C α _ _ decay μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv.2
  change v i ≠ 0 at hi
  obtain ⟨L, coord, intertwine⟩ := coordinates b A μ v hv.apply_eq_smul
  let p := (b.coord i).toContinuousLinearMap
  apply rateBound μ.re (-α) (‖p‖ * C * (‖L 1‖ + ‖L Complex.I‖)) ‖v i‖ (norm_pos_iff.mpr hi)
  intro t ht
  let w := Complex.exp (t * μ)
  have estimate (z : ℂ) :
      |(w * z * v i).re| ≤ ‖p‖ * (C * Real.exp (-α * t) * ‖L z‖) := by
    rw [← coord, ← Real.norm_eq_abs]
    change ‖p (L (w * z))‖ ≤ _
    rw [show L (w * z) = NormedSpace.exp (t • A) (L z) from
      (transport A μ L intertwine t z).symm]
    exact (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left (decay t ht _) (norm_nonneg _))
  have h₁ := estimate 1
  rw [mul_one] at h₁
  have h₂ := estimate Complex.I
  rw [mul_right_comm, Complex.mul_I_re, abs_neg] at h₂
  have hw : ‖w‖ = Real.exp (t * μ.re) := by
    simp [w, Complex.norm_exp]
  rw [← hw, ← norm_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end NotesR057.D13.U211
