import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.TailMatrix
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.OrderedTerms
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.SpecificCodomains.Pi

noncomputable section
open D13Unified Ch07.EvolutionMatrix Ch07.LinearSystemExistence Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02.TailMatrix

variable {n : ℕ}
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def major (k a t r : ℝ) := k / Real.exp (a*t) * Real.exp (a*r)

private lemma major_bound {a : ℝ} (ha : a < 0) (k t : ℝ) :
    IntegrableOn (major k a t) (Ici t) ∧
    (∫ r in Ici t, major k a t r) = k / (-a) := by
  constructor
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi ha t).const_mul _
  · unfold major
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi ha]
    have := Real.exp_pos (a*t)
    field_simp

private def eucl (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] Vec n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

private abbrev op (B : Mat n) := matrixOperatorIn (eucl n) B

private lemma op_norm (B : Mat n) : ‖op B‖ = euclideanOperatorNorm B := by
  rfl

private lemma transfer (B D : Mat n) (x : Vec n) :
    energy (Bᵀ * D * B) x = energy D (op B x) := by
  unfold energy
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  rfl

private def test (x : Vec n) : Mat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => energy B x
      map_add' := by intros; simp [energy, Matrix.add_mulVec, dotProduct_add]
      map_smul' := by intros; simp [energy, Matrix.smul_mulVec, dotProduct_smul] }

private def tr (n : ℕ) : Mat n →L[ℝ] Mat n :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap

private def basisVec (i : Fin n) : Vec n := WithLp.toLp 2 (Pi.single i 1)

private lemma polar (B : Mat n) (h : Bᵀ = B) (i j : Fin n) :
    (energy B (basisVec i + basisVec j) - energy B (basisVec i) -
      energy B (basisVec j)) / 2 = B i j := by
  have e : B j i = B i j := congrArg (fun D : Mat n => D i j) h
  simp [energy, basisVec, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    single_dotProduct, e]
  ring

private lemma integrable_matrix {F : ℝ → Mat n} {t : ℝ}
    (hs : ∀ r ≥ t, (F r)ᵀ = F r)
    (he : ∀ x, IntegrableOn (fun r => energy (F r) x) (Ici t)) :
    IntegrableOn F (Ici t) := by
  let T : (Fin n → Fin n → ℝ) →L[ℝ] Mat n :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hi : Integrable (fun r i j => F r i j) (volume.restrict (Ici t)) := by
    refine integrable_pi_iff.mpr fun i => integrable_pi_iff.mpr fun j => ?_
    apply ((((he (basisVec i + basisVec j)).sub (he (basisVec i))).sub
      (he (basisVec j))).div_const 2).congr
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    exact polar _ (hs r hr) i j
  exact T.integrable_comp hi


variable {A Q : ℝ → Mat n} {t r : ℝ}

private lemma reverse_bound (hA : ContinuousOn A (Ici 0))
    (hb : BddAbove ((euclideanOperatorNorm ∘ A) '' Ici 0))
    (ht : 0 ≤ t) (hr : r ∈ Icc t (t+1)) :
    ‖op (U ray A t r)‖ ≤ Real.exp (supNorm A) := by
  have hL : ∀ u ≥ t, ‖op (A u)‖ ≤ supNorm A := by
    intro u hu
    rw [op_norm]
    exact le_csSup hb ⟨u, ht.trans hu, rfl⟩
  have hc : ContinuousOn (fun u => ‖op (A u)‖) (Ici 0) :=
    ((matrixOperatorInMap (eucl n)).continuous.comp_continuousOn hA).norm
  refine (norm_bound_in ℝ n (eucl n) ray A r (ht.trans hr.1) hA t ht).trans ?_
  rw [min_eq_right hr.1, max_eq_left hr.1]
  apply Real.exp_le_exp.mpr
  have hi : IntervalIntegrable (fun u => ‖op (A u)‖) volume t r :=
    (hc.mono (by rw [uIcc_of_le hr.1]; exact fun u hu => ht.trans hu.1)).intervalIntegrable
  refine (intervalIntegral.integral_mono_on hr.1 hi
    (intervalIntegrable_const (c := supNorm A)) (fun u hu => hL u hu.1)).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  exact mul_le_of_le_one_left ((norm_nonneg _).trans (hL t le_rfl)) (by linarith [hr.2])

private lemma lower_norm (hA : ContinuousOn A (Ici 0))
    (hb : BddAbove ((euclideanOperatorNorm ∘ A) '' Ici 0))
    (ht : 0 ≤ t) (hr : r ∈ Icc t (t+1)) (x : Vec n) :
    Real.exp (-2 * supNorm A) * ‖x‖ ^ 2 ≤ ‖op (U ray A r t) x‖ ^ 2 := by
  have inv : op (U ray A t r) (op (U ray A r t) x) = x := by
    change WithLp.toLp 2 (U ray A t r *ᵥ (U ray A r t *ᵥ x.ofLp)) = x
    rw [Matrix.mulVec_mulVec, composition ℝ n ray A hA r (ht.trans hr.1) t ht t ht,
      U_self ray A t ht hA, Matrix.one_mulVec]
  have h := (op (U ray A t r)).le_of_opNorm_le (reverse_bound hA hb ht hr)
    (op (U ray A r t) x)
  rw [inv] at h
  have h' : Real.exp (-supNorm A) * ‖x‖ ≤ ‖op (U ray A r t) x‖ := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact h
  rw [show -2 * supNorm A = -supNorm A + -supNorm A by ring, Real.exp_add,
    ← sq, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h' _

theorem bounds : statement := by
  intro d A Q C α m M hA hb ha decay hQ hm hq t ht
  have hu : ContinuousOn (fun r => evolution ray A r t) (Ici 0) :=
    continuousOn_U ray A t ht hA
  have hc : ContinuousOn (kernel A Q t) (Ici t) :=
    ((((tr d).continuous.comp_continuousOn hu).mul hQ).mul hu).mono (Ici_subset_Ici.mpr ht)
  have hs : ∀ r ≥ t, (kernel A Q t r)ᵀ = kernel A Q t r := by
    intro r hr
    simp only [kernel, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hq r (ht.trans hr)).1, Matrix.mul_assoc]
  have nonneg : ∀ x r, t ≤ r → 0 ≤ energy (kernel A Q t r) x := by
    intro x r hr
    unfold kernel
    rw [transfer]
    exact (mul_nonneg hm.le (sq_nonneg _)).trans ((hq r (ht.trans hr)).2 _).1
  have neg : -2 * α < 0 := by linarith
  have upper : ∀ x r, t ≤ r → energy (kernel A Q t r) x ≤
      major (M * C^2 * ‖x‖^2) (-2 * α) t r := by
    intro x r hr
    unfold kernel
    rw [transfer]
    by_cases hx : x = 0
    · simp [hx, energy, major]
    have hM : 0 ≤ M := by
      have h := (hq t ht).2 x
      exact nonneg_of_mul_nonneg_left
        ((mul_nonneg hm.le (sq_nonneg _)).trans (h.1.trans h.2)) (by positivity)
    have hd := (op (evolution ray A r t)).le_of_opNorm_le
      ((op_norm _).le.trans (decay t ht r hr)) x
    refine ((hq r (ht.trans hr)).2 _).2.trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hM).trans_eq ?_
    unfold major
    rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add,
      show -α * (r-t) + -α * (r-t) = -2 * α * r - -2 * α * t by ring, Real.exp_sub]
    ring
  have hi : ∀ x, IntegrableOn (fun r => energy (kernel A Q t r) x) (Ici t) := by
    intro x
    have hcx : ContinuousOn (fun r => energy (kernel A Q t r) x) (Ici t) :=
      (test x).continuous.comp_continuousOn hc
    refine Integrable.mono' (major_bound neg (M * C^2 * ‖x‖^2) t).1
      (hcx.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (nonneg x r hr)]
    exact upper x r hr
  have hK := integrable_matrix hs hi
  refine ⟨hK, ?_, ?_⟩
  · change tr d (∫ r in Ici t, kernel A Q t r) = _
    erw [← (tr d).integral_comp_comm (φ := kernel A Q t) hK]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    exact hs r hr
  intro x
  have he : energy (P A Q t) x = ∫ r in Ici t, energy (kernel A Q t r) x :=
    ((test x).integral_comp_comm (φ := kernel A Q t) hK).symm
  rw [he]
  constructor
  · have hsub : Icc t (t+1) ⊆ Ici t := fun _ h => h.1
    refine le_trans ?_ (setIntegral_mono_set (hi x) ?_ (ae_of_all _ hsub))
    · let k := m * Real.exp (-2 * supNorm A) * ‖x‖^2
      calc
        _ = ∫ _r in Icc t (t+1), k := by
          rw [setIntegral_const, Real.volume_real_Icc, add_sub_cancel_left,
            max_eq_left zero_le_one, one_smul]
        _ ≤ _ := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) ((hi x).mono_set hsub)
            measurableSet_Icc ?_
          intro r hr
          unfold kernel k
          rw [transfer, mul_assoc]
          exact (mul_le_mul_of_nonneg_left (lower_norm hA hb ht hr x) hm.le).trans
            ((hq r (ht.trans hr.1)).2 _).1
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
      exact nonneg x r hr
  · obtain ⟨hiM, hv⟩ := major_bound neg (M * C^2 * ‖x‖^2) t
    refine (setIntegral_mono_on (hi x) hiM measurableSet_Ici (upper x)).trans_eq ?_
    rw [hv]
    ring

end FourVolumes.EQ02.TailMatrix
