import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SeparatedContacts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.IndependentMax
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_GAUSS_MAX
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_JOHN_GAUSSIAN

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace
noncomputable section
namespace JointAnalysis.AN08
open John

variable {n m : ℕ}

private def projections (v : Fin m → Space n) : Space n →L[ℝ] Space m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => innerSL ℝ (v i))

private lemma increment_sq (v : Fin m → Space n) (i j : Fin m) :
    (∫ x : Space m, (x i - x j)^2 ∂(stdGaussian (Space n)).map (projections v)) =
      ‖v i - v j‖^2 := by
  rw [integral_map (projections v).continuous.aemeasurable (by fun_prop)]
  change (∫ x, (⟪v i, x⟫ - ⟪v j, x⟫)^2 ∂stdGaussian (Space n)) = _
  simp_rw [← inner_sub_left]
  let L := InnerProductSpace.toDual ℝ (Space n) (v i - v j)
  have h := variance_dual_stdGaussian L
  rw [variance_eq_integral L.continuous.aemeasurable, integral_strongDual_stdGaussian] at h
  simpa only [L, sub_zero, LinearIsometryEquiv.norm_map, InnerProductSpace.toDual_apply_apply] using h

private def maxCoord [NeZero m] (x : Space m) := univ.sup' univ_nonempty x.ofLp

private lemma maxCont [NeZero m] : Continuous (maxCoord (m := m)) :=
  Continuous.finset_sup'_apply (f := fun i : Fin m => fun x : Space m => x i)
    univ_nonempty (by intros; fun_prop)

private def smallBasis (i : Fin m) : Space m :=
  (1/4 : ℝ) • EuclideanSpace.single i 1

private lemma smallMax [NeZero m] :
    (∫ x, maxCoord x ∂(stdGaussian (Space m)).map (projections smallBasis)) =
    (1/4 : ℝ) * ∫ x : Fin m → ℝ, univ.sup' univ_nonempty x
      ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  rw [integral_map (projections smallBasis).continuous.aemeasurable maxCont.aestronglyMeasurable,
    ← map_pi_stdGaussian m, integral_map (by fun_prop)
      (show Continuous (fun x : Space m => maxCoord (projections smallBasis x)) from
        maxCont.comp (projections smallBasis).continuous).aestronglyMeasurable,
    ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change univ.sup' univ_nonempty (fun i => ⟪smallBasis i, WithLp.toLp 2 x⟫) = _
  simp [smallBasis, real_inner_smul_left, EuclideanSpace.inner_single_left]
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' univ_nonempty x
  apply le_antisymm
  · exact sup'_le _ _ fun j hj => mul_le_mul_of_nonneg_left (le_sup' x hj) (by norm_num)
  · rw [he]
    exact le_sup' (fun j => (4 : ℝ)⁻¹ * x j) hi

private lemma compare [NeZero m] (v : Fin m → Space n)
    (sep : ∀ i j, i ≠ j → 1 / 2 ≤ dist (v i) (v j)) :
    (1/4 : ℝ) * (∫ x : Fin m → ℝ, univ.sup' univ_nonempty x
      ∂Measure.pi (fun _ => gaussianReal 0 1)) ≤
      ∫ x, maxCoord (projections v x) ∂stdGaussian (Space n) := by
  rw [← smallMax, ← integral_map (projections v).continuous.aemeasurable
    maxCont.aestronglyMeasurable]
  refine gaussianMaxComparison ⟨n, projections v, rfl⟩ ⟨m, projections smallBasis, rfl⟩ ?_
  intro i j
  rw [increment_sq, increment_sq]
  by_cases hij : i = j
  · simp [hij]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← dist_eq_norm (v i) (v j)]
  refine le_trans (norm_sub_le _ _) (le_trans ?_ (sep i j hij))
  norm_num [smallBasis, norm_smul]

private lemma supported [NeZero n] [NeZero m] (p : Seminorm ℝ (Space n))
    (hj : IsJohnPosition {x | p x ≤ 1}) (v : Fin m → Space n)
    (hs : ∀ i x, |⟪v i, x⟫| ≤ p x) :
    (∫ x, maxCoord (projections v x) ∂stdGaussian (Space n)) ≤
      ∫ x, p x ∂stdGaussian (Space n) := by
  have cp : Continuous p := Seminorm.continuous' (r := 1) (by
    rw [p.closedBall_zero_eq]
    exact Filter.mem_of_superset (Metric.closedBall_mem_nhds _ zero_lt_one) hj.1)
  have hi : Integrable id (stdGaussian (Space n)) := IsGaussian.integrable_id
  have ip : Integrable p (stdGaussian (Space n)) := by
    refine hi.norm.mono' cp.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖p x‖ ≤ ‖x‖
    rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg p _)]
    by_cases hx : x = 0
    · simp [hx]
    have h : p (‖x‖⁻¹ • x) ≤ 1 := hj.1 (show ‖x‖⁻¹ • x ∈ Metric.closedBall 0 1 by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_smul_inv_norm (𝕜 := ℝ) hx).le)
    rwa [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),
      inv_mul_eq_div, div_le_iff₀ (norm_pos_iff.mpr hx), one_mul] at h
  have bound (x : Space n) : ‖maxCoord (projections v x)‖ ≤ p x := by
    obtain ⟨i, _, he⟩ := exists_mem_eq_sup' univ_nonempty (projections v x).ofLp
    rw [maxCoord, he, Real.norm_eq_abs]
    exact hs i x
  exact integral_mono (ip.mono' (maxCont.comp (projections v).continuous).aestronglyMeasurable
    (ae_of_all _ bound)) ip fun x => (le_abs_self _).trans (bound x)

private lemma enoughDirections [NeZero n] (p : Seminorm ℝ (Space n))
    (hp : ∀ x, p x = 0 → x = 0) (hj : IsJohnPosition {x | p x ≤ 1}) :
    ∃ (m : ℕ) (v : Fin m → Space n), 2 ≤ m ∧ n ≤ 2*m ∧
      (∀ i j, i ≠ j → 1 / 2 ≤ dist (v i) (v j)) ∧ ∀ i x, |⟪v i, x⟫| ≤ p x := by
  obtain ⟨m,v,hm,_,hu,_,hd,hs⟩ := separatedContacts p hp hj
  by_cases h : 2 ≤ m
  · exact ⟨m,v,h,by omega,hd,hs⟩
  have hn := NeZero.ne n
  let i : Fin m := ⟨0, by omega⟩
  have he : 1 / 2 ≤ dist (v i) (-v i) := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hu]
    norm_num
  refine ⟨2, fun j => if j = 0 then v i else -v i, le_rfl, by omega, ?_, ?_⟩
  · intro j k hjk
    have hr : 1 / 2 ≤ dist (-v i) (v i) := by rwa [dist_comm]
    fin_cases j <;> fin_cases k <;> simp [-one_div] at hjk ⊢ <;> assumption
  · intro j x
    dsimp only
    split
    · exact hs i x
    · simpa only [inner_neg_left, abs_neg] using hs i x

private lemma logBound (h : n ≤ 2*m) :
    Real.sqrt (Real.log ((n : ℝ) + 1)) ≤ 2 * Real.sqrt (Real.log ((m : ℝ) + 1)) := by
  have hl := Real.log_nonneg (show 1 ≤ (m : ℝ) + 1 by simp)
  have hn : (n : ℝ) ≤ 2 * m := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity : 0 < (n : ℝ) + 1)
    (show (n : ℝ) + 1 ≤ ((m : ℝ) + 1)^2 by nlinarith)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hl]
  exact ⟨by positivity, by linarith⟩

theorem johnGaussian : Specs.johnGaussian := by
  obtain ⟨c,hc,hmax⟩ := independent_gaussian_max.{0}
  refine ⟨c / 8, by positivity, ?_⟩
  intro n hn p hp hj
  obtain ⟨m,v,hm,hsize,hd,hs⟩ := enoughDirections p hp hj
  have : NeZero m := ⟨by omega⟩
  let μ := fun _ : Fin m => gaussianReal 0 1
  have hi : iIndepFun (fun i (x : Fin m → ℝ) => x i) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have h := hmax m hm (Measure.pi μ) _ hi (fun i => (measurePreserving_eval μ i).hasLaw)
  refine le_trans ?_ ((compare v hd).trans (supported p hj v hs))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1/4))
  exact (mul_le_mul_of_nonneg_left (logBound hsize) (by positivity : 0 ≤ c / 8)).trans_eq
    (by ring)

end JointAnalysis.AN08
