import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.Marks
import Mathlib.Analysis.PSeries

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Topology RealInnerProductSpace

namespace ShiftLimits

variable {N : ℕ → ℕ+} {d : ℕ}

private theorem primeMarkSecondMoment_quadratic (n : ℕ) (b : ℕ → MarkVector d)
    (v : MarkVector d) :
    v ⬝ᵥ primeMarkSecondMoment n b *ᵥ v =
      ∑ p ∈ primesUpTo n, ⟪v, b p⟫ ^ 2 / (p : ℝ) := by
  simp only [dotProduct, Matrix.mulVec, primeMarkSecondMoment, MarksSpec.primeMarkSecondMoment,
    Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := MarksSpec.primesUpTo n)]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem MarkData.directional_secondMoment_tendsto (data : MarkData N d) (v : MarkVector d) :
    Tendsto (fun j => ∑ p ∈ primesUpTo (N j), ⟪v, data.marks j p⟫ ^ 2 / (p : ℝ))
      atTop (𝓝 (v ⬝ᵥ data.covariance *ᵥ v)) := by
  simp_rw [← primeMarkSecondMoment_quadratic, dotProduct, Matrix.mulVec]
  apply tendsto_finsetSum
  intro i _
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ ?_)
  intro k _
  exact (data.second_moment_tendsto i k).mul tendsto_const_nhds

theorem MarkData.covariance_posSemidef (data : MarkData N d) : data.covariance.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i k
    rw [star_trivial]
    refine tendsto_nhds_unique (data.second_moment_tendsto k i)
      ((data.second_moment_tendsto i k).congr fun j => ?_)
    simp [MarksSpec.primeMarkSecondMoment, mul_comm]
  · intro x
    rw [star_trivial]
    exact ge_of_tendsto' (data.directional_secondMoment_tendsto (WithLp.toLp 2 x))
      fun _ => Finset.sum_nonneg fun _ _ => by positivity

private theorem norm_directionalMark_le (n : ℕ) (b : ℕ → MarkVector d) (v : MarkVector d)
    {p : ℕ} (hp : p ∈ primesUpTo n) :
    ‖⟪v, b p⟫‖ ≤ ‖v‖ * maxPrimeMarkNorm n b := by
  refine (norm_inner_le_norm v (b p)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
  exact_mod_cast
    (Finset.le_sup (f := fun q => ‖b q‖₊) hp :
      ‖b p‖₊ ≤ (primesUpTo n).sup fun q => ‖b q‖₊)

private noncomputable def maxDirectionalMark (data : MarkData N d) (v : MarkVector d) (j : ℕ) : ℝ :=
  ↑((primesUpTo (N j)).sup fun p => ‖⟪v, data.marks j p⟫‖₊)

theorem MarkData.max_directionalMark_tendsto (data : MarkData N d) (v : MarkVector d) :
    Tendsto (fun j => (↑((primesUpTo (N j)).sup
      (fun p => ‖⟪v, data.marks j p⟫‖₊)) : ℝ)) atTop (𝓝 0) := by
  change Tendsto (maxDirectionalMark data v) atTop (𝓝 0)
  refine squeeze_zero (g := fun j => ‖v‖ * maxPrimeMarkNorm (N j) (data.marks j))
    (fun _ => NNReal.coe_nonneg _) (fun j => ?_) ?_
  · have h : 0 ≤ ‖v‖ * maxPrimeMarkNorm (N j) (data.marks j) :=
      mul_nonneg (norm_nonneg v) (NNReal.coe_nonneg _)
    rw [maxDirectionalMark, ← Real.coe_toNNReal _ h, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro p hp
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h]
    exact norm_directionalMark_le _ _ _ hp
  · simpa only [mul_zero] using (tendsto_const_nhds (x := ‖v‖)).mul data.max_norm_tendsto

theorem MarkData.directional_squareDenominator_tendsto (data : MarkData N d)
    (v : MarkVector d) :
    Tendsto (fun j => ∑ p ∈ primesUpTo (N j), ⟪v, data.marks j p⟫ ^ 2 / (p : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have hsum : Summable (fun p : ℕ => 1 / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine squeeze_zero
    (g := fun j => (maxDirectionalMark data v j) ^ 2 * ∑' p : ℕ, 1 / (p : ℝ) ^ 2)
    (fun _ => Finset.sum_nonneg fun _ _ => by positivity) ?_ ?_
  · intro j
    calc
      _ ≤ ∑ p ∈ primesUpTo (N j), (maxDirectionalMark data v j) ^ 2 * (1 / (p : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro p hp
        have hle : ‖⟪v, data.marks j p⟫‖ ≤ maxDirectionalMark data v j :=
          NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun q => ‖⟪v, data.marks j q⟫‖₊) hp)
        have hsq : ⟪v, data.marks j p⟫ ^ 2 ≤ (maxDirectionalMark data v j) ^ 2 := by
          rw [Real.norm_eq_abs] at hle
          calc
            _ = |⟪v, data.marks j p⟫| ^ 2 := (sq_abs _).symm
            _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hle _
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ ((p : ℝ) ^ 2)⁻¹)
      _ ≤ (maxDirectionalMark data v j) ^ 2 * ∑' p : ℕ, 1 / (p : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun p hp => by positivity))
          (sq_nonneg _)
  · simpa only [maxDirectionalMark, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
      ((data.max_directionalMark_tendsto v).pow 2).mul_const
        (∑' p : ℕ, 1 / (p : ℝ) ^ 2)

theorem MarkData.charFun_markGaussian (data : MarkData N d) (v : MarkVector d) :
    charFun (markGaussian data.covariance : Measure (MarkVector d)) v =
      Complex.exp (-(↑(v ⬝ᵥ data.covariance *ᵥ v) : ℂ) / 2) := by
  change charFun (multivariateGaussian 0 data.covariance) v = _
  rw [charFun_multivariateGaussian data.covariance_posSemidef]
  simp [neg_div]

theorem MarkData.map_markGaussian_inner (data : MarkData N d) (v : MarkVector d) :
    (markGaussian data.covariance : Measure (MarkVector d)).map (fun x => ⟪v, x⟫) =
      gaussianReal 0 (v ⬝ᵥ data.covariance *ᵥ v).toNNReal := by
  let μ := multivariateGaussian 0 data.covariance
  change μ.map (innerSL ℝ v) = _
  rw [IsGaussian.map_eq_gaussianReal, (innerSL ℝ v).integral_comp_id_comm IsGaussian.integrable_id]
  have hmean : ∫ x, x ∂μ = 0 := integral_id_multivariateGaussian
  rw [hmean, map_zero]
  congr 1
  change Var[fun x => ⟪v, x⟫; μ].toNNReal = _
  rw [← covarianceBilin_self (μ := μ) IsGaussian.memLp_two_id v,
    covarianceBilin_multivariateGaussian data.covariance_posSemidef]

theorem MarkData.map_markGaussian_inner_of_zero (data : MarkData N d) (v : MarkVector d)
    (h : v ⬝ᵥ data.covariance *ᵥ v = 0) :
    (markGaussian data.covariance : Measure (MarkVector d)).map (fun x => ⟪v, x⟫) =
      Measure.dirac 0 := by
  rw [data.map_markGaussian_inner, h, Real.toNNReal_zero, gaussianReal_zero_var]

end ShiftLimits
