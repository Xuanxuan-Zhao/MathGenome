import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.SpectralBound
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ExpBlocks
import MathGenome.Internal.ODEDynamics.D13Unified.Ch07.SpectralDecay

noncomputable section
open Filter Matrix D13Unified.Ch07
open scoped Topology Matrix.Norms.Operator
namespace FourVolumes.EQ02.SpectralBound
set_option backward.isDefEq.respectTransparency false

variable {𝕂 : Type} [RCLike 𝕂] {n : ℕ}

private def emb : 𝕂 →+* ℂ where
  toFun z := (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im]

private lemma emb_norm (z : 𝕂) : ‖emb z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, RCLike.norm_sq_eq_def]
  simp [emb]

lemma norm_complex_exp (A : Matrix (Fin n) (Fin n) 𝕂) (t : ℝ) :
    ‖linearExponential A t‖ = ‖matrixExp (complexMatrix A) t‖ := by
  let φ : Matrix (Fin n) (Fin n) 𝕂 →+* Matrix (Fin n) (Fin n) ℂ := emb.mapMatrix
  have hc : Continuous (emb : 𝕂 → ℂ) := by
    change Continuous (fun z : 𝕂 => (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I)
    fun_prop
  have hφ : Continuous φ := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact hc.comp ((continuous_apply j).comp (continuous_apply i))
  have he : φ (linearExponential A t) = matrixExp (complexMatrix A) t := by
    change φ (NormedSpace.exp (t • A)) = NormedSpace.exp (t • complexMatrix A)
    rw [NormedSpace.map_exp φ hφ]
    congr 1
    ext i j
    all_goals
      simp [φ, emb, complexMatrix, Matrix.smul_apply, RCLike.smul_re, RCLike.smul_im, mul_assoc]
  rw [← he, linfty_opNorm_def, linfty_opNorm_def]
  have hn (z : 𝕂) : ‖emb z‖₊ = ‖z‖₊ := Subtype.ext (emb_norm z)
  simp [φ, hn]

variable (B : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
local notation "T" => (toLinAlgEquiv' B : Module.End ℂ (Fin n → ℂ))

private lemma shifted (v : Fin n → ℂ)
    (h : v ∈ Module.End.maxGenEigenspace T μ) :
    ∃ k : ℕ, ((B - μ • 1) ^ k) *ᵥ v = 0 := by
  obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace T μ v).mp h
  exact ⟨k, by simpa only [← Matrix.toLinAlgEquiv'_apply, map_pow, map_sub, map_smul,
    map_one] using hk⟩

private lemma orbit (v : Fin n → ℂ) (m : ℕ) (h : ((B - μ • 1) ^ m) *ᵥ v = 0)
    (t : ℝ) : matrixExp B t *ᵥ v = Complex.exp (μ * t) •
      ∑ j ∈ Finset.range m, (t ^ j / (j.factorial : ℝ)) • (((B - μ • 1) ^ j) *ᵥ v) := by
  conv_lhs => rw [← add_sub_cancel (μ • (1 : Matrix (Fin n) (Fin n) ℂ)) B]
  rw [matrixExp_scalar_add, smul_mulVec, matrixExp_mulVec_of_annihilated _ _ _ h]

private lemma eigenNorm (v : Fin n → ℂ) (hv : v ∈ Module.End.eigenspace T μ) (t : ℝ) :
    ‖matrixExp B t *ᵥ v‖ = Real.exp (μ.re * t) * ‖v‖ := by
  have ha : B *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hv
  rw [orbit B μ v 1 (by simp [sub_mulVec, smul_mulVec, ha])]
  simp [norm_smul, Complex.norm_exp]

private lemma axis (C : ℝ) (hb : ∀ t : ℝ, 0 ≤ t → ‖matrixExp B t‖ ≤ C)
    (hz : μ.re = 0) :
    Module.End.maxGenEigenspace T μ = Module.End.eigenspace T μ := by
  apply le_antisymm _ Module.End.eigenspace_le_maxGenEigenspace
  intro v hv
  obtain ⟨k,hk⟩ := shifted B μ v hv
  let N := B - μ • 1
  suffices N *ᵥ v = 0 by
    apply Module.End.mem_eigenspace_iff.mpr
    change B *ᵥ v = μ • v
    simpa [N, sub_mulVec, smul_mulVec, sub_eq_zero] using this
  clear hv
  change (N ^ k) *ᵥ v = 0 at hk
  induction k generalizing v with
  | zero =>
    simp at hk
    simp [hk]
  | succ k ih =>
    have h2 : (N ^ 2) *ᵥ v = 0 := by
      rw [pow_two, ← mulVec_mulVec]
      apply ih
      rwa [mulVec_mulVec, ← pow_succ]
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (eventually_gt_atTop ((C * ‖v‖ + ‖v‖) / ‖N *ᵥ v‖))).exists
    have h := (linfty_opNorm_mulVec (matrixExp B t) v).trans
      (mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg _))
    rw [orbit B μ v 2 h2, norm_smul, Complex.norm_exp] at h
    have hh : ‖v + t • (N *ᵥ v)‖ ≤ C * ‖v‖ := by
      simpa [N, hz, Finset.sum_range_succ] using h
    have ha := norm_sub_le (v + t • (N *ᵥ v)) v
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at ha
    exact (not_lt_of_ge (ha.trans (add_le_add_left hh _))) ((div_lt_iff₀ hp).mp ht')

private lemma lower (he : Module.End.HasEigenvalue T μ) (t : ℝ) :
    Real.exp (μ.re * t) ≤ ‖matrixExp B t‖ := by
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv.2)
  rw [← eigenNorm B μ v hv.1]
  exact linfty_opNorm_mulVec _ _

theorem decay_iff : Types.decay_iff := by
  intro 𝕂 _ n A
  simp_rw [norm_complex_exp]
  constructor
  · intro h μ he
    by_contra! hn
    obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (h.eventually (gt_mem_nhds zero_lt_one))).exists
    exact (not_lt_of_ge ((Real.one_le_exp (mul_nonneg hn ht)).trans
      (lower _ μ he t))) ht'
  · intro h
    apply tendsto_zero_iff_norm_tendsto_zero.mp
    simpa using matrixExp_weighted_tendsto_zero (complexMatrix A) 0
      (fun μ he => by simpa using h μ he)

private def criterion : Prop :=
  ∀ z : ℂ, Module.End.HasEigenvalue T z → z.re ≤ 0 ∧
    (z.re = 0 → Module.End.maxGenEigenspace T z = Module.End.eigenspace T z)

private lemma partBound (hs : criterion B) (v : Fin n → ℂ)
    (hv : v ∈ Module.End.maxGenEigenspace T μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖matrixExp B t *ᵥ v‖ ≤ C := by
  by_cases hz : v = 0
  · exact ⟨0, le_rfl, fun t _ => by simp [hz]⟩
  have hn : Module.End.maxGenEigenspace T μ ≠ ⊥ := by
    intro hb
    rw [hb] at hv
    exact hz ((Submodule.mem_bot ℂ).mp hv)
  obtain ⟨hle,he⟩ := hs μ (Module.End.HasUnifEigenvalue.lt zero_lt_one hn)
  rcases hle.eq_or_lt with h|h
  · rw [he h] at hv
    exact ⟨‖v‖, norm_nonneg _, fun t _ => by rw [eigenNorm B μ v hv]; simp [h]⟩
  obtain ⟨k,hk⟩ := shifted B μ v hv
  obtain ⟨p,hp⟩ := matrixExp_generalized_eigenvector B μ v k hk
  apply norm_bounded_on_nonnegative _ ((matrixExp_smooth B).continuous.matrix_mulVec continuous_const)
  apply tendsto_pi_nhds.mpr
  intro i
  simpa [hp] using exponential_polynomial_decay (p i) μ 0 (by simpa using h)

private lemma orbitBound (hs : criterion B) (v : Fin n → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖matrixExp B t *ᵥ v‖ ≤ C := by
  classical
  obtain ⟨f,hf,heq⟩ :=
    (Submodule.mem_iSup_iff_exists_finsupp (fun z => Module.End.maxGenEigenspace T z) v).mp
      ((Module.End.iSup_maxGenEigenspace_eq_top T).symm ▸ Submodule.mem_top)
  choose C hC hb using fun z => partBound B z hs (f z) (hf z)
  refine ⟨∑ z ∈ f.support, C z, Finset.sum_nonneg (fun z _ => hC z), fun t ht => ?_⟩
  rw [← heq]
  change ‖matrixExp B t *ᵥ (∑ z ∈ f.support, f z)‖ ≤ _
  rw [Matrix.mulVec_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => hb z t ht)

private lemma uniformBound (hs : criterion B) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖matrixExp B t‖ ≤ C := by
  choose C hC hb using fun j : Fin n => orbitBound B hs (Pi.single j 1)
  refine ⟨∑ j, C j, fun t ht => ?_⟩
  rw [linfty_opNorm_eq_opNorm]
  have hs0 : 0 ≤ ∑ j, C j := Finset.sum_nonneg (fun j _ => hC j)
  apply ContinuousLinearMap.opNorm_le_bound _ hs0
  intro x
  change ‖matrixExp B t *ᵥ x‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hs0 (norm_nonneg x))).mpr
  intro i
  rw [Finset.sum_mul]
  change ‖∑ j, matrixExp B t i j * x j‖ ≤ _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  have hc := hb j t ht
  rw [mulVec_single_one] at hc
  exact mul_le_mul ((norm_le_pi_norm _ i).trans hc) (norm_le_pi_norm x j)
    (norm_nonneg _) (hC j)

theorem bounded_iff : Types.bounded_iff := by
  intro 𝕂 _ n A
  simp_rw [norm_complex_exp]
  constructor
  · rintro ⟨C,hb⟩ z hz
    refine ⟨?_, axis (complexMatrix A) z C hb⟩
    by_contra! hp
    obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (eventually_gt_atTop (C / z.re))).exists
    have h := (Real.add_one_le_exp _).trans ((lower _ z hz t).trans (hb t ht))
    linarith [(div_lt_iff₀ hp).mp ht']
  · exact uniformBound (complexMatrix A)

theorem shear : Types.shear := by
  intro t
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;0,0]
  have hn : N ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [N, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have h := ExpBlocks.realBlock N 0 2 hn t
  simp [Finset.sum_range_succ] at h
  change linearExponential N t *ᵥ _ = _
  rw [h]
  ext i
  fin_cases i <;> simp [N, mulVec, dotProduct, Fin.sum_univ_two]

end FourVolumes.EQ02.SpectralBound
