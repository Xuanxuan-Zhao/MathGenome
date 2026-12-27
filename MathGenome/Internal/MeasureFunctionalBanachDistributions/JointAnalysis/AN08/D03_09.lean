import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_09
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_11
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.TraceIdeals.HilbertSchmidtBasis
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace JointAnalysis.AN08.Summing
open ExpandedFA.TraceIdeals.HilbertSchmidtDefinitions
open ExpandedFA.TraceIdeals.HilbertSchmidtBasis
open ExpandedFA.Hilbert.OrthonormalExpansion
open scoped InnerProductSpace ENNReal
universe u v w
variable {𝕜 : Type} [RCLike 𝕜] {H : Type u} {G : Type v}
    [NormedAddCommGroup H] [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 H] [InnerProductSpace 𝕜 G]
    [CompleteSpace H] [CompleteSpace G]

private lemma list_two {X : Type*} [NormedAddCommGroup X] {m : ℕ} (x : Fin m → X) :
    listNorm 2 x = Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
  simp only [listNorm, Real.rpow_two, Real.sqrt_eq_rpow]

private lemma weak_orthonormal {m : ℕ} {x : Fin m → H} (hx : Orthonormal 𝕜 x) :
    weakNorm 𝕜 2 x ≤ 1 := by
  apply (weakNorm_bounds 𝕜 (p := 2) (by norm_num) x).2.2.1.2
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual 𝕜 H).surjective φ
  rw [LinearIsometryEquiv.norm_map] at hφ
  rw [list_two]
  refine (Real.sqrt_le_sqrt ?_).trans ((Real.sqrt_sq (norm_nonneg y)).le.trans hφ)
  change ∑ i, ‖⟪y, x i⟫_𝕜‖ ^ 2 ≤ ‖y‖ ^ 2
  simp_rw [norm_inner_symm y]
  exact hx.sum_inner_products_le y

private lemma hs_bound (T : H →L[𝕜] G) {C : ℝ} (h : C ∈ constants 2 T) :
    hilbertSchmidtSquare T ≤ ENNReal.ofReal (C ^ 2) := by
  obtain ⟨ι, e, he, hm⟩ := JointAnalysis.AN07.C01_11.exists_maximal 𝕜 H
  rw [square_in_basis T e ⟨he, hm⟩, basisSquareSum, finiteSum_supremum]
  apply iSup_le
  intro s
  let f : Fin s.card → ι := Subtype.val ∘ s.equivFin.symm
  have hf : Function.Injective f := Subtype.val_injective.comp s.equivFin.symm.injective
  have hb := (h.2 _ (e ∘ f)).trans
    (mul_le_of_le_one_right h.1 (weak_orthonormal (he.comp f hf)))
  rw [list_two, Real.sqrt_le_iff] at hb
  let a := fun i => ‖T (e i)‖ ^ 2
  have hr : ∑ i ∈ s, a i ≤ C ^ 2 := by
    rw [← Finset.sum_finset_coe]
    exact (Equiv.sum_comp s.equivFin.symm (fun i : s => a i.val)).symm.le.trans hb.2
  simpa only [ENNReal.ofReal_sum_of_nonneg (f := a) (fun i _ => sq_nonneg _), a]
    using ENNReal.ofReal_le_ofReal hr

private lemma test_sq {m : ℕ} (x : Fin m → H) (y : H) :
    ∑ i, ‖⟪y, x i⟫_𝕜‖ ^ 2 ≤ ‖y‖ ^ 2 * weakNorm 𝕜 2 x ^ 2 := by
  by_cases hy : y = 0
  · simp [hy]
  let z := (‖y‖⁻¹ : 𝕜) • y
  have hz : ‖z‖ = 1 := norm_smul_inv_norm hy
  have h := (weakNorm_bounds 𝕜 (p := 2) (by norm_num) x).2.2.1.1
    (show listNorm 2 ((InnerProductSpace.toDual 𝕜 H z) ∘ x) ∈ testValues 𝕜 2 x from
      ⟨_, by rw [LinearIsometryEquiv.norm_map, hz], rfl⟩)
  rw [list_two, Real.sqrt_le_iff] at h
  have he : (‖y‖ : 𝕜) • z = y := smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr hy) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.2 (sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖⟪y, x i⟫_𝕜‖ ^ 2 ≤ ‖y‖ ^ 2 * ‖⟪z, x i⟫_𝕜‖ ^ 2
  conv_lhs => rw [← he, inner_smul_left, norm_mul, RCLike.norm_conj,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), mul_pow]

private lemma output_bound (T : H →L[𝕜] G) {m : ℕ} (x : Fin m → H) :
    ENNReal.ofReal ((listNorm 2 (T ∘ x)) ^ 2) ≤
      hilbertSchmidtSquare T * ENNReal.ofReal (weakNorm 𝕜 2 x ^ 2) := by
  obtain ⟨ι, e, he, hm⟩ := JointAnalysis.AN07.C01_11.exists_maximal 𝕜 G
  rw [list_two, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
    ← adjoint_square T, square_in_basis _ e ⟨he, hm⟩]
  change ∑ i, ENNReal.ofReal (‖T (x i)‖ ^ 2) ≤
    (∑' j, ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (e j)‖ ^ 2)) * _
  simp_rw [parseval_ennreal e (𝕜 := 𝕜) ⟨he, hm⟩, ← ContinuousLinearMap.adjoint_inner_left]
  rw [← tsum_fintype (L := .unconditional (Fin m)), ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (test_sq x _)

private lemma hs_constant (T : H →L[𝕜] G) (h : IsHilbertSchmidt T) :
    Real.sqrt (hilbertSchmidtSquare T).toReal ∈ constants 2 T := by
  refine ⟨Real.sqrt_nonneg _, fun m x => ?_⟩
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top h.ne ENNReal.ofReal_ne_top)
    (output_bound T x)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)] at hb
  apply (sq_le_sq₀ (by rw [list_two]; exact Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (weakNorm_bounds 𝕜 (p := 2) (by norm_num) x).2.2.2.1)).mp
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact hb

theorem twoSumming_iff_hilbertSchmidt (T : H →L[𝕜] G) :
    AbsolutelySumming 2 T ↔ IsHilbertSchmidt T := by
  constructor
  · rintro ⟨C, hC⟩
    exact (hs_bound T hC).trans_lt ENNReal.ofReal_lt_top
  · intro h
    exact ⟨_, hs_constant T h⟩

theorem piNorm_two (T : H →L[𝕜] G) (h : AbsolutelySumming 2 T) :
    piNorm 2 T = Real.sqrt (hilbertSchmidtSquare T).toReal := by
  have hl := isLeast_piNorm 2 T h
  apply le_antisymm (hl.2 (hs_constant T ((twoSumming_iff_hilbertSchmidt T).mp h)))
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs_bound T hl.1)
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hb
  exact Real.sqrt_le_iff.mpr ⟨hl.1.1, hb⟩

theorem twoSummingHilbertSchmidt : Spec.TwoSummingHilbertSchmidt := by
  intro 𝕜 _ H G _ _ _ _ _ _ T
  refine ⟨twoSumming_iff_hilbertSchmidt T, ?_⟩
  intro ι e he
  refine ⟨(square_in_basis T e he).trans (finiteSum_supremum T e), ?_⟩
  intro h
  exact (piNorm_two T h).trans (congrArg (fun a : ℝ≥0∞ => Real.sqrt a.toReal)
    (square_in_basis T e he))

theorem twoSummingIdentity : Spec.TwoSummingIdentity := by
  intro 𝕜 _ H _ _ _ _
  let b := stdOrthonormalBasis 𝕜 H
  have hb : ExpandedFA.TraceIdeals.HilbertSchmidtDefinitions.Spec.IsBasis (𝕜 := 𝕜) b := by
    apply (maximal_iff_total 𝕜 H _ b b.orthonormal).mpr
    rw [← b.coe_toBasis, b.toBasis.span_eq]
    exact top_unique (Submodule.le_topologicalClosure _)
  let I := ContinuousLinearMap.id 𝕜 H
  have he : hilbertSchmidtSquare I = (Module.finrank 𝕜 H : ℝ≥0∞) := by
    rw [square_in_basis I b hb]
    change (∑' i, ENNReal.ofReal (‖b i‖ ^ 2)) = _
    simp [tsum_fintype, b.orthonormal.1]
  have hs : AbsolutelySumming 2 I := by
    apply (twoSumming_iff_hilbertSchmidt I).mpr
    change hilbertSchmidtSquare I < ∞
    rw [he]
    exact ENNReal.natCast_lt_top _
  refine ⟨hs, (piNorm_two I hs).trans ?_⟩
  rw [he, ENNReal.toReal_natCast]

end JointAnalysis.AN08.Summing
