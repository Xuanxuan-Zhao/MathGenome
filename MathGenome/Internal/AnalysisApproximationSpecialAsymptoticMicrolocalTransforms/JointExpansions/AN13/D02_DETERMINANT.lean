import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D02_DETERMINANT
import MathGenome.Internal.D05.M05.Hadamard
import Mathlib.Analysis.MeanInequalities

open scoped Matrix ComplexConjugate InnerProductSpace
open Module
namespace JointExpansions.AN13
variable {𝕜 : Type*} [RCLike 𝕜] {K m : ℕ}

private lemma amgm (z : Fin m → ℝ) (hz : ∀ i, 0 ≤ z i) (hm : 0 < m) :
    ∏ i, z i ≤ ((∑ i, z i) / (m : ℝ)) ^ m := by
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) z
    (by simp) (by simpa using hm) (fun i _ => hz i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have hp := Finset.prod_nonneg (s := Finset.univ) (f := z) (fun i _ => hz i)
  simpa only [Real.rpow_inv_natCast_pow hp hm.ne'] using
    pow_le_pow_left₀ (Real.rpow_nonneg hp _) h m

private lemma hadamard (A : Matrix (Fin K) (Fin K) 𝕜) :
    ‖A.det‖ ^ 2 ≤ ∏ j, ∑ i, ‖A i j‖ ^ 2 := by
  have h := D05.M05.Hadamard.inequality
    (fun j => (WithLp.toLp 2 (A.col j) : EuclideanSpace 𝕜 (Fin K)))
  rw [D05.M05.DetDefinition.matrix_det_bridge] at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← Finset.prod_pow] at hh
  simp_rw [EuclideanSpace.norm_sq_eq] at hh
  exact hh

private noncomputable def energy (g : Fin K → EuclideanSpace 𝕜 (Fin K))
    (x : EuclideanSpace 𝕜 (Fin K)) : ℝ :=
  ∑ i, ‖⟪x, g i⟫_𝕜‖ ^ 2

private lemma group_bound (g : Fin K → EuclideanSpace 𝕜 (Fin K))
    (V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin K)))
    (b : OrthonormalBasis (Fin m) 𝕜 V) (hm : 0 < m) :
    (∏ j, energy g (b j)) ≤ ((∑ i, ‖V.starProjection (g i)‖ ^ 2) / (m : ℝ)) ^ m := by
  have he : (∑ j, energy g (b j)) = ∑ i, ‖V.starProjection (g i)‖ ^ 2 := by
    unfold energy
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := EuclideanSpace.norm_sq_eq (b.repr (V.orthogonalProjectionOnto (g i)))
    rw [LinearIsometryEquiv.norm_map] at h
    simp_rw [b.repr_apply_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h
    exact h.symm
  rw [← he]
  exact amgm (fun j => energy g (b j)) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hm

private lemma rotated (G : Matrix (Fin K) (Fin K) 𝕜)
    (w : Fin K → EuclideanSpace 𝕜 (Fin K))
    (hw : ∀ i j, ⟪w i, w j⟫_𝕜 = if i = j then 1 else 0) :
    ‖G.det‖ ^ 2 ≤ ∏ j, energy (fun i => WithLp.toLp 2 (G i)) (w j) := by
  let U : Matrix (Fin K) (Fin K) 𝕜 := Matrix.of fun i j => w i j
  have entry (A : Matrix (Fin K) (Fin K) 𝕜) (i j : Fin K) :
      (A * Uᴴ) i j = ⟪w j, WithLp.toLp 2 (A i)⟫_𝕜 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  have hu : U * Uᴴ = 1 := by
    ext i j
    rw [entry, Matrix.one_apply]
    change ⟪w j, w i⟫_𝕜 = _
    by_cases hij : i = j
    · subst j; exact hw i i
    · simp [hw, hij, Ne.symm hij]
  have hd := congrArg (fun A : Matrix (Fin K) (Fin K) 𝕜 => ‖A.det‖) hu
  simp only [Matrix.det_mul, Matrix.det_one, Matrix.det_conjTranspose, norm_mul,
    norm_star, norm_one] at hd
  have h := hadamard (G * Uᴴ)
  rw [Matrix.det_mul, norm_mul, mul_pow, Matrix.det_conjTranspose, norm_star,
    sq ‖U.det‖, hd, mul_one] at h
  simp_rw [entry G] at h
  exact h

theorem determinantBound : Specs.JointExpansions.AN13.determinantBound := by
  intro 𝕜 _ K m G ht V hv hm hk
  let g : Fin K → EuclideanSpace 𝕜 (Fin K) := fun i => WithLp.toLp 2 (G i)
  have hc : finrank 𝕜 Vᗮ = K - m := by
    have h := V.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace, Fintype.card_fin, hv] at h
    omega
  let b := (stdOrthonormalBasis 𝕜 V).reindex (finCongr hv)
  let c := (stdOrthonormalBasis 𝕜 Vᗮ).reindex (finCongr hc)
  let e : Fin m ⊕ Fin (K-m) ≃ Fin K :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk.le))
  let v : Fin m ⊕ Fin (K-m) → EuclideanSpace 𝕜 (Fin K) :=
    Sum.elim (fun i => ↑(b i)) (fun i => ↑(c i))
  have ho (i j) : ⟪v i, v j⟫_𝕜 = if i = j then 1 else 0 := by
    cases i <;> cases j <;> simp only [v, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    · exact b.inner_eq_ite _ _
    · exact Submodule.inner_right_of_mem_orthogonal (b _).property (c _).property
    · exact Submodule.inner_left_of_mem_orthogonal (b _).property (c _).property
    · exact c.inner_eq_ite _ _
  have h := rotated G (v ∘ e.symm) (by
    intro i j
    simp only [Function.comp_apply, ho, EmbeddingLike.apply_eq_iff_eq])
  have hd : G.det = ∏ i, G i i := ht.elim Matrix.det_of_isUpperTriangular
    (Matrix.det_of_isLowerTriangular G)
  rw [hd, norm_prod, ← Finset.prod_pow] at h
  change _ ≤ ∏ j, (fun x => energy g (v x)) (e.symm j) at h
  rw [e.symm.prod_comp (fun x => energy g (v x)), Fintype.prod_sum_type] at h
  have h₂ := group_bound g Vᗮ c (Nat.sub_pos_of_lt hk)
  simp_rw [Submodule.starProjection_orthogonal_val] at h₂
  exact h.trans (mul_le_mul (group_bound g V b hm) h₂
    (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (pow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)) _))

end JointExpansions.AN13
