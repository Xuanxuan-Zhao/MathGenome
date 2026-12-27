import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_SATURATION
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SequenceProjection
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_GLIDING

noncomputable section
open Function
open scoped ENNReal
open ExpandedFA.P1 ExpandedFA.P1.C01SequenceSpaces
universe u
namespace JointAnalysis.AN08.Saturation
variable {𝕜 E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem copyOfLeftInverse (T B : E →L[𝕜] E) (inv : ∀ x, B (T x) = x)
    (Y : Submodule 𝕜 E) (hY : ∀ x, T x ∈ Y) (η : ℝ) (h : ‖T‖ * ‖B‖ ≤ 1 + η) :
    ∃ (Z : Submodule 𝕜 E) (J : E ≃L[𝕜] Z) (P : E →L[𝕜] E),
        Z ≤ Y ∧ IsClosed (Z : Set E) ∧
        ‖J.toContinuousLinearMap‖ * ‖J.symm.toContinuousLinearMap‖ ≤ 1 + η ∧
        LinearMap.range P.toLinearMap = Z ∧ (∀ x, P (P x) = P x) ∧ ‖P‖ ≤ 1 + η := by
  let Z := LinearMap.range T.toLinearMap
  let J : E ≃L[𝕜] Z :=
    { toLinearMap := T.toLinearMap.rangeRestrict
      invFun := fun z => B z.val
      left_inv := inv
      right_inv := by
        rintro ⟨_,x,rfl⟩
        exact Subtype.ext (congrArg T (inv x))
      continuous_toFun := T.continuous.subtype_mk _
      continuous_invFun := B.continuous.comp continuous_subtype_val }
  let P := T.comp B
  refine ⟨Z,J,P,?_,?_,?_,?_,?_,(T.opNorm_comp_le B).trans h⟩
  · rintro _ ⟨x,rfl⟩
    exact hY x
  · have hz : (Z : Set E) = {x | P x = x} := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact congrArg T (inv y)
      · exact fun hx => ⟨B x,hx⟩
    rw [hz]
    exact isClosed_eq P.continuous continuous_id
  · apply le_trans _ h
    exact mul_le_mul (J.toContinuousLinearMap.opNorm_le_bound (norm_nonneg T) T.le_opNorm)
      (J.symm.toContinuousLinearMap.opNorm_le_bound (norm_nonneg B)
        (fun z => B.le_opNorm z.val)) (norm_nonneg _) (norm_nonneg _)
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨B x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨T x,congrArg T (inv x)⟩
  · exact fun x => congrArg T (inv (B x))

private theorem nearId (T : E →L[𝕜] E) {ε : ℝ}
    (h : ‖T - ContinuousLinearMap.id 𝕜 E‖ < ε) : ‖T‖ ≤ 1 + ε := by
  have hi : ‖ContinuousLinearMap.id 𝕜 E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith [norm_sub_norm_le T (ContinuousLinearMap.id 𝕜 E)]

private theorem transfer {e z v : ℕ → E} {Y : Submodule 𝕜 E}
    (hc : IsClosed (Y : Set E)) (hz : ∀ j, z j ∈ Y)
    (blocks : SequenceProjection.Spec.Conclusion 𝕜 E e v)
    (U : E ≃L[𝕜] E) (hu : ∀ j, U (v j) = z j)
    {ε : ℝ} (hf : ‖U.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E‖ < ε)
    (hb : ‖U.symm.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E‖ < ε) :
    ∃ T B : E →L[𝕜] E, (∀ x, B (T x) = x) ∧ (∀ x, T x ∈ Y) ∧
      ‖T‖ ≤ 1 + ε ∧ ‖B‖ ≤ 1 + ε := by
  obtain ⟨S,A,_,ha,inv,hr,_⟩ := blocks
  let T := U.toContinuousLinearMap.comp S.toContinuousLinearMap
  let B := A.comp U.symm.toContinuousLinearMap
  refine ⟨T,B,?_,?_,?_,?_⟩
  · intro x
    change A (U.symm (U (S x))) = x
    rw [U.symm_apply_apply, inv]
  · have hle : LinearMap.range S.toLinearMap ≤ Y.comap U.toLinearEquiv.toLinearMap := by
      rw [hr]
      apply Submodule.topologicalClosure_minimal _ _ (hc.preimage U.continuous)
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change U (v j) ∈ Y
      rw [hu]
      exact hz j
    exact fun x => hle (show S x ∈ LinearMap.range S.toLinearMap from ⟨x,rfl⟩)
  · apply T.opNorm_le_bound ((norm_nonneg _).trans (nearId _ hf))
    intro x
    have h := U.toContinuousLinearMap.le_opNorm (S x)
    rw [S.norm_map] at h
    exact h.trans (mul_le_mul_of_nonneg_right (nearId _ hf) (norm_nonneg x))
  · apply (A.opNorm_comp_le U.symm.toContinuousLinearMap).trans
    simpa only [one_mul] using mul_le_mul ha (nearId _ hb) (norm_nonneg _) zero_le_one

private theorem saturation [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (R : E →ₗᵢ[𝕜] SequenceLp 𝕜 p) (e : ℕ → E)
    (he : Bases.Spec.IsSchauderBasisValue (𝕜 := 𝕜) e)
    (single : ∀ i n, n ≠ i → R (e i) n = 0)
    (blocks : ∀ (v : ℕ → E) (I : ℕ → Set ℕ), Pairwise (Disjoint on I) →
      (∀ j, ‖v j‖ = 1) → (∀ j n, n ∉ I j → R (v j) n = 0) →
        SequenceProjection.Spec.Conclusion 𝕜 E e v) :
    Spec.ComplementedCopies 𝕜 E := by
  intro Y hc hi η hη
  let ε := min 1 (η / 3)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨z,v,hn,⟨m,_,hm,hv⟩,_,_,_,_,_,U,hu,hf,hb⟩ :=
    Bases.glidingSubspace he Y hc hi ε hε
  let I := fun j => Set.Ico (m j) (m (j+1))
  have hd : Pairwise (Disjoint on I) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro n hni hnj
    rcases lt_or_gt_of_ne hij with h|h
    · exact (not_lt_of_ge (hm.monotone h)) (hnj.1.trans_lt hni.2)
    · exact (not_lt_of_ge (hm.monotone h)) (hni.1.trans_lt hnj.2)
  have hs : ∀ j n, n ∉ I j → R (v j) n = 0 := by
    intro j n hn'
    obtain ⟨a,ha⟩ := (hv j).2
    rw [ha, map_sum, lp.coeFn_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i hi'
    have hne : n ≠ i := by
      rintro rfl
      exact hn' (Finset.mem_Ico.mp hi')
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, single i n hne, smul_zero]
  obtain ⟨T,B,inv,hy,ht,hb'⟩ := transfer hc (fun j => (hn j).1)
    (blocks v I hd (fun j => (hn j).2.2) hs) U hu hf hb
  apply copyOfLeftInverse T B inv Y hy η
  apply (mul_le_mul ht hb' (norm_nonneg _) (by positivity)).trans
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ η / 3 := min_le_right _ _
  nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]

theorem lpSaturation : Spec.lpSaturation.{u} := by
  intro F _ p _ hp
  obtain ⟨he,_⟩ := (Canonical.lpBasis F p hp).1
  exact saturation (LinearIsometry.id : SequenceLp F p →ₗᵢ[F] SequenceLp F p)
    _ he (fun i n hn => lp.single_apply_ne p i 1 hn) (SequenceProjection.lpBlocks F p hp)

theorem c0Saturation : Spec.c0Saturation.{u} := by
  intro F _
  obtain ⟨he,_⟩ := (Canonical.c0Basis F).1
  exact saturation (sequenceC0Submodule F).subtypeₗᵢ _ he
    (fun i n hn => lp.single_apply_ne ∞ i 1 hn) (SequenceProjection.c0Blocks F)

end JointAnalysis.AN08.Saturation
