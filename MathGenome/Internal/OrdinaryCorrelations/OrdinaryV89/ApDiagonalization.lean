import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDiagonalization
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace OrdinaryV89.ApDiagonalization

open scoped InnerProductSpace
open Module.End

section RCLike

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

theorem selfAdjointEigenbasis : Specs.SelfAdjointEigenbasis 𝕜 E := by
  intro A hA
  have h := (A.isSymmetric_iff_isSelfAdjoint).mpr hA
  exact ⟨h.eigenvectorBasis rfl, h.eigenvalues rfl, h.apply_eigenvectorBasis rfl⟩

theorem quadraticMaximum : Specs.QuadraticMaximum 𝕜 E := by
  intro A _ hdim
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  have := FiniteDimensional.proper_rclike 𝕜 E
  let T := A.toContinuousLinearMap
  have hs : (Metric.sphere (0 : E) 1).Nonempty :=
    Set.nonempty_coe_sort.mp (NormedSpace.sphere_nonempty_rclike 𝕜 zero_le_one)
  obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hs
    T.reApplyInnerSelf_continuous.continuousOn
  refine ⟨v, by simpa using hv, fun w hw => ?_⟩
  exact hmax (show w ∈ Metric.sphere (0 : E) 1 by simpa using hw)

theorem maximizerEigenvector : Specs.MaximizerEigenvector 𝕜 E := by
  intro A hA v hv hmax
  have := FiniteDimensional.complete 𝕜 E
  let T := A.toContinuousLinearMap
  have hT : IsSelfAdjoint T := ((A.isSymmetric_iff_isSelfAdjoint).mpr hA).toSelfAdjoint.prop
  have hmax' : IsMaxOn T.reApplyInnerSelf (Metric.sphere (0 : E) ‖v‖) v := by
    rw [hv]
    exact fun w hw => hmax w (by simpa using hw)
  simpa [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, hv, T]
    using hT.eq_smul_self_of_isLocalExtrOn (Or.inr hmax'.isLocalMaxOn)

theorem commutingSelfAdjointEigenbasis : Specs.CommutingSelfAdjointEigenbasis 𝕜 E ι := by
  classical
  intro A hA hcomm
  let V (γ : ι → 𝕜) : Submodule 𝕜 E := ⨅ i, eigenspace (A i) (γ i)
  have hs i := ((A i).isSymmetric_iff_isSelfAdjoint).mpr (hA i)
  have ho := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs
  have hi : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hs (fun i j _ => hcomm i j)
  let J := {γ : ι → 𝕜 // V γ ≠ ⊥}
  have hfinite : {γ | V γ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hi.submodule_iSupIndep
  let _ : Fintype J := hfinite.fintype
  let W (γ : J) := V γ.val
  have hi' : DirectSum.IsInternal W := DirectSum.isInternal_ne_bot_iff.mpr hi
  have ho' : OrthogonalFamily 𝕜 (fun γ => W γ) (fun γ => (W γ).subtypeₗᵢ) :=
    ho.comp Subtype.val_injective
  refine ⟨hi'.subordinateOrthonormalBasis rfl ho',
    fun i j => (hi'.subordinateOrthonormalBasisIndex rfl j ho').val i, fun i j => ?_⟩
  exact mem_eigenspace_iff.mp <| (Submodule.mem_iInf _).mp
    (hi'.subordinateOrthonormalBasis_subordinate rfl j ho') i

end RCLike

section Complex

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

private theorem commute_star_of_mem_unitary {R : Type*} [Monoid R] [StarMul R]
    {a u : R} (hu : u ∈ unitary R) (h : Commute a u) : Commute a (star u) := by
  let v : unitary R := ⟨u, hu⟩
  exact (Commute.units_inv_right (u := Unitary.toUnits v) h)

theorem commutingUnitaryEigenbasis : Specs.CommutingUnitaryEigenbasis E ι := by
  intro U hU hcomm
  let H : ι ⊕ ι → E →ₗ[ℂ] E :=
    Sum.elim (fun i => (realPart (U i) : E →ₗ[ℂ] E))
      (fun i => (imaginaryPart (U i) : E →ₗ[ℂ] E))
  have hH : ∀ s, IsSelfAdjoint (H s) := by
    intro s
    cases s with
    | inl i => exact (realPart (U i)).prop
    | inr i => exact (imaginaryPart (U i)).prop
  have hparts (i j : ι) :
      Commute (U i + star (U i)) (U j + star (U j)) ∧
      Commute (U i + star (U i)) (U j - star (U j)) ∧
      Commute (U i - star (U i)) (U j + star (U j)) ∧
      Commute (U i - star (U i)) (U j - star (U j)) := by
    have h := hcomm i j
    have h₁ := commute_star_of_mem_unitary (hU j) h
    have h₂ := (commute_star_of_mem_unitary (hU i) h.symm).symm
    have h₃ := h.star_star
    exact ⟨(h.add_right h₁).add_left (h₂.add_right h₃),
      (h.sub_right h₁).add_left (h₂.sub_right h₃),
      (h.add_right h₁).sub_left (h₂.add_right h₃),
      (h.sub_right h₁).sub_left (h₂.sub_right h₃)⟩
  have hc : ∀ s t, Commute (H s) (H t) := by
    intro s t
    cases s with
    | inl i =>
      cases t with
      | inl j =>
        simpa only [H, Sum.elim_inl, realPart_apply_coe] using
          ((hparts i j).1.smul_left (2 : ℝ)⁻¹).smul_right (2 : ℝ)⁻¹
      | inr j =>
        simpa only [H, Sum.elim_inl, Sum.elim_inr, realPart_apply_coe, imaginaryPart_apply_coe] using
          (((hparts i j).2.1.smul_left (2 : ℝ)⁻¹).smul_right (2 : ℝ)⁻¹).smul_right (-Complex.I)
    | inr i =>
      cases t with
      | inl j =>
        simpa only [H, Sum.elim_inl, Sum.elim_inr, realPart_apply_coe, imaginaryPart_apply_coe] using
          (((hparts i j).2.2.1.smul_left (2 : ℝ)⁻¹).smul_left (-Complex.I)).smul_right (2 : ℝ)⁻¹
      | inr j =>
        simpa only [H, Sum.elim_inr, imaginaryPart_apply_coe] using
          ((((hparts i j).2.2.2.smul_left (2 : ℝ)⁻¹).smul_left (-Complex.I)).smul_right
            (2 : ℝ)⁻¹).smul_right (-Complex.I)
  obtain ⟨b, eigenvalue, hb⟩ := commutingSelfAdjointEigenbasis H hH hc
  refine ⟨b, fun i j => eigenvalue (.inl i) j + Complex.I * eigenvalue (.inr i) j, fun i j => ?_⟩
  have he : H (.inl i) + Complex.I • H (.inr i) = U i := realPart_add_I_smul_imaginaryPart (U i)
  rw [← he, LinearMap.add_apply, LinearMap.smul_apply, hb (.inl i), hb (.inr i),
    add_smul, mul_smul]

end Complex

theorem matrixOperatorCorrespondence {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    Specs.MatrixOperatorCorrespondence 𝕜 n := by
  let e := Matrix.toLinAlgEquiv (EuclideanSpace.basisFun n 𝕜).toBasis
  have he (A : Matrix n n 𝕜) : A.toEuclideanLin = e A := rfl
  have hs (A : Matrix n n 𝕜) : star (e A) = e (star A) := by
    rw [← he, ← he, LinearMap.star_eq_adjoint, Matrix.star_eq_conjTranspose,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  refine ⟨fun A => ?_, fun A => ?_, fun A B => ?_⟩
  · rw [isSelfAdjoint_iff, he, hs, e.injective.eq_iff]
    rfl
  · simp only [he, Unitary.mem_iff, hs, ← map_mul, ← map_one e, e.injective.eq_iff]
  · simp only [he, commute_iff_eq, ← map_mul, e.injective.eq_iff]

end OrdinaryV89.ApDiagonalization
