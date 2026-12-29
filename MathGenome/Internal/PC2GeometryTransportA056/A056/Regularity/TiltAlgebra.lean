import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TiltAlgebra
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneData
open LinearMap Module

namespace A056
variable {n m : ℕ}

private theorem spectralTilt {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (A : V →L[ℝ] W) (hm : finrank ℝ V = m) (h : ∀ x, ‖A x‖ ≤ ‖x‖) :
    let T := A.toLinearMap
    let c := fun i : Fin m => T.singularValues i.val
    (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧
    trace ℝ V (T.adjoint ∘ₗ T) = ∑ i, c i ^ 2 ∧
    columnJacobian A = ∏ i, c i := by
  intro T c
  have hs := T.isSymmetric_adjoint_comp_self
  have sq (i : Fin m) : c i ^ 2 = hs.eigenvalues hm i :=
    T.sq_singularValues_fin hm i
  refine ⟨fun i => ⟨T.singularValues_nonneg _, ?_⟩, ?_, ?_⟩
  · let x := hs.eigenvectorBasis hm i
    have hx : ‖x‖ = 1 := OrthonormalBasis.norm_eq_one _ _
    have he : (T.adjoint ∘ₗ T) x = (c i ^ 2) • x := by
      rw [sq]
      exact hs.apply_eigenvectorBasis hm i
    have hi := congrArg (fun y => inner ℝ y x) he
    simp only [comp_apply, adjoint_inner_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hx, one_pow, mul_one] at hi
    have hl : ‖T x‖ ≤ 1 := (h x).trans_eq hx
    nlinarith [norm_nonneg (T x)]
  · rw [trace_eq_matrix_trace ℝ (hs.eigenvectorBasis hm).toBasis,
      hs.toMatrix_eigenvectorBasis hm, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => (sq i).symm
  · change Real.sqrt (LinearMap.det (T.adjoint ∘ₗ T)) = _
    rw [hs.det_eq_prod_eigenvalues hm]
    have hp : (∏ i, (hs.eigenvalues hm i : ℝ)) = (∏ i, c i) ^ 2 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (sq i).symm
    exact (congrArg Real.sqrt hp).trans (Real.sqrt_sq
      (Finset.prod_nonneg fun i _ => T.singularValues_nonneg i.val))

private theorem projAdj (P : G n m) :
    P.val.toLinearMap.adjoint = P.val.toLinearMap := by
  rw [ContinuousLinearMap.adjoint_toLinearMap, P.property.1.2.adjoint_eq]

private theorem projSq (P : G n m) :
    P.val.toLinearMap ∘ₗ P.val.toLinearMap = P.val.toLinearMap :=
  congrArg ContinuousLinearMap.toLinearMap (show P.val * P.val = P.val from P.property.1.1)

private theorem projTrace (P : G n m) : trace ℝ (E n) P.val.toLinearMap = m := by
  let U := planeSubspace P
  have hh : U.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtypeL.toLinearMap =
      LinearMap.id := LinearMap.ext fun x => U.orthogonalProjectionOnto_mem_subspace_eq_self x
  have hm : finrank ℝ U = m := P.property.2
  rw [plane_projection P]
  change trace ℝ (E n) (U.subtypeL.toLinearMap ∘ₗ U.orthogonalProjectionOnto.toLinearMap) = _
  rw [trace_comp_comm', hh, trace_id, hm]

private theorem gramTrace (S P : G n m) :
    let A := (P.val.comp (planeSubspace S).subtypeL).toLinearMap
    trace ℝ (planeSubspace S) (A.adjoint ∘ₗ A) =
      trace ℝ (E n) (S.val.toLinearMap ∘ₗ P.val.toLinearMap) := by
  let J := (planeSubspace S).subtypeL.toLinearMap
  have hj : J ∘ₗ J.adjoint = S.val.toLinearMap := by
    unfold J
    rw [ContinuousLinearMap.adjoint_toLinearMap, Submodule.adjoint_subtypeL]
    exact congrArg ContinuousLinearMap.toLinearMap (plane_projection S).symm
  change trace ℝ _ (adjoint (P.val.toLinearMap ∘ₗ J) ∘ₗ (P.val.toLinearMap ∘ₗ J)) = _
  rw [adjoint_comp, projAdj, comp_assoc, ← comp_assoc J,
    projSq, ← comp_assoc, trace_comp_comm', ← comp_assoc, hj]

private theorem deficit (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (s : Finset (Fin m)) :
    0 ≤ 1 - ∏ i ∈ s, c i ∧ 1 - ∏ i ∈ s, c i ≤ ∑ i ∈ s, (1 - c i ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hp := Finset.prod_nonneg (s := s) (f := c) fun j _ => (hc j).1
    obtain ⟨h0, h1⟩ := hc i
    constructor
    · nlinarith [ih.1]
    · nlinarith [ih.1, ih.2]

theorem tiltAlgebra : TiltSpec.tiltAlgebra := by
  intro n m S P A c D d t
  have hm : finrank ℝ (planeSubspace S) = m := S.property.2
  obtain ⟨hc, ht, hj⟩ := spectralTilt A hm (by
    intro x
    change ‖P.val (x : E n)‖ ≤ ‖x‖
    rw [plane_projection P]
    exact (planeSubspace P).norm_starProjection_apply_le _)
  have hd : d = t := by
    unfold d D t
    rw [map_sub, projAdj, projAdj, sub_comp, comp_sub, comp_sub, projSq, projSq,
      map_sub, map_sub, map_sub, projTrace, projTrace,
      trace_comp_comm' S.val.toLinearMap P.val.toLinearMap]
    ring
  have he : t = ∑ i, (1 - c i ^ 2) := by
    unfold t
    rw [← gramTrace S P, ht, Finset.sum_sub_distrib]
    simp [c, A]
  refine ⟨hc, hd, he, hj, ?_⟩
  rw [hj, hd, he]
  exact deficit c hc _

theorem tiltFull : TiltSpec.tiltFull := by
  intro n S P
  have full (Q : G n n) : Q.val = 1 := by
    have ht : planeSubspace Q = ⊤ := Submodule.eq_top_of_finrank_eq (by
      exact Q.property.2.trans finrank_euclideanSpace_fin.symm)
    rw [plane_projection Q, ht, Submodule.starProjection_top']
  have eq : S = P := Subtype.ext ((full S).trans (full P).symm)
  refine ⟨eq, full S, ?_⟩
  subst P
  obtain ⟨_, _, _, _, hlo, hhi⟩ := tiltAlgebra S S
  simp only [sub_self, map_zero, zero_comp, zero_div] at hhi
  exact sub_eq_zero.mp (le_antisymm hhi hlo) |>.symm

end A056
