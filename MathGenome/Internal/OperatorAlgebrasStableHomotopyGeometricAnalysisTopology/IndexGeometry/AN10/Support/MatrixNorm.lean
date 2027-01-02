import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.MatrixNorm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Faithful
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Homomorphisms

noncomputable section
namespace IndexGeometry.AN10.MatrixNorm
open Spec IndexGeometry.AN10.Star.Spec
open scoped CStarAlgebra NNReal InnerProductSpace
universe u v w

section
variable {A : Type u} [NonUnitalCStarAlgebra A] {H : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : Representation A H) {n : ℕ}

private def act (X : Mat n A) : Power n H →L[ℂ] Power n H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ∑ j,
      (π (X i j)).comp (PiLp.proj 2 (fun _ : Fin n => H) j))

private lemma act_apply (X : Mat n A) (x : Power n H) (i : Fin n) :
    act π X x i = ∑ j, π (X i j) (x j) := by
  change (∑ j, (π (X i j)).comp (PiLp.proj 2 (fun _ : Fin n => H) j)) x = _
  rw [sum_apply]
  rfl

private def amplify (n : ℕ) : Mat n A →⋆ₙₐ[ℂ] (Power n H →L[ℂ] Power n H) where
  toFun := act π
  map_zero' := by ext x i; simp [act_apply, CStarMatrix.zero_apply]
  map_add' X Y := by ext x i; simp [act_apply, Finset.sum_add_distrib]
  map_smul' z X := by ext x i; simp [act_apply, Finset.smul_sum]
  map_mul' X Y := by
    ext x i
    simp only [act_apply, CStarMatrix.mul_apply, map_sum, sum_apply,
      map_mul, mul_apply_eq_comp]
    rw [Finset.sum_comm]
  map_star' X := by
    apply (ContinuousLinearMap.eq_adjoint_iff (act π (star X)) (act π X)).mpr
    intro x y
    simp only [PiLp.inner_apply, act_apply, CStarMatrix.star_apply, map_star,
      sum_inner, inner_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact ContinuousLinearMap.adjoint_inner_left _ _ _

private lemma recover (X : Mat n A) (i j : Fin n) (x : H) :
    amplify π n X (PiLp.single 2 j x) i = π (X i j) x := by
  change act π X _ i = _
  rw [act_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp
end

theorem action : Action.{u,v} := by
  intro A _ H _ _ _ π hp n
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  have hi : Function.Injective (amplify π n) := by
    intro X Y h
    apply CStarMatrix.ext
    intro i j
    apply hp
    apply ContinuousLinearMap.ext
    intro x
    rw [← recover π X i j x, ← recover π Y i j x, h]
  refine ⟨amplify π n, hi, act_apply π, ?_⟩
  exact (C02.Homomorphisms.quotientAndControl.2.2.1 _ _ _ hi).norm_map_of_map_zero
    (map_zero _)

theorem functorial : Functorial.{u,v,w} := by
  intro A B C _ _ _ f g n X
  refine ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  apply CStarMatrix.ext
  intro i j
  exact Unitization.starMap_inr f (X i j)

private lemma entry {A : Type*} [NonUnitalCStarAlgebra A] {n : ℕ}
    (i j : Fin n) : Continuous (fun X : Mat n A => X i j) :=
  (CStarMatrix.ofMatrixL.symm.continuous).matrix_elem i j

theorem operations : Operations.{u} := by
  intro A _ n m
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  constructor
  · apply Continuous.comp CStarMatrix.ofMatrixL.continuous
      (f := fun p : Mat n A × Mat m A => CStarMatrix.ofMatrix.symm (block p.1 p.2))
    apply continuous_matrix
    intro i j
    change Continuous fun p : Mat n A × Mat m A =>
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm p.1) 0 0 (CStarMatrix.ofMatrix.symm p.2)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
    · exact (entry _ _).comp continuous_fst
    · exact continuous_const
    · exact continuous_const
    · exact (entry _ _).comp continuous_snd
  · apply Continuous.comp CStarMatrix.ofMatrixL.continuous
      (f := fun X : Mat n (Mat m A) => CStarMatrix.ofMatrix.symm (flat X))
    apply continuous_matrix
    intro i j
    exact (entry (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2).comp
      (entry (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1)

private lemma op_bound {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Power n H →L[ℂ] Power n H) (b : ℝ≥0)
    (h : ∀ (x : Power n H) (i : Fin n), ‖T x i‖ ≤ ∑ j, (b : ℝ) * ‖x j‖) :
    ‖T‖ ≤ n * (b : ℝ) := by
  refine T.opNorm_le_bound (by positivity) fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Fin n, ((∑ _ : Fin n, (b : ℝ)^2) * ‖x‖^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (h x i) 2).trans ?_
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun _ => (b : ℝ)) (fun j => ‖x j‖)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring

theorem bounds : Bounds.{u} := by
  intro A _ n
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  refine ⟨inferInstance, ?_⟩
  intro X
  let b := Finset.univ.sup fun i => Finset.univ.sup fun j => ‖X i j‖₊
  change (b : ℝ) ≤ ‖X‖ ∧ ‖X‖ ≤ n * (b : ℝ)
  constructor
  · change b ≤ ‖X‖₊
    exact Finset.sup_le fun i _ => Finset.sup_le fun j _ =>
      show ‖X i j‖ ≤ ‖X‖ from CStarMatrix.norm_entry_le_norm
  · obtain ⟨H, hN, hI, hC, _, _, π, _, _, hi, _⟩ := C03.Faithful.faithfulSum A
    let := hN
    let := hI
    let := hC
    obtain ⟨ρ, _, hr, hn⟩ := action A _ π hi.injective n
    rw [← hn X]
    apply op_bound
    intro x i
    rw [hr]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine ((π (X i j)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (NonUnitalStarAlgHom.norm_apply_le π _).trans ?_
    change ‖X i j‖₊ ≤ b
    exact (Finset.le_sup (f := fun k => ‖X i k‖₊) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun k => Finset.univ.sup fun l => ‖X k l‖₊) (Finset.mem_univ i))

end IndexGeometry.AN10.MatrixNorm
