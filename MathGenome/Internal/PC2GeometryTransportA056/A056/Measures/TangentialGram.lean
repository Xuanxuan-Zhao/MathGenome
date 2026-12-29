import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.TangentialGram
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.GramVolumes

open Module LinearMap
namespace A056.TangentialGram

section
variable {X Y Z : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]

private theorem paired (hx : finrank ℝ X = finrank ℝ Z) (hy : finrank ℝ Y = finrank ℝ Z)
    (p : X →ₗ[ℝ] Z) (b : Y →ₗ[ℝ] X) (u : Z →ₗ[ℝ] Y)
    (v : Y →ₗ[ℝ] Z) (c : X →ₗ[ℝ] Y) (q : Z →ₗ[ℝ] X) :
    LinearMap.det (p ∘ₗ b ∘ₗ u) * LinearMap.det (v ∘ₗ c ∘ₗ q) =
      LinearMap.det (p ∘ₗ q) * LinearMap.det (b ∘ₗ c) * LinearMap.det (v ∘ₗ u) := by
  let x := finBasisOfFinrankEq ℝ X hx
  let y := finBasisOfFinrankEq ℝ Y hy
  let z := finBasis ℝ Z
  rw [← det_toMatrix z, ← det_toMatrix z, ← det_toMatrix z, ← det_toMatrix x,
    ← det_toMatrix z, toMatrix_comp _ x, toMatrix_comp _ y, toMatrix_comp _ y,
    toMatrix_comp _ x, toMatrix_comp _ x, toMatrix_comp _ y, toMatrix_comp _ y]
  simp only [Matrix.det_mul]
  ring

omit [FiniteDimensional ℝ Z] in
private theorem triangular (p : Z →ₗ[ℝ] X) (q : Z →ₗ[ℝ] Y)
    (u : X →ₗ[ℝ] Z) (v : Y →ₗ[ℝ] Z)
    (h : p ∘ₗ v = 0 ∨ q ∘ₗ u = 0) :
    LinearMap.det ((p.prod q) ∘ₗ (u.coprod v)) = LinearMap.det (p ∘ₗ u) * LinearMap.det (q ∘ₗ v) := by
  classical
  let x := finBasis ℝ X
  let y := finBasis ℝ Y
  have e : toMatrix (x.prod y) (x.prod y) ((p.prod q) ∘ₗ (u.coprod v)) =
      Matrix.fromBlocks (toMatrix x x (p ∘ₗ u)) (toMatrix y x (p ∘ₗ v))
        (toMatrix x y (q ∘ₗ u)) (toMatrix y y (q ∘ₗ v)) := by
    ext (i | i) (j | j) <;> simp [toMatrix]
  rw [← det_toMatrix (x.prod y), e, ← det_toMatrix x, ← det_toMatrix y]
  rcases h with h|h
  · rw [h, map_zero, Matrix.det_fromBlocks_zero₁₂]
  · rw [h, map_zero, Matrix.det_fromBlocks_zero₂₁]
end

variable {V W Q : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Q]

theorem area : TangentialGramSpec.area := by
  intro V W Q _ _ _ _ _ _ _ _ _ B A
  rw [GramVolumes.column_eq, GramVolumes.column_eq, GramVolumes.column_eq]
  exact normDet_comp_of_finrank_eq B.toContinuousLinearMap.toLinearMap A.toLinearMap
    B.toLinearEquiv.finrank_eq

private theorem squareEq (A : V →L[ℝ] W) (h : finrank ℝ V = finrank ℝ W) :
    rowJacobian A = columnJacobian A := by
  let x := finBasisOfFinrankEq ℝ V h
  let y := finBasis ℝ W
  rw [rowJacobian, columnJacobian, ← det_toMatrix y, ← det_toMatrix x,
    toMatrix_comp _ x, toMatrix_comp _ y, Matrix.det_mul, Matrix.det_mul, mul_comm]

theorem square : TangentialGramSpec.square := by
  intro V W Q _ _ _ _ _ _ _ _ _ B A h ha F K
  have hk : K = ⊥ := (ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank h).mpr
    (range_eq_top.mpr (ha.comp B.surjective))
  have : Subsingleton K := by rw [hk]; infer_instance
  exact ⟨hk, columnJacobian_of_subsingleton _, squareEq A
    (B.toLinearEquiv.finrank_eq.symm.trans h), squareEq F h⟩

private theorem colZero (A : V →L[ℝ] W) (h : ¬ Function.Injective A) :
    columnJacobian A = 0 := by
  rw [GramVolumes.column_eq]
  exact (A.toLinearMap.normDet_eq_zero_tfae.out 1 6).mpr h

private theorem rowZero (A : V →L[ℝ] W) (h : ¬ Function.Surjective A) :
    rowJacobian A = 0 :=
  (GramVolumes.rankLoss A).2.mpr (Submodule.finrank_lt (mt range_eq_top.mp h))

theorem rankLoss : TangentialGramSpec.rankLoss := by
  intro V W Q _ _ _ _ _ _ _ _ _ B A F
  constructor
  · intro h
    refine ⟨colZero A h, colZero F fun hf => h ?_⟩
    intro x y he
    obtain ⟨u, rfl⟩ := B.surjective x
    obtain ⟨v, rfl⟩ := B.surjective y
    exact congrArg B (hf (show F u = F v from he))
  · intro h
    exact ⟨rowZero A h, rowZero F fun hf => h fun y => by
      obtain ⟨x, hx⟩ := hf y
      exact ⟨B x, hx⟩⟩

-- The two products use the orthogonal columns (F*, i) and (A*, B i).
-- Pairing opposite triangular matrices avoids any orientation choice.
private theorem blocks {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] (a : W →ₗ[ℝ] Q) (b : V →ₗ[ℝ] W) (i : T →ₗ[ℝ] V)
    (hv : finrank ℝ V = finrank ℝ (Q × T)) (hw : finrank ℝ W = finrank ℝ (Q × T))
    (hi : adjoint i ∘ₗ i = LinearMap.id)
    (hz : (a ∘ₗ b) ∘ₗ i = 0)
    (hf : (adjoint (a ∘ₗ b)).normDet ≠ 0) (hc : (b ∘ₗ i).normDet ≠ 0) :
    (adjoint a).normDet * b.normDet = (adjoint (a ∘ₗ b)).normDet * (b ∘ₗ i).normDet := by
  let f := a ∘ₗ b
  let c := b ∘ₗ i
  have h1 : a ∘ₗ c = 0 := hz
  have h2 : adjoint i ∘ₗ adjoint f = 0 := by
    rw [← adjoint_comp, show f ∘ₗ i = 0 from hz, map_zero]
  have e := paired hv hw (f.prod (adjoint i)) (adjoint b) ((adjoint a).coprod c)
    (a.prod (adjoint c)) b ((adjoint f).coprod i)
  rw [comp_coprod (adjoint b), comp_coprod b, ← adjoint_comp] at e
  change LinearMap.det ((f.prod (adjoint i)) ∘ₗ ((adjoint f).coprod (adjoint b ∘ₗ c))) *
    LinearMap.det ((a.prod (adjoint c)) ∘ₗ ((b ∘ₗ adjoint f).coprod c)) = _ at e
  rw [triangular _ _ _ _ (.inr h2), triangular _ _ _ _ (.inl h1),
    triangular _ _ _ _ (.inl hz), triangular _ _ _ _ (.inl h1), hi, det_id, mul_one,
    ← comp_assoc c (adjoint b) (adjoint i), ← adjoint_comp b i, ← comp_assoc (adjoint f) b a] at e
  have rf (g : V →ₗ[ℝ] Q) : LinearMap.det (g ∘ₗ adjoint g) = (adjoint g).normDet ^ 2 := by
    simpa using (adjoint g).normDet_sq.symm
  have ra : LinearMap.det (a ∘ₗ adjoint a) = (adjoint a).normDet ^ 2 := by
    simpa using (adjoint a).normDet_sq.symm
  change LinearMap.det (f ∘ₗ adjoint f) * LinearMap.det (adjoint c ∘ₗ c) *
    (LinearMap.det (f ∘ₗ adjoint f) * LinearMap.det (adjoint c ∘ₗ c)) = _ at e
  rw [rf, ra, ← c.normDet_sq, ← b.normDet_sq] at e
  apply (sq_eq_sq₀ (mul_nonneg (normDet_nonneg _) (normDet_nonneg _))
    (mul_nonneg (normDet_nonneg _) (normDet_nonneg _))).mp
  rw [mul_pow, mul_pow]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hf) (pow_ne_zero 2 hc))
  exact Eq.trans (by dsimp [f, c] at *; ring) e.symm

theorem coarea : TangentialGramSpec.coarea := by
  intro V W Q _ _ _ _ _ _ _ _ _ B A ha F K
  have hr : LinearMap.range F.toLinearMap = ⊤ :=
    range_eq_top.mpr (ha.comp B.surjective)
  have hd := F.toLinearMap.finrank_range_add_finrank_ker
  rw [hr, finrank_top] at hd
  have hv : finrank ℝ V = finrank ℝ (Q × K) := by
    rw [finrank_prod]
    exact hd.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, finrank_prod, Nat.add_sub_cancel_left]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := B.surjective y
      exact ⟨x, hy, rfl⟩
  · rw [GramVolumes.row_eq, GramVolumes.column_eq, GramVolumes.row_eq, GramVolumes.column_eq]
    refine blocks A.toLinearMap B.toContinuousLinearMap.toLinearMap K.subtype hv
      (B.toLinearEquiv.finrank_eq.symm.trans hv) K.subtypeₗᵢ.adjoint_comp_self' ?_ ?_ ?_
    · exact LinearMap.ext fun x => x.property
    · change (adjoint F.toLinearMap).normDet ≠ 0
      rw [← GramVolumes.row_eq, ne_eq, (GramVolumes.rankLoss F).2, hr, finrank_top]
      exact lt_irrefl _
    · rw [ne_eq, normDet_eq_zero_iff_ker_ne_bot, not_not, ker_eq_bot]
      exact B.injective.comp Subtype.val_injective

end A056.TangentialGram
