import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_BIDUAL_REP
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_FINITE_REP
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_BM_METRIC
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_LOCAL_REFLEXIVITY
import Mathlib.Tactic.Linarith

namespace JointAnalysis.AN08.BM
universe u v w z

theorem FinitelyRepresentableIn.trans
    {K : Type u} [RCLike K]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace K Y] [CompleteSpace Y]
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace K Z]
    (h : FinitelyRepresentableIn K X Y) (k : FinitelyRepresentableIn K Y Z) :
    FinitelyRepresentableIn K X Z := by
  intro E hE fE η hη
  let δ := Real.sqrt (1 + η) - 1
  have hd : 0 < δ := sub_pos.mpr (by
    exact Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith)))
  obtain ⟨F, hF, fF, e, a⟩ := h E hE fE δ hd
  obtain ⟨G, hG, fG, f, b⟩ := k F hF fF δ hd
  refine ⟨G, hG, fG, e.trans f, (distance_triangle e f).trans ?_⟩
  apply (mul_le_mul a b (distance_pos f).le (by linarith)).trans
  dsimp [δ]
  rw [show 1 + (Real.sqrt (1 + η) - 1) = Real.sqrt (1 + η) by ring, ← pow_two, Real.sq_sqrt (by linarith)]

private theorem copyOfBounds {K : Type*} [RCLike K]
    {E : Type*} {X : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    [FiniteDimensional K E] [Nontrivial E] [NormedAddCommGroup X] [NormedSpace K X]
    (T : E →ₗ[K] X) {a b D : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ x, a * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ b * ‖x‖) (hd : b / a ≤ D) :
    ∃ F : Submodule K X, Nontrivial F ∧ FiniteDimensional K F ∧
      Module.finrank K E = Module.finrank K F ∧ distance K E F ≤ D := by
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    have l := (h x).1
    rw [hx, norm_zero] at l
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right l ha)
  let e := LinearEquiv.ofInjective T hi
  have : FiniteDimensional K (LinearMap.range T) := e.finiteDimensional
  let U := e.toContinuousLinearEquiv
  refine ⟨LinearMap.range T, e.symm.toEquiv.nontrivial, inferInstance, e.finrank_eq,
    (distance_le U).trans ?_⟩
  have hf : ‖U.toContinuousLinearMap‖ ≤ b :=
    ContinuousLinearMap.opNorm_le_bound _ hb fun x => (h x).2
  have hg : ‖U.symm.toContinuousLinearMap‖ ≤ a⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha.le)
    intro y
    change ‖U.symm y‖ ≤ a⁻¹ * ‖y‖
    rw [le_inv_mul_iff₀ ha]
    have l : a * ‖U.symm y‖ ≤ ‖U (U.symm y)‖ := (h _).1
    rwa [U.apply_symm_apply] at l
  rw [div_eq_mul_inv] at hd
  exact (mul_le_mul hf hg (norm_nonneg _) hb).trans hd

theorem bidualRep (K : Type u) [RCLike K]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X] :
    FinitelyRepresentableIn K X ((X →L[K] K) →L[K] K) ∧
    FinitelyRepresentableIn K ((X →L[K] K) →L[K] K) X := by
  constructor
  · intro E hE fE η hη
    let J := NormedSpace.inclusionInDoubleDualLi K (E := X)
    refine copyOfBounds (J.toLinearMap.comp E.subtype) zero_lt_one zero_le_one ?_ ?_
    · intro x
      change 1 * ‖x‖ ≤ ‖J x.val‖ ∧ ‖J x.val‖ ≤ 1 * ‖x‖
      rw [J.norm_map, one_mul]
      exact ⟨le_rfl, le_rfl⟩
    · rw [div_one]
      linarith
  · intro E hE fE η hη
    let ε := η / (2 + η)
    have hp : 0 < 2 + η := by linarith
    have he : 0 < ε := div_pos hη hp
    have he' : ε < 1 := (div_lt_one hp).mpr (by linarith)
    obtain ⟨T, hT, _⟩ := localReflexivity K X E ⊥ ε he he'
    refine copyOfBounds (K := K) (E := E) (X := X) T (sub_pos.mpr he') (add_nonneg zero_le_one he.le) hT ?_
    apply (div_le_iff₀ (sub_pos.mpr he')).mpr
    have eq : ε * (2 + η) = η := div_mul_cancel₀ _ hp.ne'
    nlinarith

end JointAnalysis.AN08.BM
