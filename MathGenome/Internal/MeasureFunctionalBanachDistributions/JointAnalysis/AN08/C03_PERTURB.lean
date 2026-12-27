import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_PROJECTIONS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_PERTURB

open ExpandedFA.P1 EquivalentBases.Spec
namespace JointAnalysis.AN08.Bases
universe u v w

theorem equivalenceCriterion : Spec.equivalenceCriterionType.{u,v,w} :=
  EquivalentBases.equivalence_criterion

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

private theorem transportProjection {x y : ℕ → E} (U : E ≃L[𝕜] E)
    (hu : ∀ i, U (x i) = y i) {δ : ℝ}
    (hb : ‖U.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E‖ ≤ δ)
    (hi : ‖U.symm.toContinuousLinearMap‖ ≤ (1 - δ)⁻¹)
    (Q : E →L[𝕜] E) (hq : Q.comp Q = Q) (hr : LinearMap.range Q.toLinearMap = closedSpan x) :
    let R := U.toContinuousLinearMap.comp (Q.comp U.symm.toContinuousLinearMap)
    R.comp R = R ∧ LinearMap.range R.toLinearMap = closedSpan y ∧
      ‖R‖ ≤ (1 + δ) * (1 - δ)⁻¹ * ‖Q‖ := by
  intro R
  refine ⟨?_, ?_, ?_⟩
  · ext z
    have hqq (a : E) : Q (Q a) = Q a := DFunLike.congr_fun hq a
    change U (Q (U.symm (U (Q (U.symm z))))) = U (Q (U.symm z))
    rw [U.symm_apply_apply, hqq]
  · have hmap := EquivalentBases.map_closedSpan U x
    rw [funext hu, ← hr] at hmap
    rw [← hmap]
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Q (U.symm a), ⟨U.symm a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨U a, ?_⟩
      change U (Q (U.symm (U a))) = U (Q a)
      rw [U.symm_apply_apply]
  · have hnorm : ‖U.toContinuousLinearMap‖ ≤ 1 + δ := by
      have h := (norm_add_le (ContinuousLinearMap.id 𝕜 E)
        (U.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E)).trans
        (add_le_add ContinuousLinearMap.norm_id_le hb)
      rwa [add_sub_cancel] at h
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    have hinner := (Q.opNorm_comp_le U.symm.toContinuousLinearMap).trans
      (mul_le_mul_of_nonneg_left hi (norm_nonneg Q))
    exact (mul_le_mul hnorm hinner (norm_nonneg _) ((norm_nonneg _).trans hnorm)).trans
      (by ring_nf; exact le_rfl)

private theorem invertCorrection [CompleteSpace E] (A : E →L[𝕜] E) {δ : ℝ}
    (ha : ‖A‖ ≤ δ) (hd : δ < 1) :
    ∃ U : E ≃L[𝕜] E, U.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E + A ∧
      ‖U.symm.toContinuousLinearMap‖ ≤ (1 - δ)⁻¹ := by
  obtain ⟨S, _, _, _, hl, hr, hs, _⟩ :=
    C03Neumann.neumann_inversion 𝕜 E (-A) (by rw [norm_neg]; exact ha.trans_lt hd)
  rw [sub_neg_eq_add] at hl hr
  let B := ContinuousLinearMap.id 𝕜 E + A
  let U : E ≃L[𝕜] E :=
    { toLinearMap := B.toLinearMap
      invFun := S
      left_inv := fun z => DFunLike.congr_fun hr z
      right_inv := fun z => DFunLike.congr_fun hl z
      continuous_toFun := B.continuous
      continuous_invFun := S.continuous }
  refine ⟨U, rfl, ?_⟩
  change ‖S‖ ≤ _
  rw [norm_neg, one_div] at hs
  apply hs.trans
  simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hd) (sub_le_sub_left ha 1)

theorem quantitativePerturbation : Spec.quantitativePerturbationType.{u,v} := by
  intro 𝕜 E _ _ _ _ x y h T hT hs δ hd
  obtain ⟨_, f, hf, hnorm⟩ := EquivalentBases.extended_coordinates h T hT
  let D (i : ℕ) := (f i).smulRight (y i - x i)
  let c := 2 * C15PartialSums.Spec.basisConstant T
  have hD (i : ℕ) : ‖D i‖ ≤ c * (‖y i - x i‖ / ‖x i‖) := by
    unfold D
    rw [ContinuousLinearMap.norm_smulRight_apply]
    apply (mul_le_mul_of_nonneg_right (hnorm i) (norm_nonneg (y i - x i))).trans
    unfold c
    exact le_of_eq (by ring)
  have hm := hs.mul_left c
  have hn := Summable.of_nonneg_of_le (fun i => norm_nonneg (D i)) hD hm
  let A := ∑' i, D i
  have ha : ‖A‖ ≤ δ := by
    apply (norm_tsum_le_tsum_norm hn).trans
    simpa only [tsum_mul_left] using hn.tsum_le_tsum hD hm
  have hx (j : ℕ) : A (x j) = y j - x j := by
    have he : A (x j) = ∑' i, D i (x j) :=
      (ContinuousLinearMap.apply 𝕜 E (x j)).map_tsum hn.of_norm
    rw [he]
    simp [D, ContinuousLinearMap.smulRight_apply, hf, Pi.single_apply]
  obtain ⟨U, hU, hi⟩ := invertCorrection A ha hd
  have hu (j : ℕ) : U (x j) = y j := by
    change U.toContinuousLinearMap (x j) = _
    rw [hU, add_apply, ContinuousLinearMap.id_apply, hx, add_sub_cancel]
  have hb : ‖U.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E‖ ≤ δ := by
    rwa [hU, add_sub_cancel_left]
  have hy := EquivalentBases.basic_image h U
  rw [funext hu] at hy
  exact ⟨hy.1, hy.2, U, hu, hb, hi, transportProjection U hu hb hi⟩

end JointAnalysis.AN08.Bases
