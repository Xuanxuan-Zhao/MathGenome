import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApVectorFields

open Set Filter Function VectorField NormedSpace
open scoped Manifold ContDiff Topology

namespace OrdinaryV89.ApVectorFields

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

abbrev directionalDerivative : ApVectorFieldsSpec.directionalDerivativeType (E := E) (M := M) :=
  ApVectorFieldsSpec.directionalDerivative

set_option backward.isDefEq.respectTransparency false in
theorem bracketInCoordinates : ApVectorFieldsSpec.bracketInCoordinates (E := E) (M := M) := by
  intro _ V W x
  dsimp only
  simp only [mlieBracket, mlieBracketWithin_apply, mfderiv_extChartAt_self,
    modelWithCornersSelf_coe, range_id, preimage_univ, inter_univ, mpullbackWithin_univ,
    lieBracketWithin_univ, ContinuousLinearMap.inverse_id, lieBracket]
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ M]

private lemma derivative_in_chart {f : M → ℝ} {x : M}
    (hf : DifferentiableAt ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x =
      fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) := by
  have h : MDiffAt f x := by
    rw [← mdifferentiableWithinAt_univ]
    apply DifferentiableWithinAt.mdifferentiableWithinAt_of_comp_extChartAt_symm
    simpa [modelWithCornersSelf_coe] using hf.differentiableWithinAt (s := univ)
  change mvfderiv 𝓘(ℝ, E) f x = _
  simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe] using h.mvfderiv

private lemma smooth_chart_inverse {x : M} {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x).symm y := by
  simpa [modelWithCornersSelf_coe, contMDiffWithinAt_univ] using
    (contMDiffWithinAt_extChartAt_symm_range (n := ∞) x hy)

private lemma chart_inverse_deriv_invertible {x : M} {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y).IsInvertible := by
  simpa [modelWithCornersSelf_coe, mfderivWithin_univ] using
    isInvertible_mfderivWithin_extChartAt_symm hy

set_option backward.isDefEq.respectTransparency false in
private lemma action_in_chart
    (V : (z : M) → TangentSpace 𝓘(ℝ, E) z) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    let c := extChartAt 𝓘(ℝ, E) x
    let V' := mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm V
    directionalDerivative V f ∘ c.symm =ᶠ[𝓝 (c x)]
      fun y ↦ fderiv ℝ (f ∘ c.symm) y (V' y) := by
  dsimp only
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x] with y hy
  have hc := (smooth_chart_inverse hy).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y ((hf _).mdifferentiableAt (by simp)) hc
  rw [mfderiv_eq_fderiv] at hcomp
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f _ (V _) = _
  change fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) y = _ at hcomp
  rw [hcomp]
  change _ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f _
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y).inverse (V _)))
  rw [(chart_inverse_deriv_invertible hy).self_apply_inverse]

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem commutator : ApVectorFieldsSpec.commutator (E := E) (M := M) := by
  intro _ _ V W f hV hW hf x
  let c := extChartAt 𝓘(ℝ, E) x
  let V' := mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm V
  let W' := mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm W
  let f' := f ∘ c.symm
  have hc := smooth_chart_inverse (mem_extChartAt_target (I := 𝓘(ℝ, E)) x)
  have hci := chart_inverse_deriv_invertible (mem_extChartAt_target (I := 𝓘(ℝ, E)) x)
  have hV' : ContDiffAt ℝ ∞ V' (c x) := by
    apply contMDiffAt_vectorSpace_iff_contDiffAt.mp
    exact (hV _).mpullback_vectorField_preimage hc hci (by simp)
  have hW' : ContDiffAt ℝ ∞ W' (c x) := by
    apply contMDiffAt_vectorSpace_iff_contDiffAt.mp
    exact (hW _).mpullback_vectorField_preimage hc hci (by simp)
  have hf' : ContDiffAt ℝ ∞ f' (c x) := ((hf _).comp _ hc).contDiffAt
  have actionDeriv (U : (z : M) → TangentSpace 𝓘(ℝ, E) z)
      {U' : E → E} (hU' : ContDiffAt ℝ ∞ U' (c x))
      (heq : directionalDerivative U f ∘ c.symm =ᶠ[𝓝 (c x)]
        fun y ↦ fderiv ℝ f' y (U' y)) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (directionalDerivative U f) x =
        fderiv ℝ (fun y ↦ fderiv ℝ f' y (U' y)) (c x) := by
    have hs := (hf'.fderiv_right (m := ∞) (by simp)).clm_apply hU'
    rw [derivative_in_chart ((hs.differentiableAt (by simp)).congr_of_eventuallyEq heq),
      heq.fderiv_eq]
  have b := bracketInCoordinates (M := M) V W x
  have at_center (U : (z : M) → TangentSpace 𝓘(ℝ, E) z) :
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm U (c x) = U x := by
    have hr : range (𝓘(ℝ, E) : E → E) = univ := by simp [modelWithCornersSelf_coe]
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x)).inverse (U (c.symm (c x))) = U x
    rw [← mfderivWithin_univ, ← hr]
    dsimp only [c]
    rw [extChartAt_to_inv]
    exact mfderivWithin_extChartAt_symm_inverse_apply (U x)
  have hv : V' (c x) = V x := at_center V
  have hw : W' (c x) = W x := at_center W
  change directionalDerivative (mlieBracket _ V W) f x =
    directionalDerivative V (directionalDerivative W f) x -
      directionalDerivative W (directionalDerivative V f) x
  simp only [directionalDerivative, ApVectorFieldsSpec.directionalDerivative]
  rw [derivative_in_chart (hf'.differentiableAt (by simp)),
    actionDeriv V hV' (action_in_chart V hf x),
    actionDeriv W hW' (action_in_chart W hf x)]
  rw [← hv, ← hw]
  have hb : mlieBracket 𝓘(ℝ, E) V W x = lieBracket ℝ V' W' (c x) := by
    dsimp only at b
    rw [mfderiv_extChartAt_self] at b
    exact b
  rw [hb]
  exact fderiv_apply_lieBracket (E := E) hf' (by simp) (hW'.differentiableAt (by simp))
    (hV'.differentiableAt (by simp))

end Coordinates

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Manifolds

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

theorem bracketNaturality : ApVectorFieldsSpec.bracketNaturality (I := I) (I' := I')
    (M := M) (M' := M') := by
  intro _ _ _ _ g x V W hg hV hW
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' (minSmoothness ℝ 2) M' := IsManifold.of_le (n := ∞) (by simp)
  exact mpullback_mlieBracket (hV.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))
    hg (by simp)

theorem jacobi : ApVectorFieldsSpec.jacobi (I := I) (M := M) := by
  intro _ _ U V W hU hV hW
  have : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
  exact leibniz_identity_mlieBracket (hU.of_le (by simp)) (hV.of_le (by simp)) (hW.of_le (by simp))

end Manifolds

section LieGroup

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

abbrev leftTrivialization : ApVectorFieldsSpec.leftTrivializationType (I := I) (G := G) :=
  ApVectorFieldsSpec.leftTrivialization

theorem leftTrivializationFrame : ApVectorFieldsSpec.leftTrivializationFrame (I := I) (G := G) := by
  intro _ z v
  have : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have h := congrFun (mpullback_mulInvariantVectorField z v) (1 : G)
  have h1 : mulInvariantVectorField v (1 : G) = v := by
    have hid : (fun x : G ↦ 1 * x) = id := by funext x; exact one_mul x
    rw [mulInvariantVectorField, hid, mfderiv_id]
    rfl
  simp only [mpullback, inverse_mfderiv_mul_left, h1] at h
  change (fun y : G ↦ (mfderiv I I (fun b : G ↦ z⁻¹ * b) y
    (mulInvariantVectorField v y) : E)) (z * 1) = (v : E) at h
  rw [mul_one] at h
  exact h

theorem invariantBracket : ApVectorFieldsSpec.invariantBracket (I := I) (G := G) := by
  intro _ _ v w
  dsimp only
  have : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have h := mulInvariantVector_mlieBracket v w
  rw [← GroupLieAlgebra.bracket_def] at h
  exact ⟨fun g ↦ h ▸ mpullback_mulInvariantVectorField g ⁅v, w⁆,
    (GroupLieAlgebra.bracket_def v w).symm, h.symm⟩

end LieGroup

end

end OrdinaryV89.ApVectorFields
