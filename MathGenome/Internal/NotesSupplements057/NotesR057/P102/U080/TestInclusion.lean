import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U080.TestInclusion

/-! R057-P1-02-080. Test functions in the first-order zero-boundary spaces. -/
noncomputable section
open TopologicalSpace MeasureTheory P102.U4
open scoped ENNReal Distributions NNReal
namespace NotesR057.P102.U080

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]

def testLinear : TestSpace 𝕜 Ω →ₗ[𝕜] SobolevZero 𝕜 Ω 1 p where
  toFun := testSobolevZero Ω p
  map_add' φ ψ := by
    symm
    apply testSobolevZero_unique
    change sobolevUnderlying (testSobolevZero Ω p φ).val +
      sobolevUnderlying (testSobolevZero Ω p ψ).val = _
    rw [testSobolevZero_underlying, testSobolevZero_underlying, map_add]
  map_smul' c φ := by
    symm
    apply testSobolevZero_unique
    change c • sobolevUnderlying (testSobolevZero Ω p φ).val = _
    rw [testSobolevZero_underlying, map_smul]

theorem testLinear_injective : Function.Injective (testLinear (𝕜 := 𝕜) Ω p) := by
  intro φ ψ h
  have he : testToDomainLp Ω p φ = testToDomainLp Ω p ψ :=
    (testSobolevZero_underlying Ω p φ).symm.trans
      ((congrArg (fun u : SobolevZero 𝕜 Ω 1 p => sobolevUnderlying u.val) h).trans
        (testSobolevZero_underlying Ω p ψ))
  have ha := testToDomainLp_ae Ω p φ
  rw [he] at ha
  have ho := Measure.eqOn_open_of_ae_eq (ha.symm.trans (testToDomainLp_ae Ω p ψ))
    Ω.isOpen φ.continuous.continuousOn ψ.continuous.continuousOn
  ext x
  by_cases hx : x ∈ Ω
  · exact ho hx
  · exact (φ.zero_on_compl hx).trans (ψ.zero_on_compl hx).symm

variable {K : Compacts (Space d)} (hK : (K : Set (Space d)) ⊆ Ω)

private theorem derivative_bound (hp : p = 1 ∨ p = ∞) (φ : FixedSupport d 𝕜 K)
    (α : SobolevIndex d 1) :
    ‖sobolevDerivative (testSobolevZero Ω p (stageInclusion 𝕜 hK φ)).val α‖ ≤
      (if p = 1 then volume.real (K : Set (Space d)) else 1) *
        coordinateSupSeminorm 𝕜 K 1 φ := by
  let l := α.val.sort (· ≤ ·)
  let ψ := testPartialWord Ω l (stageInclusion 𝕜 hK φ)
  let C := coordinateSupSeminorm 𝕜 K 1 φ
  have hc : 0 ≤ C := apply_nonneg _ _
  have hb : ∀ x, ‖ψ x‖ ≤ ‖(K : Set (Space d)).indicator (fun _ => C) x‖ := by
    intro x
    unfold ψ
    rw [testPartialWord_coe]
    change ‖partialWord φ l x‖ ≤ _
    have hw := partialWord_ofFn φ.contDiff l.get x
    rw [List.ofFn_get] at hw
    rw [hw]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg hc]
      exact (coordinateSeminormFormula d 𝕜 K 1 φ C hc).mp le_rfl
        l.length (by simpa [l] using α.property) l.get x hx
    · simp [φ.iteratedFDeriv_zero_on_compl hx]
  rw [testSobolevZero_derivative, Lp.norm_def, eLpNorm_congr_ae (testToDomainLp_ae Ω p ψ)]
  have hm := K.isCompact.measurableSet
  have he := (eLpNorm_mono (μ := volume.restrict (Ω : Set (Space d))) (p := p)
    ψ.continuous.aestronglyMeasurable hb).trans (eLpNorm_indicator_const_le C p hm.nullMeasurableSet)
  rw [Measure.restrict_apply hm, Set.inter_eq_self_of_subset_left hK] at he
  change (eLpNorm ψ p _).toReal ≤ _ * C
  rcases hp with rfl | rfl
  · simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one] at he
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top
      K.isCompact.measure_lt_top.ne) he).trans ?_
    simp [ENNReal.toReal_mul, Measure.real, Real.norm_of_nonneg hc, mul_comm]
  · simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one] at he
    refine (ENNReal.toReal_mono enorm_ne_top he).trans ?_
    simp [Real.norm_of_nonneg hc]

theorem testLinear_bound (hp : p = 1 ∨ p = ∞) (φ : FixedSupport d 𝕜 K) :
    ‖testLinear Ω p (stageInclusion 𝕜 hK φ)‖ ≤
      (d + 1 : ℝ) * (if p = 1 then volume.real (K : Set (Space d)) else 1) *
        coordinateSupSeminorm 𝕜 K 1 φ := by
  change ‖(testSobolevZero Ω p (stageInclusion 𝕜 hK φ)).val‖ ≤ _
  rw [sobolev_norm]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun α _ => derivative_bound Ω p hK hp φ α)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, ← Fintype.card_congr (firstOrderIndexEquiv d)]
  simp [nsmul_eq_mul, mul_assoc]

theorem testLinear_continuous (hp : p = 1 ∨ p = ∞) :
    Continuous (testLinear (𝕜 := 𝕜) Ω p) := by
  apply (TestFunction.continuous_iff_continuous_comp _).mpr
  intro K h
  let A := (d + 1 : ℝ) * (if p = 1 then volume.real (K : Set (Space d)) else 1)
  let L := (testLinear Ω p).comp (stageInclusion 𝕜 h).toLinearMap
  change Continuous L
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt, map_zero]
  refine squeeze_zero_norm (testLinear_bound Ω p h hp) ?_
  have hc := ((coordinateStageTopology d 𝕜 K).continuous_seminorm 1).const_mul A
  simpa only [map_zero, mul_zero] using hc.tendsto 0

def testCLM (hp : p = 1 ∨ p = ∞) : TestSpace 𝕜 Ω →L[𝕜] SobolevZero 𝕜 Ω 1 p :=
  ⟨testLinear Ω p, testLinear_continuous Ω p hp⟩

theorem testInclusion : TestInclusionStatement := by
  intro d 𝕜 _ Ω p _ hp
  refine ⟨testCLM Ω p hp, testLinear_injective Ω p, fun _ => rfl,
    testSobolevZero_underlying Ω p, testSobolevZero_derivative Ω p, ?_⟩
  intro K h
  exact ⟨(testCLM Ω p hp).continuous.comp (stageInclusion 𝕜 h).continuous,
    testLinear_bound Ω p h hp⟩

end NotesR057.P102.U080
