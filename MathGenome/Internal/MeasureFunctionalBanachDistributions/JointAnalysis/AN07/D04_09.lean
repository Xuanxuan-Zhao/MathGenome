import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_09
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.StrongKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.KernelUniqueness
import MathGenome.Internal.FourierSobolev.P102.U4.RegularDerivatives

noncomputable section
open TopologicalSpace P102.U4 MeasureTheory
namespace JointAnalysis.AN07.D04_09
variable {a : ℕ} {U : Opens (Space a)}

private def diag (x : Space a) : Space (a+a) := (splitCoords a a).symm (x,x)

private theorem diag_cont : Continuous (diag (a := a)) :=
  (splitCoords a a).symm.continuous.comp (continuous_id.prodMk continuous_id)

private theorem compact_diag {S : Set (Space (a+a))} (hS : IsCompact S) :
    IsCompact (diag (a := a) ⁻¹' S) := by
  apply (hS.image (splitCoords a a).continuous.fst).of_isClosed_subset
    (hS.isClosed.preimage diag_cont)
  intro x hx
  exact ⟨diag x, hx, by simp [diag]⟩

private theorem diag_integrable (h : TestSpace ℂ (productOpen U U)) :
    Integrable (fun x : Space a => h (diag x)) volume := by
  apply (h.continuous.comp diag_cont).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (compact_diag h.hasCompactSupport)
  exact fun x hx => subset_tsupport h hx

private def diagLinear (U : Opens (Space a)) : TestSpace ℂ (productOpen U U) →ₗ[ℂ] ℂ where
  toFun h := ∫ x : Space a, h (diag x)
  map_add' h k := integral_add (diag_integrable h) (diag_integrable k)
  map_smul' c h := integral_smul c (fun x : Space a => h (diag x))

private def diagonal (U : Opens (Space a)) : DistributionSpace ℂ (productOpen U U) where
  toLinearMap := diagLinear U
  cont := by
    apply (JointAnalysis.AN07.localOrder _ ℂ _ _).mpr
    intro S hS
    have hc := compact_diag (a := a) S.isCompact
    refine ⟨0, volume.real (diag (a := a) ⁻¹' (S : Set _)), measureReal_nonneg, fun h => ?_⟩
    change ‖∫ x : Space a, h (diag x)‖ ≤ _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := diag (a := a) ⁻¹' (S : Set _)) (fun x hx => h.zero_on_compl hx), mul_comm]
    apply norm_setIntegral_le_of_norm_le_const hc.measure_lt_top
    intro x hx
    have hb := (multiIndexSeminormFormula _ ℂ S 0 h _ (apply_nonneg _ _)).mp
      le_rfl 0 (by simp) (diag x) hx
    simpa [P102.U4.multiPartial, partialWord] using hb

private theorem diagonal_apply (h : TestSpace ℂ (productOpen U U)) :
    diagonal U h = ∫ x : Space a in U, h (diag x) := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  apply h.zero_on_compl
  intro he
  apply hx
  simpa [diag] using he.1

private theorem unique (K : DistributionSpace ℂ (productOpen U U)) :
    Expected.UniqueDiagonalKernel (kernelOperator K) K := by
  have hr : Expected.RepresentsDiagonalOperator (kernelOperator K) K := by
    intro f g h hh
    rw [kernelOperator_apply]
    exact congrArg K (TestFunction.ext fun z => (hh z).symm)
  refine ⟨hr, fun L hL => kernelUniqueness a a U U L K ?_⟩
  exact fun f g h he => (hL f g h he).symm.trans (hr f g h he)

private theorem pairing (f g : TestSpace ℂ U) :
    kernelOperator (diagonal U) f g = ∫ x in U, f x * g x := by
  rw [kernelOperator_apply, diagonal_apply]
  change (∫ x : Space a in U, outerFun f g (diag x)) = _
  simp only [outerFun, diag, ContinuousLinearEquiv.apply_symm_apply]

private theorem inclusion_injective (U : Opens (Space a)) :
    Function.Injective (kernelOperator (diagonal U)) := by
  have hi (f : TestSpace ℂ U) : LocallyIntegrableOn f U volume :=
    f.continuous.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
  have he (f : TestSpace ℂ U) : kernelOperator (diagonal U) f = regularDistribution U f := by
    apply ContinuousLinearMap.ext
    intro g
    rw [pairing, regular_pairing a ℂ U f (hi f)]
  intro f g h
  rw [he, he] at h
  have ha := (regular_injectivity a ℂ U f g (hi f) (hi g)).mp h
  apply TestFunction.ext
  intro x
  by_cases hx : x ∈ U
  · exact Measure.eqOn_open_of_ae_eq ha U.isOpen f.continuous.continuousOn
      g.continuous.continuousOn hx
  · rw [f.zero_on_compl hx, g.zero_on_compl hx]

private theorem derivative_pairing (α : MultiIndex a) (f g : TestSpace ℂ U) :
    kernelOperator (((-1 : ℂ) ^ α.card) •
      distributionPartial (productIndex α (0 : MultiIndex a)) (diagonal U)) f g =
      ∫ x in U, multiPartial f α x * g x := by
  let β := productIndex α (0 : MultiIndex a)
  have hc : β.card = α.card := by simp [β, productIndex]
  obtain ⟨h,hh,hd⟩ := derivative_formula _ ℂ _ β (diagonal U) (productTest f g)
  rw [kernelOperator_apply, smul_apply, hd, smul_eq_mul,
    hc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, diagonal_apply]
  apply setIntegral_congr_fun U.isOpen.measurableSet
  intro x _
  dsimp only
  rw [hh]
  change P102.U4.multiPartial (outerFun f g) (productIndex α (0 : MultiIndex a)) (diag x) = _
  rw [outerFun_partial f.contDiff g.contDiff]
  simp only [outerFun, diag, ContinuousLinearEquiv.apply_symm_apply]
  simp [JointAnalysis.AN07.multiPartial, P102.U4.multiPartial, partialWord]

theorem diagonalDistribution : Expected.diagonalDistribution := by
  intro a U
  refine ⟨diagonal U, diagonal_apply,
    ⟨_, inclusion_injective U, pairing, unique _⟩, fun α => ?_⟩
  exact ⟨_, derivative_pairing α, unique _⟩

end JointAnalysis.AN07.D04_09
