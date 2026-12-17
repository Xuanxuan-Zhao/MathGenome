import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskStationary
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AbstractMask
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BinomialPhases
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ComplexShiftLimits

open MaskStationarySpec
open ShiftLimits.ProcessSpec (Stationary circleHaar iid firstProcessMarginal secondProcessMarginal)
open private triangular_preserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PolynomialStationary
open private residueTranslationPreserving profiniteResiduePath_translate measurable_profiniteResiduePath
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
open private sampleKernel measurable_maskedSite measurable_scaleMasked
  from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
open private sampleKernel_apply from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AbstractMask

noncomputable section

theorem maskLowerUpdate : lowerUpdateStatement := by
  intro k t
  let g (a : Fin k → Circle) (j : Fin k) := Fin.snoc (α := fun _ => Circle) a t j.succ
  have hcase (j : Fin k) (h : j.val + 1 < k) :
      ∀ a, g a j = a ⟨j.val + 1, h⟩ := by
    intro a
    have e : j.succ = (⟨j.val + 1, h⟩ : Fin k).castSucc := Fin.ext rfl
    exact (congrArg (Fin.snoc (α := fun _ => Circle) a t) e).trans (Fin.snoc_castSucc _ _ _)
  have hlast (j : Fin k) (h : ¬ j.val + 1 < k) : ∀ a, g a j = t := by
    intro a
    have e : j.succ = Fin.last k := Fin.ext (by simp; omega)
    simp [g, e]
  refine ⟨?_, ?_⟩
  · have hg : Measurable g := by
      apply Measurable.of_eval
      intro j
      by_cases h : j.val + 1 < k
      · simpa only [hcase j h] using measurable_pi_apply (⟨j.val + 1, h⟩ : Fin k)
      · simp only [hlast j h]
        exact measurable_const
    have hp := triangular_preserving k g hg (by
      intro j x y hxy
      by_cases h : j.val + 1 < k
      · simp only [hcase j h]
        exact hxy _ (Nat.lt_succ_self j.val)
      · simp only [hlast j h])
    convert hp using 1
    funext a j
    exact mul_comm _ _
  · intro a
    change binomialPhase (Fin.snoc (α := fun _ => Circle) (lowerUpdate t a) t) =
      shift (binomialPhase (Fin.snoc (α := fun _ => Circle) a t))
    rw [binomialPhaseShift]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.snoc_castSucc, lowerUpdate]
      rfl

theorem maskParameterStationary : maskParameterStationaryStatement := by
  intro r ρ k τ
  have hf (t : Circle) :=
    residueTranslationPreserving.prod ((maskLowerUpdate k t).1.prod
      ((ShiftLimits.stationary_iff_measurePreserving _).mp
        (ShiftLimits.stationary_iid (maskInnovation r ρ))))
  refine ⟨hf, (MeasurePreserving.id (τ : Measure Circle)).skew_product ?_
      (ae_of_all _ fun t => (hf t).map_eq)⟩
  apply (residueTranslationPreserving.measurable.comp measurable_snd.fst).prodMk
  apply Measurable.prodMk _ (ShiftLimits.measurable_shift.comp measurable_snd.snd.snd)
  apply Measurable.of_eval
  intro j
  let Ω := Circle × (ProfiniteInt × ((Fin k → Circle) × Path (Circle × Circle)))
  have ha : Measurable (fun x : Ω => x.2.2.1) := measurable_snd.snd.fst
  have ht : Measurable (fun x : Ω => Fin.snoc (α := fun _ => Circle) x.2.2.1 x.1 j.succ) := by
    refine Fin.lastCases ?_ (fun i => ?_) j.succ
    · simp only [Fin.snoc_last]
      exact measurable_fst
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp ha
  exact ((measurable_pi_apply j).comp ha).mul ht

private theorem translate_step (h : ℤ) (z : ProfiniteInt) :
    ResidueSpec.translate h (ResidueSpec.translate 1 z) = ResidueSpec.translate (h + 1) z :=
  congrFun (profiniteResiduePath_translate z) h

private theorem measurable_backgroundStep : Measurable backgroundStep :=
  (residueTranslationPreserving.measurable.comp measurable_fst).prodMk
    (ShiftLimits.measurable_shift.comp measurable_snd)

private theorem maskBackgroundPreserving (k : ℕ) (t : Circle) :
    MeasurePreserving backgroundStep (maskBackgroundKernel k t) (maskBackgroundKernel k t) := by
  rw [maskBackgroundKernelApply]
  have hP := (measurable_maskedPolynomial k).comp (measurable_const.prodMk measurable_snd :
    Measurable (fun p : ProfiniteInt × (Fin k → Circle) => (t, p.2)))
  exact (measurable_fst.prodMk hP).measurePreserving _ |>.of_semiconj
    (residueTranslationPreserving.prod (maskLowerUpdate k t).1)
    (fun p => Prod.ext rfl ((maskLowerUpdate k t).2 p.2)) measurable_backgroundStep

/-- Equivariance of a path sampled from the same site rule with fresh iid marks. -/
private theorem sample_shift {B I : Type*} [MeasurableSpace B] [MeasurableSpace I]
    (ν : ProbabilityMeasure I) (F : ℤ → B × I → ℂ) (hF : ∀ h, Measurable (F h))
    (T : B → B) (he : ∀ h b u, F h (T b, u) = F (h + 1) (b, u)) (b : B) :
    (sampleKernel (iid ν) (fun p h => F h (p.1, p.2 h)) b).map shift =
      sampleKernel (iid ν) (fun p h => F h (p.1, p.2 h)) (T b) := by
  let f (p : B × Path I) : Path ℂ := fun h => F h (p.1, p.2 h)
  have hf : Measurable f := Measurable.of_eval fun h =>
    (hF h).comp (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd))
  have hf' (a : B) : Measurable (fun u : Path I => f (a, u)) :=
    hf.comp measurable_prodMk_left
  have hShift := (ShiftLimits.stationary_iff_measurePreserving _).mp (ShiftLimits.stationary_iid ν)
  have hs : Measurable (shift : Path ℂ → Path ℂ) := ShiftLimits.measurable_shift
  have hi : Measurable (shift : Path I → Path I) := ShiftLimits.measurable_shift
  have hiMap : (iid ν : Measure (Path I)).map shift = (iid ν : Measure (Path I)) :=
    hShift.map_eq
  rw [sampleKernel_apply _ hf, sampleKernel_apply _ hf, Measure.map_map hs (hf' b)]
  have hEq : shift ∘ (fun u : Path I => f (b, u)) = (fun u : Path I => f (T b, u)) ∘ shift := by
    funext u h
    exact (he h b (u (h + 1))).symm
  rw [hEq, ← Measure.map_map (hf' (T b)) hi, hiMap]

private theorem maskedSite_step (M : ResidueMask) (r : ℕ+) (h : ℤ) (b : MaskBackground)
    (g ε : Circle) :
    maskedSite M r h (backgroundStep b) g ε = maskedSite M r (h + 1) b g ε := by
  change AbstractMaskSpec.maskedSite M r h (backgroundStep b) g ε =
    AbstractMaskSpec.maskedSite M r (h + 1) b g ε
  unfold AbstractMaskSpec.maskedSite AbstractMaskSpec.scaleMasked
  simp only [backgroundStep, translate_step]
  rfl

set_option maxHeartbeats 650000 in
theorem maskKernelEquivariance : maskKernelEquivarianceStatement := by
  intro M r ρ
  refine ⟨fun h b => ?_, fun b => ?_⟩
  · unfold AbstractMaskSpec.maskSiteKernel
    rw [sampleKernel_apply _ (measurable_maskedSite M r h),
      sampleKernel_apply _ (measurable_maskedSite M r (h + 1))]
    congr 1
    exact funext fun u => maskedSite_step M r h b u.1 u.2
  · exact sample_shift (maskInnovation r ρ) (fun h p => maskedSite M r h p.1 p.2.1 p.2.2)
      (measurable_maskedSite M r) backgroundStep
      (fun h b p => maskedSite_step M r h b p.1 p.2) b

private theorem scaleMasked_step (M : ResidueMask) (h : ℤ) (z : ProfiniteInt) (u : Circle) :
    scaleMasked M h (ResidueSpec.translate 1 z) u = scaleMasked M (h + 1) z u := by
  change AbstractMaskSpec.scaleMasked M h (ResidueSpec.translate 1 z) u =
    AbstractMaskSpec.scaleMasked M (h + 1) z u
  unfold AbstractMaskSpec.scaleMasked
  rw [translate_step]

theorem haarMaskKernelEquivariance : haarMaskKernelEquivarianceStatement := by
  intro M
  refine ⟨fun h z => ?_, fun z => ?_⟩
  · rw [haarMaskSiteKernelApply, haarMaskSiteKernelApply]
    congr 1
    exact funext (scaleMasked_step M h z)
  · exact sample_shift circleHaar (fun h p => scaleMasked M h p.1 p.2)
      (measurable_scaleMasked M) (ResidueSpec.translate 1) (scaleMasked_step M) z

private theorem compProd_preserving {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} [SFinite μ] {κ : Kernel A B} [IsSFiniteKernel κ]
    {f : A → A} {g : B → B} (hf : MeasurePreserving f μ μ) (hg : Measurable g)
    (he : ∀ a, (κ a).map g = κ (f a)) :
    MeasurePreserving (Prod.map f g) (μ ⊗ₘ κ) (μ ⊗ₘ κ) := by
  have hm := hf.measurable.prodMap hg
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    ← hf.lintegral_comp (Kernel.measurable_kernel_prodMk_left hs)]
  apply lintegral_congr
  intro a
  rw [← he, Measure.map_apply hg (measurable_prodMk_left hs)]
  rfl

private theorem frozenJoint_compProd (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ)
    (t : Circle) :
    frozenMaskJointKernel M r ρ k t = maskBackgroundKernel k t ⊗ₘ maskPathKernel M r ρ := by
  rw [Measure.compProd_eq_comp_prod]
  rfl

private theorem stationary_marginal {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    {μ : Measure A} {f : A → A} {p : A → Path E} {ν : ProcessLaw E}
    (h : MeasurePreserving f μ μ) (hp : Measurable p)
    (hν : μ.map p = (ν : Measure (Path E))) (he : Function.Semiconj p f shift) :
    Stationary ν :=
  (ShiftLimits.stationary_iff_measurePreserving ν).mpr
    ((⟨hp, hν⟩ : MeasurePreserving p μ (ν : Measure (Path E))).of_semiconj
      h he ShiftLimits.measurable_shift)

theorem frozenMaskStationary : frozenMaskStationaryStatement := by
  intro M r ρ k t
  have h : MeasurePreserving jointStep (frozenMaskJointKernel M r ρ k t)
      (frozenMaskJointKernel M r ρ k t) := by
    rw [frozenJoint_compProd]
    exact compProd_preserving (maskBackgroundPreserving k t) ShiftLimits.measurable_shift
      (maskKernelEquivariance M r ρ).2
  refine ⟨h, stationary_marginal h measurable_snd ?_ (fun _ => rfl)⟩
  change (frozenMaskJointKernel M r ρ k t).snd = frozenMaskKernel M r ρ k t
  exact congrArg (fun κ : Kernel Circle (Path ℂ) => κ t)
    (frozenMaskJointKernel_snd M r ρ k)

theorem maskStationary : maskStationaryStatement := by
  intro M r ρ k τ
  let μ := (τ : Measure Circle) ⊗ₘ frozenMaskJointKernel M r ρ k
  have h : MeasurePreserving (Prod.map id jointStep) μ μ :=
    compProd_preserving (MeasurePreserving.id (τ : Measure Circle))
      ((frozenMaskStationary M r ρ k 1).1.measurable)
      (fun t => (frozenMaskStationary M r ρ k t).1.map_eq)
  refine ⟨h, stationary_marginal h measurable_snd.snd ?_ (fun _ => rfl)⟩
  change μ.map (Prod.snd ∘ Prod.snd) = (maskLaw M r ρ k τ : Measure (Path ℂ))
  rw [← Measure.map_map measurable_snd measurable_snd]
  exact maskJointLaw_observed M r ρ k τ

theorem haarMaskStationary : haarMaskStationaryStatement := by
  intro M
  have h : MeasurePreserving haarJointStep (haarMaskJointLaw M : Measure _)
      (haarMaskJointLaw M : Measure _) :=
    compProd_preserving residueTranslationPreserving ShiftLimits.measurable_shift
      (haarMaskKernelEquivariance M).2
  exact ⟨h, stationary_marginal h measurable_snd (haarMaskJointLaw_observed M) (fun _ => rfl)⟩

private theorem measurable_leadingDifference (k : ℕ) : Measurable (leadingDifference k) := by
  have hd : Measurable (TopCoordinatesSpec.unitPhaseDifference : Path Circle → Path Circle) :=
    Measurable.of_eval fun h => (measurable_pi_apply (h + 1)).div (measurable_pi_apply h)
  exact (measurable_pi_apply 0).comp (hd.iterate k)

private theorem frozen_top_background (k : ℕ) (t : Circle) :
    ∀ᵐ b ∂(maskBackgroundKernel k t), leadingDifference k b.2 = t := by
  rw [maskBackgroundKernelApply, ae_map_iff]
  · exact ae_of_all _ fun p =>
      ((binomialPhaseCoordinates k (Fin.snoc (α := fun _ => Circle) p.2 t)).2
        (Fin.last k)).trans (Fin.snoc_last (α := fun _ => Circle) t p.2)
  · exact (measurable_fst.prodMk ((measurable_maskedPolynomial k).comp
      (measurable_const.prodMk measurable_snd))).aemeasurable
  · exact measurableSet_eq_fun ((measurable_leadingDifference k).comp measurable_snd)
      measurable_const

theorem maskDisintegration : maskDisintegrationStatement := by
  intro M r ρ k
  have ht (t : Circle) : ∀ᵐ x ∂(frozenMaskJointKernel M r ρ k t),
      leadingDifference k x.1.2 = t := by
    rw [frozenJoint_compProd]
    exact Measure.ae_compProd_of_ae_fst _ (measurableSet_eq_fun
      ((measurable_leadingDifference k).comp measurable_snd) measurable_const)
      (frozen_top_background k t)
  refine ⟨fun t => ⟨frozenJoint_compProd M r ρ k t, ht t⟩, fun τ => ?_,
    maskPathKernelProduct M r ρ⟩
  refine ⟨Measure.fst_compProd _ _, rfl, ?_, ?_⟩
  · apply Measure.ae_compProd_of_ae_ae
    · exact measurableSet_eq_fun ((measurable_leadingDifference k).comp measurable_snd.fst.snd)
        measurable_fst
    · exact ae_of_all _ ht
  · change ((τ : Measure Circle) ⊗ₘ frozenMaskJointKernel M r ρ k).snd = _
    rw [Measure.snd_compProd]
    change (((Kernel.id ×ₖ maskPathKernel M r ρ) ∘ₖ maskBackgroundKernel k) ∘ₘ
      (τ : Measure Circle)) = _
    rw [← Measure.comp_assoc, ← Measure.compProd_eq_comp_prod]

theorem haarMaskDisintegration : haarMaskDisintegrationStatement :=
  fun M => ⟨rfl, haarMaskPathKernelProduct M⟩


private theorem measurable_phasePolynomial (k : ℕ) :
    MeasurableSet {P : Path Circle | IsPhasePolynomial k P} := by
  have hd : Measurable (TopCoordinatesSpec.unitPhaseDifference : Path Circle → Path Circle) :=
    Measurable.of_eval fun h => (measurable_pi_apply (h + 1)).div (measurable_pi_apply h)
  exact measurableSet_eq_fun (hd.iterate (k + 1)) measurable_const

private theorem background_phasePolynomial (k : ℕ) (t : Circle) :
    ∀ᵐ b ∂(maskBackgroundKernel k t), IsPhasePolynomial k b.2 := by
  rw [maskBackgroundKernelApply, ae_map_iff]
  · exact ae_of_all _ fun p =>
      (binomialPhaseCoordinates k (Fin.snoc (α := fun _ => Circle) p.2 t)).1
  · exact (measurable_fst.prodMk ((measurable_maskedPolynomial k).comp
      (measurable_const.prodMk measurable_snd))).aemeasurable
  · exact measurable_snd (measurable_phasePolynomial k)

theorem maskBackgroundEntropy : maskBackgroundEntropyStatement := by
  intro k τ
  let ν : ProbabilityMeasure MaskBackground :=
    ⟨maskBackgroundKernel k ∘ₘ (τ : Measure Circle), inferInstance⟩
  change Stationary (ν.map maskBackgroundPath) ∧
    EntropySpec.processEntropy (ν.map maskBackgroundPath) = 0
  have hb : MeasurePreserving backgroundStep (ν : Measure MaskBackground) (ν : Measure MaskBackground) := by
    refine ⟨measurable_backgroundStep, ?_⟩
    change (maskBackgroundKernel k ∘ₘ (τ : Measure Circle)).map backgroundStep = _
    rw [Measure.map_comp _ _ measurable_backgroundStep]
    congr 1
    ext t s hs
    rw [Kernel.map_apply _ measurable_backgroundStep, (maskBackgroundPreserving k t).map_eq]
  have hpath : Measurable maskBackgroundPath := Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp (measurable_profiniteResiduePath.comp measurable_fst)).prodMk
      ((measurable_pi_apply h).comp measurable_snd)
  have hpS : Stationary (ν.map maskBackgroundPath) :=
    stationary_marginal hb hpath (ProbabilityMeasure.toMeasure_map ν).symm
      (fun b => funext fun h => Prod.ext (translate_step h b.1) rfl)
  refine ⟨hpS, processEntropyPairZero _ hpS ?_ ?_⟩
  · have hres : (ν : Measure MaskBackground).map Prod.fst = ResidueSpec.residueHaar := by
      change (maskBackgroundKernel k ∘ₘ (τ : Measure Circle)).map Prod.fst = _
      rw [Measure.map_comp _ _ measurable_fst]
      have hκ : (maskBackgroundKernel k).map Prod.fst =
          Kernel.const Circle ResidueSpec.residueHaar := by
        ext t s hs
        have hP : Measurable (fun p : ProfiniteInt × (Fin k → Circle) =>
            (p.1, AbstractMaskSpec.maskedPolynomial t p.2)) :=
          measurable_fst.prodMk ((measurable_maskedPolynomial k).comp
            (measurable_const.prodMk measurable_snd))
        rw [Kernel.map_apply _ measurable_fst, Kernel.const_apply, maskBackgroundKernelApply,
          Measure.map_map measurable_fst hP]
        exact congrArg (fun m : Measure ProfiniteInt => m s) Measure.fst_prod
      rw [hκ, Measure.const_comp, measure_univ, one_smul]
    have he : firstProcessMarginal (ν.map maskBackgroundPath) = profiniteResidueLaw := by
      apply Subtype.ext
      have hf : Measurable (fun x : Path (ProfiniteInt × Circle) => fun i => (x i).1) :=
        Measurable.of_eval fun i => (measurable_pi_apply i).fst
      change ((ν : Measure MaskBackground).map maskBackgroundPath).map
        (fun x i => (x i).1) = _
      rw [Measure.map_map hf hpath]
      change (ν : Measure MaskBackground).map (profiniteResiduePath ∘ Prod.fst) =
        (profiniteResidueLaw : Measure (Path ProfiniteInt))
      rw [← Measure.map_map measurable_profiniteResiduePath measurable_fst, hres]
      exact rfl
    rw [he]
    exact profiniteResidueEntropyZero
  · have hproj : secondProcessMarginal (ν.map maskBackgroundPath) = ν.map Prod.snd := by
      apply Subtype.ext
      have hf : Measurable (fun x : Path (ProfiniteInt × Circle) => fun i => (x i).2) :=
        Measurable.of_eval fun i => (measurable_pi_apply i).snd
      change ((ν : Measure MaskBackground).map maskBackgroundPath).map
        (fun x i => (x i).2) = (ν : Measure MaskBackground).map Prod.snd
      rw [Measure.map_map hf hpath]
      rfl
    rw [hproj]
    apply polynomialRadiansEntropyZero k _
      (stationary_marginal hb measurable_snd (ProbabilityMeasure.toMeasure_map ν).symm (fun _ => rfl))
    have hpol : ∀ᵐ P ∂((ν.map Prod.snd : ProbabilityMeasure (Path Circle)) : Measure (Path Circle)),
        IsPhasePolynomial k P := by
      rw [ProbabilityMeasure.toMeasure_map,
        ae_map_iff measurable_snd.aemeasurable (measurable_phasePolynomial k)]
      exact Measure.ae_comp_of_ae_ae (measurable_snd (measurable_phasePolynomial k))
        (ae_of_all _ (background_phasePolynomial k))
    filter_upwards [hpol] with P hP
    obtain ⟨p, hp, hrep⟩ := phasePolynomialRealAngle k P hP
    refine ⟨fun j => p.coeff j.val, fun h => ?_⟩
    have he := Polynomial.eval_eq_sum_range' (p := p) (Nat.lt_succ_of_le hp) (h : ℝ)
    rw [hrep]
    change Circle.exp (p.eval (h : ℝ)) = Circle.exp (∑ j : Fin (k + 1), p.coeff j.val * (h : ℝ) ^ j.val)
    exact congrArg Circle.exp (he.trans
      (Fin.sum_univ_eq_sum_range (fun i : ℕ => p.coeff i * (h : ℝ) ^ i) (k + 1)).symm)

/-- A point mass for the top law gives zero entropy on every frozen fibre. -/
theorem frozenMaskBackgroundEntropy (k : ℕ) (t : Circle) :
    let ν : ProbabilityMeasure MaskBackground := ⟨maskBackgroundKernel k t, inferInstance⟩
    Stationary (ν.map maskBackgroundPath) ∧ EntropySpec.processEntropy (ν.map maskBackgroundPath) = 0 := by
  let τ : ProbabilityMeasure Circle := ⟨Measure.dirac t, inferInstance⟩
  have h := maskBackgroundEntropy k τ
  let ν : ProbabilityMeasure MaskBackground := ⟨maskBackgroundKernel k t, inferInstance⟩
  let ν' : ProbabilityMeasure MaskBackground :=
    ⟨maskBackgroundKernel k ∘ₘ (τ : Measure Circle), inferInstance⟩
  have e : ν' = ν := by
    apply Subtype.ext
    exact Measure.dirac_bind (maskBackgroundKernel k).measurable t
  change Stationary (ν'.map maskBackgroundPath) ∧
    EntropySpec.processEntropy (ν'.map maskBackgroundPath) = 0 at h
  rw [e] at h
  exact h

end
end ComplexShiftLimits
