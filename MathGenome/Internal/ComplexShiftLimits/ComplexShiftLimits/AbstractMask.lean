import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopCoordinates
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ComplexShiftLimits
noncomputable section

open ShiftLimits.ProcessSpec (circleHaar iid)
open ShiftLimits.LiftingSpec (rootSection uniformRoots)
open private sampleKernel measurable_maskedSite measurable_scaleMasked
  from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask

abbrev ResidueMask := AbstractMaskSpec.ResidueMask
abbrev MaskNoise := AbstractMaskSpec.MaskNoise
abbrev maskPhase := AbstractMaskSpec.maskPhase
abbrev MaskBackground := AbstractMaskSpec.MaskBackground
abbrev maskedPolynomial := @AbstractMaskSpec.maskedPolynomial
abbrev maskBackgroundKernel := AbstractMaskSpec.maskBackgroundKernel
abbrev scaleMasked := AbstractMaskSpec.scaleMasked
abbrev maskedSite := AbstractMaskSpec.maskedSite
abbrev maskInnovation := AbstractMaskSpec.maskInnovation
abbrev maskSiteKernel := AbstractMaskSpec.maskSiteKernel
abbrev maskPathKernel := AbstractMaskSpec.maskPathKernel
abbrev frozenMaskJointKernel := AbstractMaskSpec.frozenMaskJointKernel
abbrev frozenMaskKernel := AbstractMaskSpec.frozenMaskKernel
abbrev frozenMaskLaw := AbstractMaskSpec.frozenMaskLaw
abbrev maskJointLaw := AbstractMaskSpec.maskJointLaw
abbrev maskLaw := AbstractMaskSpec.maskLaw
abbrev haarMaskSiteKernel := AbstractMaskSpec.haarMaskSiteKernel
abbrev haarMaskPathKernel := AbstractMaskSpec.haarMaskPathKernel
abbrev haarMaskJointLaw := AbstractMaskSpec.haarMaskJointLaw
abbrev haarMaskLaw := AbstractMaskSpec.haarMaskLaw

theorem measurable_maskPhase : AbstractMaskSpec.measurable_maskPhaseType := AbstractMaskSpec.measurable_maskPhase
theorem measurable_maskedPolynomial : AbstractMaskSpec.measurable_maskedPolynomialType := AbstractMaskSpec.measurable_maskedPolynomial

private theorem sampleKernel_apply {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ν : ProbabilityMeasure β) {f : α × β → γ} (hf : Measurable f) (a : α) :
    sampleKernel ν f a = (ν : Measure β).map (fun v => f (a, v)) := by
  unfold sampleKernel
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

private theorem sampleKernel_path_product {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (ν : ProbabilityMeasure β)
    (f : ℤ → α × β → ℂ) (hf : ∀ h, Measurable (f h)) (a : α) :
    sampleKernel (iid ν) (fun p h => f h (p.1, p.2 h)) a =
      Measure.infinitePi (fun h => sampleKernel ν (f h) a) := by
  have hpath : Measurable (fun p : α × (ℤ → β) => fun h => f h (p.1, p.2 h)) :=
    Measurable.of_eval fun h =>
      (hf h).comp (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd))
  rw [sampleKernel_apply _ hpath]
  simp_rw [sampleKernel_apply _ (hf _) a]
  exact Measure.infinitePi_map_pi _ (fun h => (hf h).comp measurable_prodMk_left)

theorem maskedPolynomialZero : AbstractMaskSpec.maskedPolynomialZeroStatement := by
  intro t a
  change binomialPhase (Fin.snoc (α := fun _ => Circle) a t) = _
  rw [binomialPhaseZero]
  have hzero : (0 : Fin 1) = Fin.last 0 := rfl
  simp only [hzero, Fin.snoc_last]

theorem maskPhaseErasure : AbstractMaskSpec.maskPhaseErasureStatement := by
  intro M z hz
  have hn : ¬ 0 < M.radius z := by simp [hz]
  exact dite_eq_right hn

theorem maskBackgroundKernelApply : AbstractMaskSpec.maskBackgroundKernelApplyStatement := by
  intro k t
  unfold AbstractMaskSpec.maskBackgroundKernel
  exact sampleKernel_apply _ (measurable_snd.fst.prodMk
    ((measurable_maskedPolynomial k).comp (measurable_fst.prodMk measurable_snd.snd))) t

set_option maxHeartbeats 700000 in
private theorem liftLaw_eq_map_prod (r : ℕ+) (ν : ProbabilityMeasure Circle) :
    (NoiseSpec.liftLaw r ν : Measure Circle) =
      ((ν : Measure Circle).prod (uniformRoots r : Measure Circle)).map
        (fun p : Circle × Circle => rootSection r p.1 * p.2) := by
  have hroot : Measurable (fun p : Circle × Circle => rootSection r p.1 * p.2) :=
    ((ShiftLimits.LiftingSpec.measurable_rootSection r).comp measurable_fst).mul measurable_snd
  change (NoiseSpec.rootKernel r ∘ₘ (ν : Measure Circle)) = _
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hroot hs,
    Measure.prod_apply (hroot hs)]
  apply lintegral_congr
  intro z
  have hr : NoiseSpec.rootKernel r z =
      (uniformRoots r : Measure Circle).map (fun ε => rootSection r z * ε) :=
    sampleKernel_apply (uniformRoots r) hroot z
  rw [hr]
  exact Measure.map_apply (hroot.comp (measurable_prodMk_left (x := z))) hs

set_option maxHeartbeats 800000 in
theorem maskSiteKernelApply : AbstractMaskSpec.maskSiteKernelApplyStatement := by
  intro M r ρ h b
  change {ν : ProbabilityMeasure Circle // NoiseSpec.stabilizer ν = {1}} at ρ
  let d := maskPhase M (ResidueSpec.translate h b.1) * b.2 h
  let rot : Circle → Circle := fun g => d * g
  let root : Circle × Circle → Circle := fun p => rootSection r p.1 * p.2
  have hrot : Measurable rot := measurable_const.mul measurable_id
  have hrotPair : Measurable (Prod.map rot (id : Circle → Circle)) :=
    hrot.prodMap measurable_id
  have hroot : Measurable root :=
    ((ShiftLimits.LiftingSpec.measurable_rootSection r).comp measurable_fst).mul measurable_snd
  have hscale : Measurable (scaleMasked M h b.1) :=
    (measurable_scaleMasked M h).comp measurable_prodMk_left
  unfold AbstractMaskSpec.maskSiteKernel
  rw [sampleKernel_apply _ (measurable_maskedSite M r h), liftLaw_eq_map_prod]
  change _ = ((((ρ.val : Measure Circle).map rot).prod
    (uniformRoots r : Measure Circle)).map root).map (scaleMasked M h b.1)
  have hprod := Measure.map_prod_map (ρ.val : Measure Circle)
    (uniformRoots r : Measure Circle) hrot (measurable_id (α := Circle))
  rw [Measure.map_id] at hprod
  rw [hprod, Measure.map_map hroot hrotPair, Measure.map_map hscale (hroot.comp hrotPair)]
  rfl

theorem maskPathKernelProduct : AbstractMaskSpec.maskPathKernelProductStatement := by
  intro M r ρ b
  exact sampleKernel_path_product (maskInnovation r ρ)
    (fun h p => maskedSite M r h p.1 p.2.1 p.2.2) (measurable_maskedSite M r) b

private theorem scaleMasked_eq_zero (M : ResidueMask) (h : ℤ) (z : ResidueSpec.ProfiniteInt)
    (hz : M.radius (ResidueSpec.translate h z) = 0) : AbstractMaskSpec.scaleMasked M h z = fun _ => 0 := by
  funext u
  simp [AbstractMaskSpec.scaleMasked, hz]

theorem maskSiteErasure : AbstractMaskSpec.maskSiteErasureStatement := by
  intro M r ρ h b hz
  change {ν : ProbabilityMeasure Circle // NoiseSpec.stabilizer ν = {1}} at ρ
  rw [maskSiteKernelApply M r ρ h b, scaleMasked_eq_zero M h b.1 hz, Measure.map_const]
  simp

theorem haarMaskSiteKernelApply : AbstractMaskSpec.haarMaskSiteKernelApplyStatement := by
  intro M h z
  exact sampleKernel_apply circleHaar (measurable_scaleMasked M h) z

theorem haarMaskSiteErasure : AbstractMaskSpec.haarMaskSiteErasureStatement := by
  intro M h z hz
  rw [haarMaskSiteKernelApply M h z, scaleMasked_eq_zero M h z hz, Measure.map_const]
  simp

theorem haarMaskPathKernelProduct : AbstractMaskSpec.haarMaskPathKernelProductStatement := by
  intro M z
  exact sampleKernel_path_product circleHaar (fun h p => scaleMasked M h p.1 p.2)
    (measurable_scaleMasked M) z

theorem maskLawMixture : AbstractMaskSpec.maskLawMixtureStatement := by
  intro M r ρ k τ s hs
  change (frozenMaskKernel M r ρ k ∘ₘ (τ : Measure Circle)) s = _
  exact Measure.bind_apply hs (frozenMaskKernel M r ρ k).aemeasurable


/-- Forgetting the frozen background gives the frozen observed kernel. -/
theorem frozenMaskJointKernel_snd (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) :
    (frozenMaskJointKernel M r ρ k).snd = frozenMaskKernel M r ρ k := by
  change ((Kernel.id ×ₖ maskPathKernel M r ρ) ∘ₖ maskBackgroundKernel k).snd =
    maskPathKernel M r ρ ∘ₖ maskBackgroundKernel k
  rw [Kernel.snd_eq, Kernel.map_comp, ← Kernel.snd_eq, Kernel.snd_prod]

/-- The observed marginal of the joint model is the prescribed mixture. -/
theorem maskJointLaw_observed (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ)
    (τ : ProbabilityMeasure Circle) :
    (maskJointLaw M r ρ k τ : Measure (Circle × (MaskBackground × (ℤ → ℂ)))).snd.snd =
      (maskLaw M r ρ k τ : Measure (ℤ → ℂ)) := by
  change ((τ : Measure Circle) ⊗ₘ frozenMaskJointKernel M r ρ k).snd.snd = _
  rw [Measure.snd_compProd]
  change ((frozenMaskJointKernel M r ρ k ∘ₘ (τ : Measure Circle)).map Prod.snd) = _
  rw [Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq, frozenMaskJointKernel_snd]
  rfl

theorem haarMaskJointLaw_observed (M : ResidueMask) :
    (haarMaskJointLaw M : Measure (ResidueSpec.ProfiniteInt × (ℤ → ℂ))).snd =
      (haarMaskLaw M : Measure (ℤ → ℂ)) :=
  Measure.snd_compProd _ _

end
end ComplexShiftLimits
