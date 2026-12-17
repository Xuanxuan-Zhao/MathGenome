import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskSufficiency
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskCoset
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StationaryCoupling
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ComplexShiftLimits.MaskSufficiency

open MaskSufficiencySpec
open ShiftLimits.ProcessSpec (circleHaar)
open private preserving_add ae_radii_sites from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskClosed

noncomputable section

private abbrev haar := (circleHaar : Measure Circle)

private local instance : Measure.IsHaarMeasure haar := by
  change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
  unfold OrdinaryV89.AffineRecords.circleLaw
  infer_instance

private abbrev lowerHaar (k : ℕ) : Measure (Fin k → Circle) :=
  Measure.pi (fun _ => haar)

private theorem lowerHaar_mul {k : ℕ} (q : Fin k → Circle) :
    MeasurePreserving (fun l : Fin k → Circle => fun j => q j * l j)
      (lowerHaar k) (lowerHaar k) :=
  measurePreserving_pi _ _ fun j => measurePreserving_mul_left haar (q j)

private theorem maskedPolynomial_mul {k : ℕ} (u t : Circle) (q l : Fin k → Circle)
    (h : ℤ) :
    maskedPolynomial (u * t) (fun j => q j * l j) h =
      maskedPolynomial u q h * maskedPolynomial t l h := by
  simp only [maskedPolynomial, AbstractMaskSpec.maskedPolynomial, TopCoordinatesSpec.binomialPhase]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [mul_zpow]
  · simp [mul_zpow]

private theorem pathKernel_eq {M₁ M₂ : ResidueMask} (r : ℕ+) (ρ : MaskNoise)
    (z₁ z₂ : ProfiniteInt) (P₁ P₂ : Path Circle)
    (hr : ∀ h, M₁.radius (translate h z₁) = M₂.radius (translate h z₂))
    (hp : ∀ h, 0 < M₁.radius (translate h z₁) →
      maskPhase M₁ (translate h z₁) * P₁ h = maskPhase M₂ (translate h z₂) * P₂ h) :
    maskPathKernel M₁ r ρ (z₁, P₁) = maskPathKernel M₂ r ρ (z₂, P₂) := by
  rw [maskPathKernelProduct, maskPathKernelProduct]
  congr 1
  funext h
  rcases eq_or_lt_of_le (show 0 ≤ M₁.radius (translate h z₁) from zero_le) with hz | hl
  · rw [maskSiteErasure M₁ r ρ h (z₁, P₁) hz.symm,
      maskSiteErasure M₂ r ρ h (z₂, P₂) ((hr h).symm.trans hz.symm)]
  · rw [maskSiteKernelApply, maskSiteKernelApply]
    change (NoiseSpec.liftLaw r
      (NoiseSpec.rotateLaw (maskPhase M₁ (translate h z₁) * P₁ h) ρ.val) :
      Measure Circle).map (scaleMasked M₁ h z₁) = _
    rw [hp h hl]
    congr 1
    funext v
    simp only [AbstractMaskSpec.scaleMasked, hr h]

private theorem measurable_polynomialBackground (k : ℕ) (t : Circle) :
    Measurable (fun p : ProfiniteInt × (Fin k → Circle) =>
      (p.1, maskedPolynomial t p.2)) :=
  measurable_fst.prodMk ((measurable_maskedPolynomial k).comp
    (measurable_const.prodMk measurable_snd))

private theorem frozen_apply (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (k : ℕ) (t : Circle) {s : Set (Path ℂ)} (hs : MeasurableSet s) :
    (frozenMaskLaw M r ρ k t : Measure (Path ℂ)) s =
      ∫⁻ z, ∫⁻ l, maskPathKernel M r ρ (z, maskedPolynomial t l) s
        ∂lowerHaar k ∂residueHaar := by
  change ((maskPathKernel M r ρ ∘ₖ maskBackgroundKernel k) t) s = _
  rw [Kernel.comp_apply' _ _ _ hs, maskBackgroundKernelApply,
    lintegral_map ((maskPathKernel M r ρ).measurable_coe hs) (measurable_polynomialBackground k t)]
  exact lintegral_prod _ (((maskPathKernel M r ρ).measurable_coe hs).comp
    (measurable_polynomialBackground k t)).aemeasurable

theorem frozenMaskLawEq : frozenMaskLawEqStatement := by
  rintro M₁ M₂ r ρ k t₁ t₂ ⟨a, hr, hp⟩
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun s hs => ?_
  rw [frozen_apply _ _ _ _ _ hs, frozen_apply _ _ _ _ _ hs]
  have hm : Measurable (fun p : ProfiniteInt × (Fin k → Circle) =>
      maskPathKernel M₂ r ρ (p.1, maskedPolynomial t₂ p.2) s) :=
    ((maskPathKernel M₂ r ρ).measurable_coe hs).comp (measurable_polynomialBackground k t₂)
  rw [← (preserving_add a).lintegral_comp (hm.lintegral_prod_right' (ν := lowerHaar k))]
  -- Compare the inner Haar integrals at a fixed residue, where a witness can be chosen locally.
  apply lintegral_congr_ae
  filter_upwards [ae_radii_sites hr, hp] with z hz hQ
  obtain ⟨_, ⟨A, hA, rfl⟩, hmatch⟩ := hQ
  let q : Fin k → Circle := fun j => A j.castSucc
  have hQ : maskedPolynomial (t₂ / t₁) q = binomialPhase A := by
    simp only [maskedPolynomial, AbstractMaskSpec.maskedPolynomial]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.snoc_last, TopCoordinatesSpec.topCoefficient] using hA.symm
    · simp [q]
  have hmeas : Measurable (fun l : Fin k → Circle =>
      maskPathKernel M₂ r ρ (z + a, maskedPolynomial t₂ l) s) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [← (lowerHaar_mul q).lintegral_comp hmeas]
  apply lintegral_congr
  intro l
  congr 1
  apply pathKernel_eq _ _ _ _ _ _ hz
  intro h hl
  have he := maskedPolynomial_mul (t₂ / t₁) t₁ q l h
  rw [div_mul_cancel, hQ] at he
  rw [he, ← mul_assoc, ← hmatch h hl]

private theorem finiteCircleSubgroup_power (H : Subgroup Circle)
    (hH : (H : Set Circle).Finite) :
    (H : Set Circle) = {v | v ^ (H : Set Circle).ncard = 1} := by
  let m := (H : Set Circle).ncard
  let r : ℕ+ := ⟨m, (Set.ncard_pos hH).2 ⟨1, H.one_mem⟩⟩
  obtain ⟨e, he, hRange, -⟩ := NoiseSymmetry.uniformRootFiber r 1
  have hc : ({v : Circle | v ^ m = 1} : Set Circle).ncard = m := by
    change Set.range e = {v : Circle | v ^ m = 1} at hRange
    rw [← hRange, Set.ncard_range_of_injective he]
    simp [r]
  have hfinite : ({v : Circle | v ^ m = 1} : Set Circle).Finite :=
    Set.finite_of_ncard_pos (hc.symm ▸ r.pos)
  apply Set.eq_of_subset_of_ncard_le _ hc.le hfinite
  intro v hv
  let : Finite H := hH.to_subtype
  exact congrArg (fun y : H => (y : Circle)) (pow_card_eq_one' (x := ⟨v, hv⟩))

private theorem cross_ratio_of_power {M₁ M₂ : ResidueMask} {k : ℕ} {ξ : Circle}
    (hξ : ξ ∈ maskLeadingSet k M₁ M₂) (v : Circle)
    (hv : (v / ξ) ^ (maskLeadingSet k M₁ M₁).ncard = 1) :
    v ∈ maskLeadingSet k M₁ M₂ := by
  obtain ⟨H, hH, hfinite⟩ := MaskCoset.finiteSelfLeadingSet k M₁
  have hroots := finiteCircleSubgroup_power H hfinite
  rw [hH] at hroots
  have hv' : v / ξ ∈ maskLeadingSet k M₁ M₁ := by
    change v / ξ ∈ MaskAdmissibilitySpec.maskLeadingSet k M₁ M₁
    rw [hroots]
    exact hv
  obtain ⟨a, ha⟩ := hξ
  obtain ⟨b, hb⟩ := hv'
  exact ⟨b + a, by simpa only [div_mul_cancel] using MaskClosed.admissibleComp hb ha⟩

/-- Couple the two top phases over the common powered law. -/
theorem maskLawEq : maskLawEqStatement := by
  intro M₁ M₂ r ρ k τ₁ τ₂ ξ hξ m hpow
  let f (t : Circle) := (ξ * t) ^ m
  let g (t : Circle) := t ^ m
  have hf : Measurable f := (measurable_const.mul measurable_id).pow_const m
  have hg : Measurable g := measurable_id.pow_const m
  obtain ⟨κ, η, -, -, -, -, hcouple⟩ :=
    StationaryCoupling.commonLawCoupling (τ₁ : Measure Circle) (τ₂ : Measure Circle)
      f g hf.aemeasurable hg.aemeasurable hpow.symm
  let π : Measure (Circle × Circle) :=
    StationaryCoupling.Specs.relativeProduct ((τ₁ : Measure Circle).map f) κ η
  have hfst : π.map Prod.fst = (τ₁ : Measure Circle) := hcouple.2.1
  have hsnd : π.map Prod.snd = (τ₂ : Measure Circle) := hcouple.2.2.1
  have hsame : ∀ᵐ p ∂π, f p.1 = g p.2 := hcouple.2.2.2.1
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun s hs => ?_
  rw [maskLawMixture _ _ _ _ _ hs, maskLawMixture _ _ _ _ _ hs, ← hfst, ← hsnd]
  have hm₁ := (frozenMaskKernel M₁ r ρ k).measurable_coe hs
  have hm₂ := (frozenMaskKernel M₂ r ρ k).measurable_coe hs
  change (∫⁻ t, frozenMaskKernel M₁ r ρ k t s ∂π.map Prod.fst) =
    (∫⁻ t, frozenMaskKernel M₂ r ρ k t s ∂π.map Prod.snd)
  rw [lintegral_map hm₁ measurable_fst, lintegral_map hm₂ measurable_snd]
  apply lintegral_congr_ae
  filter_upwards [hsame] with p hp
  have hv : (p.2 / p.1 / ξ) ^ m = 1 := by
    change (ξ * p.1) ^ m = p.2 ^ m at hp
    rw [← div_mul_eq_div_div_swap, div_pow, hp, div_self']
  exact congrArg (fun ν : ProcessLaw ℂ => (ν : Measure (Path ℂ)) s)
    (frozenMaskLawEq M₁ M₂ r ρ k p.1 p.2 (cross_ratio_of_power hξ _ hv))

theorem haarMaskLawEq : haarMaskLawEqStatement := by
  intro M₁ M₂ a hr
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun s hs => ?_
  change (haarMaskPathKernel M₁ ∘ₘ residueHaar) s =
    (haarMaskPathKernel M₂ ∘ₘ residueHaar) s
  rw [Measure.bind_apply hs (haarMaskPathKernel M₁).aemeasurable,
    Measure.bind_apply hs (haarMaskPathKernel M₂).aemeasurable,
    ← (preserving_add a).lintegral_comp ((haarMaskPathKernel M₂).measurable_coe hs)]
  apply lintegral_congr_ae
  filter_upwards [ae_radii_sites hr] with z hz
  change haarMaskPathKernel M₁ z s = haarMaskPathKernel M₂ (z + a) s
  rw [haarMaskPathKernelProduct, haarMaskPathKernelProduct]
  congr 2
  funext h
  rw [haarMaskSiteKernelApply, haarMaskSiteKernelApply]
  congr 1
  funext v
  simp only [AbstractMaskSpec.scaleMasked, hz h]

end

end ComplexShiftLimits.MaskSufficiency
