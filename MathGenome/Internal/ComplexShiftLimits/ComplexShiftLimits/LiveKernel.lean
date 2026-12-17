import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiveKernel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StationaryCoupling
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiftProperties
import Batteries.Tactic.OpenPrivate
import Mathlib.Probability.Kernel.CompProdEqIff

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ComplexShiftLimits.LiveKernel

open LiveKernelSpec MaskStationarySpec
open ShiftSpec (Path ProcessLaw shift)
open ShiftLimits.ProcessSpec (circleHaar)
open NoiseSpec (rotateLaw stabilizer liftLaw)

noncomputable section

set_option maxHeartbeats 650000

open private measurable_scaleMasked from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
open private pair_measurable measurable_obs measurable_rootedBackground lintegral_completion_eq
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction
open private measurable_profiniteResiduePath from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground

private theorem measurable_unitPhase : Measurable unitPhase := by
  unfold unitPhase
  let f (x : ↥(({(0 : ℂ)} : Set ℂ)ᶜ)) : Circle := ⟨(x : ℂ) / (‖(x : ℂ)‖ : ℂ), by
    rw [show (x : ℂ) / (‖(x : ℂ)‖ : ℂ) ∈ Submonoid.unitSphere ℂ ↔
        ‖(x : ℂ) / (‖(x : ℂ)‖ : ℂ)‖ = 1 from mem_sphere_zero_iff_norm]
    simp [show (x : ℂ) ≠ 0 from x.2]⟩
  have hf : Measurable f := Measurable.subtype_mk ((measurable_id.div
    (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)).comp
      measurable_subtype_coe)
  exact Measurable.dite (s := {(0 : ℂ)}) (f := fun _ => (1 : Circle)) (g := f)
    measurable_const hf (measurableSet_singleton _)

private theorem norm_scale (M : AbstractMaskSpec.ResidueMask) (h : ℤ) (z : ResidueSpec.ProfiniteInt) (w : Circle) :
    ‖AbstractMaskSpec.scaleMasked M h z w‖ = (M.radius (ResidueSpec.translate h z) : ℝ) := by
  unfold AbstractMaskSpec.scaleMasked
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem unitPhase_scale (M : AbstractMaskSpec.ResidueMask) (h : ℤ) (z : ResidueSpec.ProfiniteInt)
    (hz : 0 < M.radius (ResidueSpec.translate h z)) (w : Circle) :
    unitPhase (AbstractMaskSpec.scaleMasked M h z w) = w := by
  have hn : AbstractMaskSpec.scaleMasked M h z w ≠ 0 := by
    intro he
    have H := norm_scale M h z w
    rw [he, norm_zero] at H
    exact (ne_of_gt (show (0 : ℝ) < (M.radius (ResidueSpec.translate h z) : ℝ) from hz)) H.symm
  let x := AbstractMaskSpec.scaleMasked M h z w
  have hx : ‖x‖ = (M.radius (ResidueSpec.translate h z) : ℝ) := norm_scale M h z w
  have he : (unitPhase x : ℂ) = x / (‖x‖ : ℂ) := by
    unfold unitPhase
    exact congrArg (fun u : Circle => (u : ℂ)) (dite_eq_right hn)
  apply Circle.ext
  change (unitPhase x : ℂ) = (w : ℂ)
  rw [he, hx]
  have hc : ((M.radius (ResidueSpec.translate h z) : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (show (0 : ℝ) < (M.radius (ResidueSpec.translate h z) : ℝ) from hz))
  change (((M.radius (ResidueSpec.translate h z) : ℝ) : ℂ) * (w : ℂ)) /
    ((M.radius (ResidueSpec.translate h z) : ℝ) : ℂ) = (w : ℂ)
  rw [mul_comm, mul_div_cancel_right₀ _ hc]

private theorem rotate_mul (v w : Circle) (ρ : ProbabilityMeasure Circle) :
    rotateLaw v (rotateLaw w ρ) = rotateLaw (v * w) ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((ρ : Measure Circle).map (fun z => w * z)).map (fun z => v * z) = _
  have hv : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
  have hw : Measurable (fun z : Circle => w * z) := measurable_const.mul measurable_id
  rw [Measure.map_map hv hw]
  simp only [Function.comp_def, mul_assoc, ShiftLimits.ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map]

private theorem rotate_one (ρ : ProbabilityMeasure Circle) : rotateLaw 1 ρ = ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  change (ρ : Measure Circle).map (fun z => 1 * z) = _
  simp

private theorem rotate_cancel (v : Circle) {ρ σ : ProbabilityMeasure Circle}
    (he : rotateLaw v ρ = rotateLaw v σ) : ρ = σ := by
  simpa only [rotate_mul, inv_mul_cancel, rotate_one] using congrArg (rotateLaw v⁻¹) he

private theorem rotate_injective (ρ : AbstractMaskSpec.MaskNoise) :
    Injective (fun v => rotateLaw v ρ.val) := by
  intro v w he
  change rotateLaw v ρ.val = rotateLaw w ρ.val at he
  have hv : v⁻¹ * w ∈ stabilizer ρ.val := by
    change rotateLaw (v⁻¹ * w) ρ.val = ρ.val
    rw [← rotate_mul, ← he, rotate_mul, inv_mul_cancel, rotate_one]
  have hs : NoiseSpec.stabilizer ρ.val = {1} := ρ.property
  change v⁻¹ * w ∈ NoiseSpec.stabilizer ρ.val at hv
  rw [hs, Set.mem_singleton_iff] at hv
  exact inv_mul_eq_one.mp hv

private theorem stabilizer_rotate (v : Circle) (ρ : ProbabilityMeasure Circle) :
    stabilizer (rotateLaw v ρ) = stabilizer ρ := by
  ext w
  change (rotateLaw w (rotateLaw v ρ) = rotateLaw v ρ) ↔ rotateLaw w ρ = ρ
  rw [rotate_mul, mul_comm w v, ← rotate_mul]
  exact ⟨rotate_cancel v, congrArg (rotateLaw v)⟩

private theorem map_power_rotate (r : ℕ) (w : Circle) (ρ : ProbabilityMeasure Circle) :
    (rotateLaw w ρ).map (fun z => z ^ r) =
      rotateLaw (w ^ r) (ρ.map (fun z => z ^ r)) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hp : Measurable (fun z : Circle => z ^ r) := continuous_id.pow r |>.measurable
  simp only [ShiftLimits.ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map]
  have hw : Measurable (fun z : Circle => w * z) := measurable_const.mul measurable_id
  have hw' : Measurable (fun z : Circle => w ^ r * z) := measurable_const.mul measurable_id
  rw [Measure.map_map hp hw, Measure.map_map hw' hp]
  simp only [Function.comp_def, mul_pow]

private theorem stabilizer_lift (r : ℕ+) (ρ : AbstractMaskSpec.MaskNoise) (s : Circle) :
    stabilizer (liftLaw r (rotateLaw s ρ.val)) = {v | v ^ (r : ℕ) = 1} := by
  ext v
  change (rotateLaw v (liftLaw r (rotateLaw s ρ.val)) = liftLaw r (rotateLaw s ρ.val)) ↔ _
  constructor
  · intro he
    have hw := congrArg (fun μ : ProbabilityMeasure Circle => μ.map fun z => z ^ (r : ℕ)) he
    rw [map_power_rotate, ShiftLimits.map_power_liftLaw] at hw
    have hm : v ^ (r : ℕ) ∈ stabilizer (rotateLaw s ρ.val) := hw
    have hs : NoiseSpec.stabilizer ρ.val = {1} := ρ.property
    change v ^ (r : ℕ) ∈ NoiseSpec.stabilizer (rotateLaw s ρ.val) at hm
    have hrot := stabilizer_rotate s ρ.val
    rw [show NoiseSpec.stabilizer (NoiseSpec.rotateLaw s ρ.val) = {1} from hrot.trans hs,
      Set.mem_singleton_iff] at hm
    exact hm
  · intro hv
    exact ShiftLimits.rotate_liftLaw r (rotateLaw s ρ.val) v hv

private theorem rotate_haar (v : Circle) : rotateLaw v circleHaar = circleHaar := by
  apply ProbabilityMeasure.toMeasure_injective
  change (OrdinaryV89.AffineRecords.circleLaw : Measure Circle).map
    (fun z => v * z) = OrdinaryV89.AffineRecords.circleLaw
  unfold OrdinaryV89.AffineRecords.circleLaw
  exact (measurePreserving_mul_left _ v).map_eq

private theorem normalize_scale (M : AbstractMaskSpec.ResidueMask) (h : ℤ) (z : ResidueSpec.ProfiniteInt)
    (hz : 0 < M.radius (ResidueSpec.translate h z)) (μ : ProbabilityMeasure Circle) :
    Measure.map unitPhase ((μ : Measure Circle).map (AbstractMaskSpec.scaleMasked M h z)) = μ := by
  have hm : Measurable (AbstractMaskSpec.scaleMasked M h z) := measurable_scaleMasked M h |>.comp
    (measurable_const.prodMk measurable_id)
  rw [Measure.map_map measurable_unitPhase hm]
  have he : unitPhase ∘ AbstractMaskSpec.scaleMasked M h z = id := funext (unitPhase_scale M h z hz)
  rw [he, Measure.map_id]

private theorem normalized_haar (M : AbstractMaskSpec.ResidueMask) (h : ℤ) (z : ResidueSpec.ProfiniteInt)
    (hz : 0 < M.radius (ResidueSpec.translate h z)) :
    normalized (⟨AbstractMaskSpec.haarMaskSiteKernel M h z, inferInstance⟩ : ProbabilityMeasure ℂ) = circleHaar := by
  apply ProbabilityMeasure.toMeasure_injective
  change (AbstractMaskSpec.haarMaskSiteKernel M h z).map unitPhase = _
  rw [ComplexShiftLimits.haarMaskSiteKernelApply]
  exact normalize_scale M h z hz circleHaar

private theorem normalized_rooted (M : AbstractMaskSpec.ResidueMask) (r : ℕ+) (ρ : AbstractMaskSpec.MaskNoise)
    (h : ℤ) (b : AbstractMaskSpec.MaskBackground) (hz : 0 < M.radius (ResidueSpec.translate h b.1)) :
    normalized (⟨AbstractMaskSpec.maskSiteKernel M r ρ h b, inferInstance⟩ : ProbabilityMeasure ℂ) =
      liftLaw r (rotateLaw (liveSignal M b h) ρ.val) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (AbstractMaskSpec.maskSiteKernel M r ρ h b).map unitPhase = _
  rw [ComplexShiftLimits.maskSiteKernelApply]
  exact normalize_scale M h b.1 hz _

theorem liveSite : LiveSite := by
  intro B M x h hx
  cases B with
  | haar =>
    change 0 < M.radius (ResidueSpec.translate h x.1) at hx
    change stabilizer (normalized ⟨AbstractMaskSpec.haarMaskSiteKernel M h x.1, inferInstance⟩) =
      {v | v ^ (0 : ℕ) = 1} ∧ _
    rw [normalized_haar _ _ _ hx]
    exact ⟨Set.ext fun v => by change (rotateLaw v circleHaar = circleHaar) ↔ _; simp [rotate_haar], by simp [Branch.signal]⟩
  | rooted r ρ k τ =>
    change 0 < M.radius (ResidueSpec.translate h x.2.1.1) at hx
    refine ⟨?_, ?_⟩
    · change stabilizer (normalized ⟨AbstractMaskSpec.maskSiteKernel M r ρ h x.2.1, inferInstance⟩) =
        {v | v ^ (r : ℕ) = 1}
      rw [normalized_rooted _ _ _ _ _ hx, stabilizer_lift]
    · intro s hs
      have he : liveSignal M x.2.1 h = s := by simpa [Branch.signal, Branch.residue, hx] using hs
      change (normalized ⟨AbstractMaskSpec.maskSiteKernel M r ρ h x.2.1, inferInstance⟩).map
        (fun w => w ^ (r : ℕ)) = _
      rw [normalized_rooted _ _ _ _ _ hx, ShiftLimits.map_power_liftLaw, he]
      rfl
  | frozen r ρ k t =>
    change 0 < M.radius (ResidueSpec.translate h x.1.1) at hx
    refine ⟨?_, ?_⟩
    · change stabilizer (normalized ⟨AbstractMaskSpec.maskSiteKernel M r ρ h x.1, inferInstance⟩) =
        {v | v ^ (r : ℕ) = 1}
      rw [normalized_rooted _ _ _ _ _ hx, stabilizer_lift]
    · intro s hs
      have he : liveSignal M x.1 h = s := by simpa [Branch.signal, Branch.residue, hx] using hs
      change (normalized ⟨AbstractMaskSpec.maskSiteKernel M r ρ h x.1, inferInstance⟩).map
        (fun w => w ^ (r : ℕ)) = _
      rw [normalized_rooted _ _ _ _ _ hx, ShiftLimits.map_power_liftLaw, he]
      rfl

theorem fixedRepresentative : FixedRepresentative := by
  have he (v : Circle) : (rotateLaw v pointOne : Measure Circle) = Measure.dirac v := by
    change (Measure.dirac (1 : Circle)).map (fun z => v * z) = _
    have hm : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
    rw [Measure.map_dirac' hm, mul_one]
  have hs (v : Circle) : rotateLaw v pointOne = pointOne ↔ v = 1 := by
    constructor
    · intro hv
      have hh : Measure.dirac v = Measure.dirac (1 : Circle) :=
        (he v).symm.trans (congrArg ProbabilityMeasure.toMeasure hv)
      by_contra hn
      have := congrArg (fun μ : Measure Circle => μ {v}) hh
      simp [Ne.symm hn] at this
    · rintro rfl
      exact rotate_one _
  exact ⟨Set.ext hs, hs⟩

private def rotateBackground (v : Circle) (b : AbstractMaskSpec.MaskBackground) : AbstractMaskSpec.MaskBackground :=
  (b.1, fun h => v * b.2 h)

private theorem measurable_rotateBackground (v : Circle) : Measurable (rotateBackground v) :=
  measurable_fst.prodMk (Measurable.of_eval fun h =>
    measurable_const.mul ((measurable_pi_apply h).comp measurable_snd))

private theorem pathKernel_absorb (M : AbstractMaskSpec.ResidueMask) (r : ℕ+) (ρ : AbstractMaskSpec.MaskNoise)
    (v : Circle) (hv : stabilizer (rotateLaw v ρ.val) = {1}) (b : AbstractMaskSpec.MaskBackground) :
    AbstractMaskSpec.maskPathKernel M r (rotateNoise v ρ hv) (rotateBackground v⁻¹ b) =
      AbstractMaskSpec.maskPathKernel M r ρ b := by
  rw [ComplexShiftLimits.maskPathKernelProduct, ComplexShiftLimits.maskPathKernelProduct]
  congr 1
  funext h
  rw [ComplexShiftLimits.maskSiteKernelApply, ComplexShiftLimits.maskSiteKernelApply]
  change (liftLaw r (rotateLaw (_ * (v⁻¹ * b.2 h)) (rotateLaw v ρ.val)) :
    Measure Circle).map (AbstractMaskSpec.scaleMasked M h b.1) = _
  rw [rotate_mul]
  have he : AbstractMaskSpec.maskPhase M (ResidueSpec.translate h b.1) * (v⁻¹ * b.2 h) * v =
      AbstractMaskSpec.maskPhase M (ResidueSpec.translate h b.1) * b.2 h := by
    calc
      _ = (AbstractMaskSpec.maskPhase M (ResidueSpec.translate h b.1) * b.2 h) * (v⁻¹ * v) := by ac_rfl
      _ = _ := by simp
  change (liftLaw r (rotateLaw (AbstractMaskSpec.maskPhase M (ResidueSpec.translate h b.1) *
    (v⁻¹ * b.2 h) * v) ρ.val) : Measure Circle).map _ = _
  rw [he]

private def rotateLower (k : ℕ) (v : Circle) (a : Fin (k+1) → Circle) :
    Fin (k+1) → Circle :=
  (fun i => if i = 0 then v else 1) * a

private theorem maskedPolynomial_rotateLower (k : ℕ) (t v : Circle)
    (a : Fin (k+1) → Circle) :
    AbstractMaskSpec.maskedPolynomial t (rotateLower k v a) = fun h => v * AbstractMaskSpec.maskedPolynomial t a h := by
  funext h
  unfold AbstractMaskSpec.maskedPolynomial TopCoordinatesSpec.binomialPhase
  have hsplit (g : Fin (k+1) → Circle) :
      (∏ j : Fin (k+2), Fin.snoc g t j ^ TopCoordinatesSpec.signedBinomial h j.val) =
        (∏ j : Fin (k+1), g j ^ TopCoordinatesSpec.signedBinomial h j.castSucc.val) *
          t ^ TopCoordinatesSpec.signedBinomial h (Fin.last (k+1)).val := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hsplit, hsplit]
  have hprod (g : Fin (k+1) → Circle) :
      (∏ j : Fin (k+1), g j ^ TopCoordinatesSpec.signedBinomial h j.castSucc.val) =
        g 0 * ∏ j : Fin k, g j.succ ^ TopCoordinatesSpec.signedBinomial h j.succ.castSucc.val := by
    rw [Fin.prod_univ_succ]
    simp [TopCoordinatesSpec.signedBinomial]
  rw [hprod, hprod]
  simp only [rotateLower, Pi.mul_apply, ite_eq_right (Fin.succ_ne_zero _), one_mul]
  simp only [ite_true]
  ac_rfl

private theorem background_rotateLower (k : ℕ) (t v : Circle) :
    (AbstractMaskSpec.maskBackgroundKernel (k+1) t).map (rotateBackground v) =
      AbstractMaskSpec.maskBackgroundKernel (k+1) t := by
  rw [ComplexShiftLimits.maskBackgroundKernelApply]
  let f (p : ResidueSpec.ProfiniteInt × (Fin (k+1) → Circle)) : AbstractMaskSpec.MaskBackground :=
    (p.1, AbstractMaskSpec.maskedPolynomial t p.2)
  let g := Prod.map (id : ResidueSpec.ProfiniteInt → ResidueSpec.ProfiniteInt) (rotateLower k v)
  have hf : Measurable f := measurable_fst.prodMk
    ((measurable_maskedPolynomial (k+1)).comp (measurable_const.prodMk measurable_snd))
  letI : (circleHaar : Measure Circle).IsMulLeftInvariant := by
    change OrdinaryV89.AffineRecords.circleLaw.IsMulLeftInvariant
    unfold OrdinaryV89.AffineRecords.circleLaw
    infer_instance
  have hg : MeasurePreserving g
      (ResidueSpec.residueHaar.prod (Measure.pi fun _ : Fin (k+1) => (circleHaar : Measure Circle)))
      (ResidueSpec.residueHaar.prod (Measure.pi fun _ : Fin (k+1) => (circleHaar : Measure Circle))) := by
    have hmul : MeasurePreserving (rotateLower k v)
        (Measure.pi fun _ : Fin (k+1) => (circleHaar : Measure Circle))
        (Measure.pi fun _ : Fin (k+1) => (circleHaar : Measure Circle)) :=
      measurePreserving_mul_left _ _
    exact (MeasurePreserving.id ResidueSpec.residueHaar).prod hmul
  change (Measure.map f _).map (rotateBackground v) = Measure.map f _
  rw [Measure.map_map (measurable_rotateBackground v) hf]
  have he : rotateBackground v ∘ f = f ∘ g := by
    funext p
    exact Prod.ext rfl (maskedPolynomial_rotateLower k t v p.2).symm
  rw [he, ← Measure.map_map hf hg.measurable, hg.map_eq]

private theorem background_rotateTop (t v : Circle) :
    (AbstractMaskSpec.maskBackgroundKernel 0 t).map (rotateBackground v) =
      AbstractMaskSpec.maskBackgroundKernel 0 (v * t) := by
  rw [ComplexShiftLimits.maskBackgroundKernelApply]
  try rw [ComplexShiftLimits.maskBackgroundKernelApply]
  have hF : Measurable (fun p : ResidueSpec.ProfiniteInt × (Fin 0 → Circle) =>
      (p.1, AbstractMaskSpec.maskedPolynomial t p.2)) := measurable_fst.prodMk
    ((measurable_maskedPolynomial 0).comp (measurable_const.prodMk measurable_snd))
  rw [Measure.map_map (measurable_rotateBackground v) hF]
  congr 1
  funext p
  change (p.1, fun h => v * AbstractMaskSpec.maskedPolynomial t p.2 h) =
    (p.1, AbstractMaskSpec.maskedPolynomial (v * t) p.2)
  rw [ComplexShiftLimits.maskedPolynomialZero, ComplexShiftLimits.maskedPolynomialZero]

private theorem frozen_absorb (M : AbstractMaskSpec.ResidueMask) (r : ℕ+) (ρ : AbstractMaskSpec.MaskNoise)
    (v : Circle) (hv : stabilizer (rotateLaw v ρ.val) = {1})
    (k : ℕ) (t t' : Circle)
    (hb : (AbstractMaskSpec.maskBackgroundKernel k t).map (rotateBackground v⁻¹) = AbstractMaskSpec.maskBackgroundKernel k t') :
    AbstractMaskSpec.frozenMaskLaw M r (rotateNoise v ρ hv) k t' = AbstractMaskSpec.frozenMaskLaw M r ρ k t := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  change (AbstractMaskSpec.maskPathKernel M r (rotateNoise v ρ hv) ∘ₖ AbstractMaskSpec.maskBackgroundKernel k) t' s =
    (AbstractMaskSpec.maskPathKernel M r ρ ∘ₖ AbstractMaskSpec.maskBackgroundKernel k) t s
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs, ← hb,
    lintegral_map ((AbstractMaskSpec.maskPathKernel M r (rotateNoise v ρ hv)).measurable_coe hs)
      (measurable_rotateBackground v⁻¹)]
  simp_rw [pathKernel_absorb M r ρ v hv]

theorem absorption : Absorption := by
  intro M r ρ v
  have hv : NoiseSpec.stabilizer (NoiseSpec.rotateLaw v ρ.val) = {1} :=
    (stabilizer_rotate v ρ.val).trans ρ.property
  refine ⟨hv, ?_⟩
  intro ρ'
  have hp (k : ℕ) (t : Circle) :
      AbstractMaskSpec.frozenMaskLaw M r ρ' (k+1) t = AbstractMaskSpec.frozenMaskLaw M r ρ (k+1) t :=
    frozen_absorb M r ρ v hv (k+1) t t (background_rotateLower k t v⁻¹)
  have hz (t : Circle) :
      AbstractMaskSpec.frozenMaskLaw M r ρ' 0 (v⁻¹ * t) = AbstractMaskSpec.frozenMaskLaw M r ρ 0 t :=
    frozen_absorb M r ρ v hv 0 t _ (background_rotateTop t v⁻¹)
  refine ⟨hp, ?_, hz, ?_⟩
  · intro k τ
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    rw [ComplexShiftLimits.maskLawMixture _ _ _ _ _ hs,
      ComplexShiftLimits.maskLawMixture _ _ _ _ _ hs]
    simp_rw [hp]
  · apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    rw [ComplexShiftLimits.maskLawMixture _ _ _ _ _ hs,
      ComplexShiftLimits.maskLawMixture _ _ _ _ _ hs]
    have hm : Measurable (fun t => (AbstractMaskSpec.frozenMaskLaw M r ρ' 0 t : Measure (Path ℂ)) s) :=
      (AbstractMaskSpec.frozenMaskKernel M r ρ' 0).measurable_coe hs
    have he := congrArg ProbabilityMeasure.toMeasure (rotate_haar v⁻¹)
    change (circleHaar : Measure Circle).map (fun t => v⁻¹ * t) = _ at he
    have hvmeas : Measurable (fun t : Circle => v⁻¹ * t) := measurable_const.mul measurable_id
    conv_lhs => rw [← he, lintegral_map hm hvmeas]
    simp_rw [hz]

open EntropySpec (observedField IsConditionalLaw finiteKernelProduct)
open scoped ProbabilityTheory

/-- Uniqueness on a completed conditioning field follows by comparing the
composition-products on measurable rectangles for the trimmed measure. -/
private theorem conditional_unique {Ω E : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    (hG : G ≤ @NullMeasurableSpace.instMeasurableSpace Ω m μ)
    {Y : Ω → E} {K L : Ω → ProbabilityMeasure E}
    (hK : @IsConditionalLaw Ω E m _ μ G Y K) (hL : @IsConditionalLaw Ω E m _ μ G Y L) :
    K =ᵐ[μ] L := by
  let κ : @Kernel Ω E G _ := ⟨fun x => K x, measurable_subtype_coe.comp hK.1⟩
  let η : @Kernel Ω E G _ := ⟨fun x => L x, measurable_subtype_coe.comp hL.1⟩
  let μ₀ : @Measure Ω G := μ.completion.trim hG
  have hmass : μ₀ Set.univ = 1 :=
    (trim_measurableSet_eq hG (@MeasurableSet.univ _ G)).trans (measure_univ (μ := μ))
  letI : IsFiniteMeasure μ₀ := ⟨hmass ▸ ENNReal.one_lt_top⟩
  letI : IsMarkovKernel κ := ⟨fun x => (K x).property⟩
  letI : IsMarkovKernel η := ⟨fun x => (L x).property⟩
  have he : μ₀ ⊗ₘ κ = μ₀ ⊗ₘ η := by
    apply Measure.ext_prod
    intro t s ht hs
    rw [Measure.compProd_apply_prod ht hs, Measure.compProd_apply_prod ht hs]
    change (∫⁻ x in t, (K x : Measure E) s ∂μ₀) = ∫⁻ x in t, (L x : Measure E) s ∂μ₀
    have hfK : Measurable[G] (fun x => (K x : Measure E) s) :=
      (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hK.1)
    have hfL : Measurable[G] (fun x => (L x : Measure E) s) :=
      (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hL.1)
    have ht₀ : @MeasurableSet Ω (@NullMeasurableSpace.instMeasurableSpace Ω m μ) t := hG t ht
    erw [← lintegral_indicator ht, ← lintegral_indicator ht]
    erw [lintegral_trim hG (hfK.indicator ht), lintegral_trim hG (hfL.indicator ht)]
    erw [lintegral_indicator ht₀, lintegral_indicator ht₀]
    exact (hK.2 s hs t ht).trans (hL.2 s hs t ht).symm
  have hak : κ =ᵐ[μ₀] η := Kernel.ae_eq_of_compProd_eq (μ := μ₀) he
  exact (ae_of_ae_trim (μ := μ.completion) hG hak).mono fun _ h => Subtype.ext h

private theorem canonical_conditional {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Path ℂ) (hX : Measurable X)
    (ν : ProcessLaw ℂ) (hν : μ.map X = ν) (h : ℤ) :
    IsConditionalLaw μ (observedField μ X ({h}ᶜ : Set ℤ)) (fun x => X x h)
      (fun x => observedKernel ν (X x) h) := by
  let F (y : Path ℂ) (i : ({h}ᶜ : Set ℤ)) := y i
  let V := F ∘ X
  have hF : Measurable F := Measurable.of_eval fun i => measurable_pi_apply i.val
  let κ := condDistrib (fun y : Path ℂ => y h) F (ν : Measure (Path ℂ))
  have hκ : Measurable (fun v => (⟨κ v, inferInstance⟩ : ProbabilityMeasure ℂ)) :=
    (Kernel.measurable κ).subtype_mk
  change IsConditionalLaw μ (EntropySpec.completedField μ (MeasurableSpace.comap V inferInstance))
    (fun x => X x h) (fun x => (⟨κ (V x), inferInstance⟩ : ProbabilityMeasure ℂ))
  refine ⟨hκ.comp ((Measurable.of_comap_le le_rfl : Measurable[MeasurableSpace.comap V inferInstance] V).mono
    le_eventuallyMeasurableSpace le_rfl), ?_⟩
  intro s hs t ht
  obtain ⟨_, ⟨a, ha, rfl⟩, hta⟩ := ht
  have hV : Measurable V := hF.comp hX
  have hm : Measurable (fun x => κ (V x) s) := (κ.measurable_coe hs).comp hV
  have hA : MeasurableSet (V ⁻¹' a) := hV ha
  change t =ᵐ[μ.completion] V ⁻¹' a at hta
  rw [Measure.restrict_congr_set hta, measure_congr (ae_eq_set_inter hta EventuallyEq.rfl)]
  have hAc : @MeasurableSet (NullMeasurableSpace Ω μ) _ (V ⁻¹' a) := hA.nullMeasurableSet
  erw [← lintegral_indicator hAc]
  erw [lintegral_completion_eq μ (hm.indicator hA)]
  change (∫⁻ x, (V ⁻¹' a).indicator (fun x => κ (V x) s) x ∂μ) =
    μ (X ⁻¹' (F ⁻¹' a ∩ (fun y : Path ℂ => y h) ⁻¹' s))
  have hind : (V ⁻¹' a).indicator (fun x => κ (V x) s) =
      (F ⁻¹' a).indicator (fun y => κ (F y) s) ∘ X := by
    funext x
    by_cases hx : F (X x) ∈ a <;> simp [V, hx, Function.comp_def]
  have hn : Measurable (fun y => (F ⁻¹' a).indicator (fun z => κ (F z) s) y) :=
    ((κ.measurable_coe hs).comp hF).indicator (hF ha)
  rw [hind]
  change (∫⁻ x, (F ⁻¹' a).indicator (fun y => κ (F y) s) (X x) ∂μ) = _
  rw [← lintegral_map hn hX,
    ← Measure.map_apply hX ((hF ha).inter (measurable_pi_apply h hs)), hν,
    lintegral_indicator (hF ha)]
  exact setLIntegral_preimage_condDistrib hF (measurable_pi_apply h).aemeasurable hs ha

private theorem recoded_kernel {A : Type*} [MeasurableSpace A]
    (μ : ProcessLaw (A × ℂ)) (K : Path (A × ℂ) → Path (ProbabilityMeasure ℂ))
    (ν : ProcessLaw ℂ) (hc : MaskPredictionSpec.Conclusions μ K ν) (h : ℤ) :
    ∀ᵐ x ∂(μ : Measure (Path (A × ℂ))), K x h = observedKernel ν (
      fun i => (x i).2) h := by
  let P : Measure (Path (A × ℂ)) := μ
  let X (x : Path (A × ℂ)) : Path ℂ := fun i => (x i).2
  let J : Finset ℤ := {h}
  let j : J := ⟨h, Finset.mem_singleton_self h⟩
  let G : MeasurableSpace (Path (A × ℂ)) := observedField P X (↑J : Set ℤ)ᶜ
  letI : MeasurableSpace (Path (A × ℂ)) := MeasurableSpace.pi
  have hX : @Measurable (Path (A × ℂ)) (Path ℂ) MeasurableSpace.pi MeasurableSpace.pi X := measurable_obs
  have hν : P.map X = ν := congrArg ProbabilityMeasure.toMeasure hc.1
  have hG : G ≤ @NullMeasurableSpace.instMeasurableSpace _ MeasurableSpace.pi P :=
    fun t ht => by
      obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := ht
      exact ((Measurable.of_eval (fun i : ↥((↑J : Set ℤ)ᶜ) =>
        (measurable_pi_apply i.val).comp hX)) hs).nullMeasurableSet.congr he.symm
  have hF := hc.2.2.2.2.2.1 J
  have he (x : Path (A × ℂ)) :
      (finiteKernelProduct K J x).map (Function.eval j) = K x h := by
    apply ProbabilityMeasure.toMeasure_injective
    exact (measurePreserving_eval (μ := fun i : J => (K x i : Measure ℂ)) j).map_eq
  have hK : IsConditionalLaw P G (fun x => X x h) (fun x => K x h) := by
    refine ⟨?_, ?_⟩
    · rw [← show (fun x => (finiteKernelProduct K J x).map (Function.eval j)) =
          (fun x => K x h) from funext he]
      apply Measurable.subtype_mk
      exact (Measure.measurable_map _ (measurable_pi_apply j)).comp
        (measurable_subtype_coe.comp hF.1)
    · intro s hs t ht
      have H := hF.2 ((Function.eval j) ⁻¹' s) (measurable_pi_apply j hs) t ht
      have hf : Measurable (Function.eval j : (J → ℂ) → ℂ) := measurable_pi_apply j
      have hm (x : Path (A × ℂ)) :
          (finiteKernelProduct K J x : Measure (J → ℂ)) ((Function.eval j) ⁻¹' s) =
            (K x h : Measure ℂ) s := by
        exact (Measure.map_apply hf hs).symm.trans
          (congrArg (fun μ : ProbabilityMeasure ℂ => (μ : Measure ℂ) s) (he x))
      calc
        _ = ∫⁻ x in t, (finiteKernelProduct K J x : Measure (J → ℂ))
            ((Function.eval j) ⁻¹' s) ∂P.completion := lintegral_congr (fun x => (hm x).symm)
        _ = _ := H
  have hL := canonical_conditional P X hX ν hν h
  have hL' : IsConditionalLaw P G (fun x => X x h) (fun x => observedKernel ν (X x) h) := by
    simpa only [G, J, Finset.coe_singleton] using hL
  exact conditional_unique P hG hK hL'

private theorem rootedPath_site (M : AbstractMaskSpec.ResidueMask) (r : ℕ+) (ρ : AbstractMaskSpec.MaskNoise)
    (p : AbstractMaskSpec.MaskBackground × Path ℂ) (h : ℤ) :
    MaskPredictionSpec.rootedK M r ρ (MaskPredictionSpec.rootedPath p) h =
      ⟨AbstractMaskSpec.maskSiteKernel M r ρ h p.1, inferInstance⟩ := by
  have h0 : ResidueSpec.translate 0 p.1.1 = p.1.1 := by simp [ResidueSpec.translate, ResidueSpec.diagonal]
  apply Subtype.ext
  change AbstractMaskSpec.maskSiteKernel M r ρ h (ResidueSpec.translate 0 p.1.1, p.1.2) = _
  rw [h0]

private theorem haarPath_site (M : AbstractMaskSpec.ResidueMask) (p : ResidueSpec.ProfiniteInt × Path ℂ) (h : ℤ) :
    MaskPredictionSpec.haarK M (MaskPredictionSpec.haarPath p) h =
      ⟨AbstractMaskSpec.haarMaskSiteKernel M h p.1, inferInstance⟩ := by
  have h0 : ResidueSpec.translate 0 p.1 = p.1 := by simp [ResidueSpec.translate, ResidueSpec.diagonal]
  apply Subtype.ext
  change AbstractMaskSpec.haarMaskSiteKernel M h (ResidueSpec.translate 0 p.1) = _
  rw [h0]

private theorem recover_kernel (B : Branch) (M : AbstractMaskSpec.ResidueMask) :
    ∀ᵐ x ∂(B.joint M : Measure B.Sample), ∀ h,
      B.site M x h = observedKernel (B.observedLaw M) (B.observe x) h := by
  rw [ae_all_iff]
  intro h
  have hr : Measurable MaskPredictionSpec.rootedPath := pair_measurable measurable_rootedBackground
  have hh : Measurable MaskPredictionSpec.haarPath := pair_measurable measurable_profiniteResiduePath
  cases B with
  | haar =>
    have H := recoded_kernel _ _ _ (MaskPrediction.haar M).1 h
    rw [ProbabilityMeasure.toMeasure_map] at H
    filter_upwards [ae_of_ae_map hh.aemeasurable H] with x hx
    rw [haarPath_site] at hx
    exact hx
  | rooted r ρ k τ =>
    have H := recoded_kernel _ _ _ (MaskPrediction.rooted M r ρ k τ).1 h
    rw [ProbabilityMeasure.toMeasure_map] at H
    filter_upwards [ae_of_ae_map (hr.comp measurable_snd).aemeasurable H] with x hx
    change MaskPredictionSpec.rootedK M r ρ (MaskPredictionSpec.rootedPath x.2) h = _ at hx
    rw [rootedPath_site] at hx
    exact hx
  | frozen r ρ k t =>
    have H := recoded_kernel _ _ _ (MaskPrediction.frozen M r ρ k t).1 h
    let Q : ProbabilityMeasure (AbstractMaskSpec.MaskBackground × Path ℂ) :=
      (.frozen r ρ k t : Branch).joint M
    change ∀ᵐ x ∂(↑(Q.map MaskPredictionSpec.rootedPath) : Measure (Path ((ResidueSpec.ProfiniteInt × Circle) × ℂ))), _ at H
    rw [ProbabilityMeasure.toMeasure_map Q] at H
    filter_upwards [ae_of_ae_map hr.aemeasurable H] with x hx
    rw [rootedPath_site] at hx
    exact hx

private theorem translate_zero (z : ResidueSpec.ProfiniteInt) : ResidueSpec.translate 0 z = z := by
  simp [ResidueSpec.translate, ResidueSpec.diagonal]

private theorem ae_norm_of_product {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (κ : Kernel A (Path ℂ)) [IsMarkovKernel κ]
    (h : ℤ) (R : A → ℝ) (hR : Measurable R)
    (m : Kernel A ℂ) (hm : ∀ a, (κ a).map (Function.eval h) = m a)
    (hs : ∀ a, ∀ᵐ z ∂m a, ‖z‖ = R a) :
    ∀ᵐ p ∂μ ⊗ₘ κ, ‖p.2 h‖ = R p.1 := by
  have hn : Measurable (fun x : ℂ => ‖x‖) := continuous_norm.measurable
  refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun
    (hn.comp ((measurable_pi_apply h).comp measurable_snd)) (hR.comp measurable_fst)) ?_
  exact ae_of_all _ fun a => ae_of_ae_map (measurable_pi_apply h).aemeasurable (hm a ▸ hs a)

private theorem ae_norm_scaled (M : AbstractMaskSpec.ResidueMask) (h : ℤ)
    (z : ResidueSpec.ProfiniteInt) (μ : Measure Circle) :
    ∀ᵐ x ∂μ.map (AbstractMaskSpec.scaleMasked M h z),
      ‖x‖ = (M.radius (ResidueSpec.translate h z) : ℝ) := by
  have hm : Measurable (AbstractMaskSpec.scaleMasked M h z) :=
    (measurable_scaleMasked M h).comp (measurable_const.prodMk measurable_id)
  rw [ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact ae_of_all _ (norm_scale M h z)

private theorem measurable_radius (M : AbstractMaskSpec.ResidueMask) (h : ℤ) :
    Measurable (fun z => (M.radius (ResidueSpec.translate h z) : ℝ)) :=
  measurable_subtype_coe.comp (M.measurable_radius.comp
    (continuous_id.add continuous_const).measurable)

private theorem ae_norm_rooted (M : AbstractMaskSpec.ResidueMask) (r : ℕ+)
    (ρ : AbstractMaskSpec.MaskNoise) (μ : Measure AbstractMaskSpec.MaskBackground) (h : ℤ) :
    ∀ᵐ p ∂μ ⊗ₘ AbstractMaskSpec.maskPathKernel M r ρ,
      ‖p.2 h‖ = (M.radius (ResidueSpec.translate h p.1.1) : ℝ) := by
  refine ae_norm_of_product μ _ h _ ((measurable_radius M h).comp measurable_fst)
    (AbstractMaskSpec.maskSiteKernel M r ρ h) (fun b => ?_) (fun b => ?_)
  · rw [ComplexShiftLimits.maskPathKernelProduct, Measure.infinitePi_map_eval]
  · rw [ComplexShiftLimits.maskSiteKernelApply]
    exact ae_norm_scaled M h b.1 _

private theorem ae_norm_branch (B : Branch) (M : AbstractMaskSpec.ResidueMask) :
    ∀ᵐ x ∂(B.joint M : Measure B.Sample), ∀ h,
      ‖B.observe x h‖ = (M.radius (ResidueSpec.translate h (B.residue x)) : ℝ) := by
  rw [ae_all_iff]
  intro h
  cases B with
  | haar =>
    change ∀ᵐ p ∂ResidueSpec.residueHaar ⊗ₘ AbstractMaskSpec.haarMaskPathKernel M,
      ‖p.2 h‖ = (M.radius (ResidueSpec.translate h p.1) : ℝ)
    refine ae_norm_of_product _ _ h _ (measurable_radius M h)
      (AbstractMaskSpec.haarMaskSiteKernel M h) (fun z => ?_) (fun z => ?_)
    · rw [ComplexShiftLimits.haarMaskPathKernelProduct, Measure.infinitePi_map_eval]
    · rw [ComplexShiftLimits.haarMaskSiteKernelApply]
      exact ae_norm_scaled M h z _
  | rooted r ρ k τ =>
    have he := ((ComplexShiftLimits.maskDisintegration M r ρ k).2.1 τ).2.2.2
    have H := ae_norm_rooted M r ρ
      (AbstractMaskSpec.maskBackgroundKernel k ∘ₘ (τ : Measure Circle)) h
    rw [← he] at H
    exact ae_of_ae_map measurable_snd.aemeasurable H
  | frozen r ρ k t =>
    have H := ae_norm_rooted M r ρ (AbstractMaskSpec.maskBackgroundKernel k t) h
    rw [← ((ComplexShiftLimits.maskDisintegration M r ρ k).1 t).1] at H
    exact H

open private circleLaw_eq_of_moments continuous_character from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry

private theorem measurable_character (a : ℤ) : Measurable (fun z : Circle => (z : ℂ) ^ a) :=
  (continuous_character a).measurable

/-- Fourier moments give a measurable code for the rotation orbit. -/
private theorem rotationCode_embedding (ρ : AbstractMaskSpec.MaskNoise) :
    MeasurableEmbedding (fun (s : Circle) (a : ℤ) => NoiseSpec.fourierMoment (rotateLaw s ρ.val) a) := by
  refine Measurable.measurableEmbedding (Measurable.of_eval fun a => ?_) ?_
  · have e (s : Circle) := NoiseSymmetry.fourierMoment_rotateLaw ρ.val s a
    simp_rw [e]
    exact (measurable_character a).mul measurable_const
  · intro s t he
    exact rotate_injective ρ (circleLaw_eq_of_moments _ _ (congrFun he))

private theorem measurable_powerCode (ν : ProcessLaw ℂ) (h : ℤ) (n : ℕ) :
    Measurable (fun (y : Path ℂ) (a : ℤ) =>
      NoiseSpec.fourierMoment ((normalized (observedKernel ν y h)).map (fun z => z ^ n)) a) := by
  let F (y : Path ℂ) (i : {i : ℤ // i ≠ h}) := y i
  let κ := condDistrib (fun y : Path ℂ => y h) F (ν : Measure (Path ℂ))
  have hF : Measurable F := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hn : Measurable (fun z : Circle => z ^ n) := (continuous_id.pow n).measurable
  have hU : Measurable (fun z => (unitPhase z) ^ n) := hn.comp measurable_unitPhase
  apply Measurable.of_eval
  intro a
  let η := κ.map (fun z => (unitPhase z) ^ n)
  have he (y : Path ℂ) :
      (((normalized (observedKernel ν y h)).map (fun z => z ^ n)) : Measure Circle) = η (F y) := by
    change Measure.map _ (Measure.map unitPhase (κ (F y))) = _
    rw [Measure.map_map hn measurable_unitPhase, Kernel.map_apply κ hU]
    rfl
  change Measurable (fun y => ∫ z : Circle, (z : ℂ) ^ a ∂
    (((normalized (observedKernel ν y h)).map (fun z => z ^ n)) : Measure Circle))
  simp_rw [he]
  exact ((measurable_character a).stronglyMeasurable.integral_kernel (κ := η)).measurable.comp hF

private def readSignal (ρ : AbstractMaskSpec.MaskNoise) (n : ℕ) (ν : ProcessLaw ℂ)
    (y : Path ℂ) (h : ℤ) : Unit ⊕ Circle :=
  if 0 < ‖y h‖ then
    Sum.inr ((rotationCode_embedding ρ).invFun
      (fun a => NoiseSpec.fourierMoment
        ((normalized (observedKernel ν y h)).map (fun z => z ^ n)) a))
  else Sum.inl ()

private theorem measurable_readSignal (ρ : AbstractMaskSpec.MaskNoise) (n : ℕ)
    (ν : ProcessLaw ℂ) : Measurable (fun y h => readSignal ρ n ν y h) := by
  apply Measurable.of_eval
  intro h
  exact (measurable_inr.comp ((rotationCode_embedding ρ).measurable_invFun.comp
    (measurable_powerCode ν h n))).ite
      (measurableSet_lt measurable_const (continuous_norm.measurable.comp (measurable_pi_apply h)))
      measurable_const

private theorem readSignal_correct (B : Branch) (M : AbstractMaskSpec.ResidueMask)
    (ρ : AbstractMaskSpec.MaskNoise) (hρ : B.noise = ρ.val) (x : B.Sample) (h : ℤ)
    (hn : ‖B.observe x h‖ = (M.radius (ResidueSpec.translate h (B.residue x)) : ℝ))
    (hK : B.site M x h = observedKernel (B.observedLaw M) (B.observe x) h)
    (he : B.power ≠ 0) :
    readSignal ρ B.power (B.observedLaw M) (B.observe x) h = B.signal M x h := by
  by_cases hx : 0 < M.radius (ResidueSpec.translate h (B.residue x))
  · have obsPos : 0 < ‖B.observe x h‖ := hn ▸ hx
    have hex : ∃ s, B.signal M x h = Sum.inr s := by
      cases B with
      | haar => exact (he rfl).elim
      | rooted => exact ⟨_, ite_eq_left hx⟩
      | frozen => exact ⟨_, ite_eq_left hx⟩
    obtain ⟨s, hs⟩ := hex
    have e := (liveSite B M x h hx).2 s hs
    rw [readSignal, ite_eq_left obsPos, ← hK, e, hρ, (rotationCode_embedding ρ).leftInverse_invFun s, hs]
  · have obsNonpos : ¬ 0 < ‖B.observe x h‖ := fun hp => hx (show (0 : ℝ) < (M.radius (ResidueSpec.translate h (B.residue x)) : ℝ) from hn ▸ hp)
    rw [readSignal, ite_eq_right obsNonpos, Branch.signal.eq_def, ite_eq_right hx]

theorem recovery : Recovery := by
  intro B M
  have H : ∀ᵐ x ∂(B.joint M : Measure B.Sample), ∀ h,
      ‖B.observe x h‖ = (M.radius (ResidueSpec.translate h (B.residue x)) : ℝ) ∧
      B.site M x h = observedKernel (B.observedLaw M) (B.observe x) h := by
    filter_upwards [ae_norm_branch B M, recover_kernel B M] with x hn hk
    exact fun h => ⟨hn h, hk h⟩
  refine ⟨H, ?_⟩
  cases B with
  | haar =>
    refine ⟨fun _ _ => Sum.inl (), measurable_const, ae_of_all _ fun x h => ?_⟩
    simp [Branch.signal]
  | rooted r ρ k τ =>
    refine ⟨_, measurable_readSignal ρ (r : ℕ) (AbstractMaskSpec.maskLaw M r ρ k τ), ?_⟩
    filter_upwards [H] with x hx
    exact fun h => readSignal_correct _ _ ρ rfl x h (hx h).1 (hx h).2 r.ne_zero
  | frozen r ρ k t =>
    refine ⟨_, measurable_readSignal ρ (r : ℕ) (AbstractMaskSpec.frozenMaskLaw M r ρ k t), ?_⟩
    filter_upwards [H] with x hx
    exact fun h => readSignal_correct _ _ ρ rfl x h (hx h).1 (hx h).2 r.ne_zero

private instance (B : Branch) : StandardBorelSpace B.Sample := by
  cases B <;> infer_instance

private theorem measurable_observe (B : Branch) : Measurable B.observe := by
  cases B with
  | haar => exact measurable_snd
  | rooted => exact measurable_snd.snd
  | frozen => exact measurable_snd

private theorem observe_law (B : Branch) (M : AbstractMaskSpec.ResidueMask) :
    (B.joint M : Measure B.Sample).map B.observe = B.observedLaw M := by
  cases B with
  | haar => exact ComplexShiftLimits.haarMaskJointLaw_observed M
  | rooted r ρ k τ =>
    change (↑(AbstractMaskSpec.maskJointLaw M r ρ k τ) : Measure (Circle × (AbstractMaskSpec.MaskBackground × Path ℂ))).map
      (Prod.snd ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_snd measurable_snd]
    exact ComplexShiftLimits.maskJointLaw_observed M r ρ k τ
  | frozen r ρ k t =>
    exact congrArg (fun κ : Kernel Circle (Path ℂ) => κ t)
      (ComplexShiftLimits.frozenMaskJointKernel_snd M r ρ k)

private theorem branch_stationary (B : Branch) (M : AbstractMaskSpec.ResidueMask) :
    MeasurePreserving B.step (B.joint M : Measure B.Sample) (B.joint M : Measure B.Sample) := by
  cases B with
  | haar => exact (ComplexShiftLimits.haarMaskStationary M).1
  | rooted r ρ k τ => exact (ComplexShiftLimits.maskStationary M r ρ k τ).1
  | frozen r ρ k t => exact (ComplexShiftLimits.frozenMaskStationary M r ρ k t).1

private theorem measurable_residue (B : Branch) : Measurable B.residue := by
  cases B with
  | haar => exact measurable_fst
  | rooted => exact measurable_snd.fst.fst
  | frozen => exact measurable_fst.fst

open private rooted_background_fst from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction

private theorem residue_law (B : Branch) (M : AbstractMaskSpec.ResidueMask) :
    (B.joint M : Measure B.Sample).map B.residue = ResidueSpec.residueHaar := by
  cases B with
  | haar =>
    exact Measure.fst_compProd _ _
  | rooted r ρ k τ =>
    change (↑(AbstractMaskSpec.maskJointLaw M r ρ k τ) : Measure (Circle × (AbstractMaskSpec.MaskBackground × Path ℂ))).map
      ((Prod.fst ∘ Prod.fst) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_fst.comp measurable_fst) measurable_snd]
    change ((↑(AbstractMaskSpec.maskJointLaw M r ρ k τ) : Measure (Circle × (AbstractMaskSpec.MaskBackground × Path ℂ))).snd).map
      (Prod.fst ∘ Prod.fst) = _
    rw [((ComplexShiftLimits.maskDisintegration M r ρ k).2.1 τ).2.2.2,
      ← Measure.map_map measurable_fst measurable_fst]
    change (((AbstractMaskSpec.maskBackgroundKernel k ∘ₘ (τ : Measure Circle)) ⊗ₘ
      AbstractMaskSpec.maskPathKernel M r ρ).fst).fst = _
    rw [Measure.fst_compProd]
    ext s hs
    rw [Measure.fst_apply hs]
    change (AbstractMaskSpec.maskBackgroundKernel k ∘ₘ (τ : Measure Circle)) (Prod.fst ⁻¹' s) = _
    rw [Measure.bind_apply (measurable_fst hs) (AbstractMaskSpec.maskBackgroundKernel k).aemeasurable]
    simp_rw [← Measure.fst_apply hs, rooted_background_fst]
    simp
  | frozen r ρ k t =>
    change (AbstractMaskSpec.frozenMaskJointKernel M r ρ k t).map
       (Prod.fst ∘ Prod.fst) = _
    rw [((ComplexShiftLimits.maskDisintegration M r ρ k).1 t).1, ← Measure.map_map measurable_fst measurable_fst]
    change ((AbstractMaskSpec.maskBackgroundKernel k t ⊗ₘ
      AbstractMaskSpec.maskPathKernel M r ρ).fst).fst = _
    rw [Measure.fst_compProd, rooted_background_fst]

private theorem roots_ncard (n : ℕ) :
    ({w : Circle | w ^ n = 1} : Set Circle).ncard = n := by
  haveI : Nontrivial Circle := ⟨1, -1, fun he => by
    have hh := congrArg (fun z : Circle => (z : ℂ)) he
    norm_num at hh⟩
  haveI : Infinite Circle := PreconnectedSpace.infinite
  cases n with
  | zero => simp
  | succ n =>
    let r : ℕ+ := ⟨n+1, Nat.succ_pos n⟩
    obtain ⟨e, he, hr, _⟩ := NoiseSymmetry.uniformRootFiber r 1
    change Set.range e = {w : Circle | w ^ (n+1) = 1} at hr
    rw [← hr, Set.ncard_range_of_injective he, Nat.card_fin]
    rfl

private theorem live_signal_exists (B : Branch) (M : AbstractMaskSpec.ResidueMask) (x : B.Sample)
    (h : ℤ) (hp : 0 < B.power) (hx : 0 < M.radius (ResidueSpec.translate h (B.residue x))) :
    ∃ s, B.signal M x h = Sum.inr s := by
  cases B with
  | haar => exact (lt_irrefl 0 hp).elim
  | rooted => exact ⟨_, ite_eq_left hx⟩
  | frozen => exact ⟨_, ite_eq_left hx⟩

private theorem signal_blank_of_power (B : Branch) (M : AbstractMaskSpec.ResidueMask)
    (x : B.Sample) (h : ℤ) (hp : B.power = 0) : B.signal M x h = Sum.inl () := by
  cases B with
  | haar => simp [Branch.signal]
  | rooted r => exact (r.ne_zero hp).elim
  | frozen r => exact (r.ne_zero hp).elim

private theorem noise_trivial (B : Branch) (hp : 0 < B.power) :
    NoiseSpec.stabilizer B.noise = {1} := by
  cases B with
  | haar => exact (lt_irrefl 0 hp).elim
  | rooted _ ρ => exact ρ.property
  | frozen _ ρ => exact ρ.property

theorem comparison : Comparison := by
  intro B C M N he μ ν
  let S_inv (y : Path ℂ) : Path ℂ := fun h => y (h-1)
  have hi : Measurable S_inv := Measurable.of_eval fun i => measurable_pi_apply (i-1)
  have hμ : μ.map B.observe = B.observedLaw M := observe_law B M
  have hν : ν.map C.observe = C.observedLaw N := observe_law C N
  have hm : μ.map B.observe = ν.map C.observe := hμ.trans ((congrArg ProbabilityMeasure.toMeasure he).trans hν.symm)
  have hS : MeasurePreserving (shift : Path ℂ → Path ℂ) (μ.map B.observe) (μ.map B.observe) := by
    rw [hμ]
    apply (ShiftLimits.stationary_iff_measurePreserving _).mp
    cases B with
    | haar => exact (ComplexShiftLimits.haarMaskStationary M).2
    | rooted r ρ k τ => exact (ComplexShiftLimits.maskStationary M r ρ k τ).2
    | frozen r ρ k t => exact (ComplexShiftLimits.frozenMaskStationary M r ρ k t).2
  have hiS : S_inv ∘ shift =ᵐ[μ.map B.observe] id := ae_of_all _ (fun x => by
    funext h
    change x (h - 1 + 1) = x h
    rw [sub_add_cancel])
  have hes (D : Branch) (L : AbstractMaskSpec.ResidueMask) :
      D.observe ∘ D.step =ᵐ[(D.joint L : Measure D.Sample)] shift ∘ D.observe := by
    cases D <;> exact EventuallyEq.rfl
  obtain ⟨κ, η, hκ, hη, _, _, hprod, hstat⟩ := StationaryCoupling.stationaryCoupling
    μ ν B.observe C.observe B.step C.step shift S_inv
    (measurable_observe B).aemeasurable (measurable_observe C).aemeasurable hm
    (branch_stationary B M) (branch_stationary C N) hS hi hiS (hes B M) (hes C N)
  refine ⟨κ, η, hκ, hη, hprod, hstat, ?_⟩
  let π := StationaryCoupling.Specs.relativeProduct (μ.map B.observe) κ η
  obtain ⟨hπ, hfst, hsnd, hobs, _⟩ := hprod
  letI : IsProbabilityMeasure π := hπ
  have hB := (recovery B M).1
  have hC := (recovery C N).1
  change ∀ᵐ x ∂μ, _ at hB
  change ∀ᵐ x ∂ν, _ at hC
  rw [← hfst] at hB
  rw [← hsnd] at hC
  have hmatch : ∀ᵐ p ∂π, ∀ h,
      M.radius (ResidueSpec.translate h (B.residue p.1)) =
        N.radius (ResidueSpec.translate h (C.residue p.2)) ∧
      B.site M p.1 h = C.site N p.2 h := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hB,
      ae_of_ae_map measurable_snd.aemeasurable hC, hobs] with p hb hc hw
    intro h
    exact ⟨NNReal.coe_injective ((hb h).1.symm.trans
      ((congrArg (fun x : Path ℂ => ‖x h‖) hw).trans (hc h).1)),
      (hb h).2.trans (by rw [he, hw, ← (hc h).2])⟩
  have hlive : ∃ p : B.Sample × C.Sample,
      0 < M.radius (ResidueSpec.translate 0 (B.residue p.1)) ∧
      ∀ h, M.radius (ResidueSpec.translate h (B.residue p.1)) =
        N.radius (ResidueSpec.translate h (C.residue p.2)) ∧ B.site M p.1 h = C.site N p.2 h := by
    by_contra hn
    have hzero : ∀ᵐ p ∂π, ¬ 0 < M.radius (B.residue p.1) := hmatch.mono fun p hp hl =>
      hn ⟨p, by simpa only [translate_zero] using hl, hp⟩
    have hmr := (measurable_residue B).comp (measurable_fst : Measurable (Prod.fst : B.Sample × C.Sample → _))
    have hmap : π.map (B.residue ∘ Prod.fst) = ResidueSpec.residueHaar := by
      rw [← Measure.map_map (measurable_residue B) measurable_fst, hfst, residue_law]
    have hs : MeasurableSet {z | ¬ 0 < M.radius z} :=
      (measurableSet_lt measurable_const M.measurable_radius).compl
    have hH := (ae_map_iff hmr.aemeasurable hs).mpr hzero
    rw [hmap] at hH
    exact M.live_pos.ne' (by simpa only [ae_iff, not_not] using hH)
  obtain ⟨p, hp, hpair⟩ := hlive
  have hpc : 0 < N.radius (ResidueSpec.translate 0 (C.residue p.2)) := (hpair 0).1 ▸ hp
  have hpower : B.power = C.power := by
    have e := (liveSite B M p.1 0 hp).1.symm.trans
      ((congrArg (fun K => NoiseSpec.stabilizer (normalized K)) (hpair 0).2).trans (liveSite C N p.2 0 hpc).1)
    simpa only [roots_ncard] using congrArg Set.ncard e
  refine ⟨hmatch, hpower, ?_, ?_⟩
  · intro hpos
    obtain ⟨s, hs⟩ := live_signal_exists B M p.1 0 hpos hp
    obtain ⟨t, ht⟩ := live_signal_exists C N p.2 0 (hpower ▸ hpos) hpc
    have e := (liveSite B M p.1 0 hp).2 s hs
    rw [(hpair 0).2, hpower, (liveSite C N p.2 0 hpc).2 t ht] at e
    refine ⟨t⁻¹ * s, ?_⟩
    change C.noise = rotateLaw (t⁻¹ * s) B.noise
    have e' : rotateLaw t C.noise = rotateLaw s B.noise := e
    exact (by simpa only [rotate_mul, inv_mul_cancel, rotate_one] using
      congrArg (rotateLaw t⁻¹) e')
  · intro hnoise
    filter_upwards [hmatch] with q hq
    intro h
    by_cases hx : 0 < M.radius (ResidueSpec.translate h (B.residue q.1))
    · by_cases hpos : 0 < B.power
      · have hy : 0 < N.radius (ResidueSpec.translate h (C.residue q.2)) := (hq h).1 ▸ hx
        obtain ⟨s, hs⟩ := live_signal_exists B M q.1 h hpos hx
        obtain ⟨t, ht⟩ := live_signal_exists C N q.2 h (hpower ▸ hpos) hy
        have e := (liveSite B M q.1 h hx).2 s hs
        rw [(hq h).2, hpower, (liveSite C N q.2 h hy).2 t ht, ← hnoise] at e
        let ρ : AbstractMaskSpec.MaskNoise := ⟨B.noise, noise_trivial B hpos⟩
        rw [hs, ht, rotate_injective ρ e.symm]
      · have hz : B.power = 0 := Nat.eq_zero_of_not_pos hpos
        rw [signal_blank_of_power B M q.1 h hz, signal_blank_of_power C N q.2 h (hpower ▸ hz)]
    · have hy : ¬ 0 < N.radius (ResidueSpec.translate h (C.residue q.2)) := fun hy => hx ((hq h).1.symm ▸ hy)
      rw [Branch.signal.eq_def, ite_eq_right hx, Branch.signal.eq_def, ite_eq_right hy]

end
end ComplexShiftLimits.LiveKernel
