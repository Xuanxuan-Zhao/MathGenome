import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralPrediction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskComparison
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CorrectionLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialSeries
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopLaw
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ActualRoots
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiouvilleLift
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace ComplexShiftLimits.GeneralPrediction

open AbstractMaskSpec EntropySpec ErgodicComponents.Specs GeneralPredictionSpec
  MaskAdmissibilitySpec MaskNecessitySpec MaskPredictionSpec PhaseModelSpec PowerCorrectionSpec
  ResidueSpec ShiftSpec
open ShiftLimits.ProcessSpec (circleHaar iid)
open ShiftLimits.LiftingSpec (rootKernel rootProcessKernel rootSection uniformRoots)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

open private atomOfErgodic from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskComparison
open private measurable_translate measurable_scaleMasked measurable_maskedSite sampleKernel
  from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
open private sampleKernel_apply from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AbstractMask
open private infinitePi_split from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ActualRoots
open private letterEntropyBits_dirac from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiouvilleLift

noncomputable section

private theorem measurableUnitPart : Measurable unitPart := by
  let s : Set ℂ := {0}
  have hg : Measurable (fun c : (sᶜ : Set ℂ) => unitPart c.val) := by
    have he : ∀ c : (sᶜ : Set ℂ), c.val ≠ 0 := fun c => c.property
    have hcoe : (fun c : (sᶜ : Set ℂ) => ((unitPart c.val : Circle) : ℂ)) =
        (fun c : (sᶜ : Set ℂ) => c.val / (‖c.val‖ : ℂ)) := by
      funext c
      erw [unitPart, dite_eq_right (he c)]
    intro S hS
    obtain ⟨T, hT, rfl⟩ := hS
    change MeasurableSet ((fun c : (sᶜ : Set ℂ) => ((unitPart c.val : Circle) : ℂ)) ⁻¹' T)
    rw [hcoe]
    exact (measurable_subtype_coe.div (Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.comp measurable_subtype_coe))) hT
  apply measurable_of_measurable_on_compl_singleton 0
  exact hg

private theorem norm_mul_unitPart (c : ℂ) : (‖c‖ : ℂ) * (unitPart c : ℂ) = c := by
  by_cases hc : c = 0
  · simp [hc]
  · have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
    erw [unitPart, dite_eq_right hc]
    change (‖c‖ : ℂ) * (c / (‖c‖ : ℂ)) = c
    field_simp

private theorem translate_zero' (z : ProfiniteInt) : ResidueSpec.translate 0 z = z := by
  simp [ResidueSpec.translate, ResidueSpec.diagonal]

private def radius (d : PowerCorrectionModelData) (z : ProfiniteInt) : ℝ :=
  Real.exp d.drift * ‖residueCorrection d.correction z‖ *
    RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights d.logWeight) z

private theorem measurableRadius (d : PowerCorrectionModelData) : Measurable (radius d) :=
  (measurable_const.mul (continuous_norm.measurable.comp
    (measurableResidueCorrection d.correction))).mul
      (measurableUnmaskedRadius ∅ _)

private theorem radius_nonneg (d : PowerCorrectionModelData) (z : ProfiniteInt) :
    0 ≤ radius d z :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (unmaskedRadiusPos ∅ _ z).le

private theorem radius_pos_iff (d : PowerCorrectionModelData) (z : ProfiniteInt) :
    0 < radius d z ↔ residueCorrection d.correction z ≠ 0 := by
  constructor
  · intro hp hz
    simp [radius, hz] at hp
  · intro hz
    exact mul_pos (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hz)) (unmaskedRadiusPos ∅ _ z)

private theorem liveDensity (d : PowerCorrectionModelData) (hd : IsAdmissiblePowerCorrectionModel d)
    (M : ResidueMask) (hM : HasRadius d M) :
    residueHaar {z | 0 < M.radius z} = ENNReal.ofReal (correctionDensity d.correction) := by
  have hs : {z | 0 < M.radius z} = {z | residueCorrection d.correction z ≠ 0} := by
    ext z
    change (0 < M.radius z) ↔ _
    rw [← NNReal.coe_pos, hM z]
    exact radius_pos_iff d z
  rw [hs]
  have h := ((CorrectionLimit.liveDensity d.bad d.correction hd.2.2.2.1 hd.1).2 0).1
  have h' : residueHaar.real {z | residueCorrection d.correction z ≠ 0} =
      correctionDensity d.correction := by simpa only [translate_zero'] using h
  rw [← h', measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem existsMask (d : PowerCorrectionModelData) (hd : IsAdmissiblePowerCorrectionModel d)
    (D : ProfiniteInt → Circle) (hD : Measurable D) :
    ∃ M : ResidueMask, HasRadius d M ∧ ∀ z hz, M.livePhase ⟨z, hz⟩ = D z := by
  let A : ProfiniteInt → ℝ≥0 := fun z => ⟨radius d z, radius_nonneg d z⟩
  have hs : {z | 0 < A z} = {z | residueCorrection d.correction z ≠ 0} := by
    ext z
    exact NNReal.coe_pos.symm.trans (radius_pos_iff d z)
  obtain ⟨hpos, h⟩ := CorrectionLimit.liveDensity d.bad d.correction hd.2.2.2.1 hd.1
  have h' : residueHaar.real {z | residueCorrection d.correction z ≠ 0} =
      correctionDensity d.correction := by simpa only [translate_zero'] using (h 0).1
  have hA : 0 < residueHaar {z | 0 < A z} := by
    rw [hs]
    have hreal : 0 < residueHaar.real {z | residueCorrection d.correction z ≠ 0} := h'.symm ▸ hpos
    exact (ENNReal.toReal_pos_iff.mp hreal).1
  exact ⟨⟨A, (measurableRadius d).subtype_mk, hA, fun z => D z.val,
    hD.comp measurable_subtype_coe⟩, fun _ => rfl, fun _ _ => rfl⟩

private theorem multiplier_eq (d : PowerCorrectionModelData) (M : ResidueMask)
    (hM : HasRadius d M) (z : ProfiniteInt) :
    PowerCorrectionSpec.correctionMultiplier d.logWeight d.correction d.drift z =
      ((M.radius z : ℝ) : ℂ) * (unitPart (residueCorrection d.correction z) : ℂ) := by
  rw [hM z]
  simp only [Complex.ofReal_mul]
  rw [show (Real.exp d.drift : ℂ) * (‖residueCorrection d.correction z‖ : ℂ) *
      (RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights d.logWeight) z : ℂ) *
        (unitPart (residueCorrection d.correction z) : ℂ) =
      ((‖residueCorrection d.correction z‖ : ℂ) *
        (unitPart (residueCorrection d.correction z) : ℂ)) *
          (Real.exp d.drift : ℂ) *
          (RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights d.logWeight) z : ℂ) by ring,
    norm_mul_unitPart]
  rfl

private theorem measurableFactor (χ : ModelCharacter) (w : Phase) :
    Measurable (localFactor χ w) := by
  have h : Measurable (fun z : ProfiniteInt => ResidueSpec.localFactorPath χ w z 0) :=
    (measurable_pi_apply (0 : ℤ)).comp (measurableLocalFactorPath χ w)
  rwa [show (fun z => ResidueSpec.localFactorPath χ w z 0) = localFactor χ w from
    funext fun z => congrArg (ResidueSpec.localFactor χ w) (translate_zero' z)] at h

private theorem trivialInvariant (ν : Measure (Path ℂ)) (h : Ergodic shift ν) :
    GeneratesInvariant ν shift (fun _ => ()) := by
  refine ⟨measurable_const.eventuallyMeasurable, ?_⟩
  intro A hA
  rcases h.toPreErgodic.ae_empty_or_univ hA.1.nullMeasurableSet hA.2 with he | he
  · exact ⟨∅, MeasurableSet.empty, he⟩
  · exact ⟨Set.univ, MeasurableSet.univ, he⟩

private theorem measurableWord (d : PowerCorrectionModelData) :
    Measurable (fun p : ProfiniteInt × Path Circle => powerCorrectionWord d p.1 p.2) :=
  (Measurable.of_eval fun h => by
    have hz := (measurable_translate h).comp
      (measurable_fst : Measurable (Prod.fst : ProfiniteInt × Path Circle → _))
    exact (((measurableResidueCorrection d.correction).comp hz).mul_const _ |>.mul
      (Complex.continuous_ofReal.measurable.comp ((measurableUnmaskedRadius ∅ _).comp hz))).mul
        (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd)))

private theorem sample_mix {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (κ : Kernel α γ)
    {F : α × β → γ} (hF : Measurable F)
    (hκ : ∀ a, κ a = ν.map (fun b => F (a, b))) :
    κ ∘ₘ μ = (μ.prod ν).map F := by
  ext S hS
  rw [Measure.bind_apply hS κ.aemeasurable, Measure.map_apply hF hS, Measure.prod_apply (hF hS)]
  apply lintegral_congr
  intro a
  rw [hκ, Measure.map_apply (show Measurable (fun b => F (a, b)) from
    hF.comp measurable_prodMk_left) hS]
  rfl

private theorem powerCorrectionLaw_measure (d : PowerCorrectionModelData) :
    (PowerCorrectionSpec.powerCorrectionLaw d : Measure (Path ℂ)) =
      (phaseModelMarkedLaw d.phase : Measure MarkedPhaseSample).map
        (fun p => powerCorrectionWord d p.1 p.2.2) := by
  change Measure.map (fun p : ProfiniteInt × ℝ × Path ℂ => p.2.2)
    ((phaseModelMarkedLaw d.phase : Measure MarkedPhaseSample).map
      (fun p => (p.1, p.2.1, powerCorrectionWord d p.1 p.2.2))) = _
  exact Measure.map_map measurable_snd.snd (measurablePowerCorrectionSample d)

private theorem haarLaw_eq (d : PowerCorrectionModelData) (hd : d.phase = .haar)
    (M : ResidueMask) (hM : HasRadius d M) : powerCorrectionLaw d = haarMaskLaw M := by
  let ν : Measure (Path Circle) := iid circleHaar
  let V : Measure ℝ := PolynomialSpec.unitIntervalUniform
  let F := fun p : ProfiniteInt × Path Circle => powerCorrectionWord d p.1 p.2
  let G := fun p : ProfiniteInt × Path Circle => fun h => scaleMasked M h p.1 (p.2 h)
  have hF : Measurable F := measurableWord d
  have hG : Measurable G := Measurable.of_eval fun h =>
    (measurable_scaleMasked M h).comp (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd))
  apply Subtype.ext
  change (PowerCorrectionSpec.powerCorrectionLaw d : Measure (Path ℂ)) = _
  rw [powerCorrectionLaw_measure, hd]
  change (residueHaar.prod (V.prod ν)).map
    (F ∘ Prod.map id Prod.snd) = haarMaskPathKernel M ∘ₘ residueHaar
  rw [← Measure.map_map hF (measurable_id.prodMap measurable_snd),
    ← Measure.map_prod_map _ _ measurable_id measurable_snd,
    Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul]
  have hGkernel (z : ProfiniteInt) :
      haarMaskPathKernel M z = ν.map (fun y => G (z, y)) :=
    sampleKernel_apply (iid circleHaar) hG z
  rw [sample_mix residueHaar ν (haarMaskPathKernel M) hG hGkernel]
  ext S hS
  rw [Measure.map_apply hF hS, Measure.map_apply hG hS,
    Measure.prod_apply (hF hS), Measure.prod_apply (hG hS)]
  apply lintegral_congr
  intro z
  let C : Path Circle → Path Circle :=
    fun y h => unitPart (residueCorrection d.correction (translate h z)) * y h
  have hC : Measurable C := Measurable.of_eval fun h => measurable_const.mul (measurable_pi_apply h)
  have hrot : ν.map C = ν := by
    letI : (circleHaar : Measure Circle).IsMulLeftInvariant := by
      change (Measure.haarMeasure _ : Measure Circle).IsMulLeftInvariant
      infer_instance
    change (Measure.infinitePi _).map C = _
    rw [Measure.infinitePi_map_pi _ (f := fun h y =>
      unitPart (residueCorrection d.correction (translate h z)) * y)
      (fun _ => measurable_const.mul measurable_id)]
    simp_rw [map_mul_left_eq_self]
    rfl
  have hFG : (fun y => F (z, y)) = (fun y => G (z, y)) ∘ C := by
    funext y h
    simp only [F, G, PowerCorrectionSpec.powerCorrectionWord, AbstractMaskSpec.scaleMasked, Function.comp_apply, C, Circle.coe_mul]
    rw [multiplier_eq d M hM]
    ring
  change ν ((fun y => F (z, y)) ⁻¹' S) = ν ((fun y => G (z, y)) ⁻¹' S)
  rw [hFG, Set.preimage_comp]
  have hm : Measurable (fun y => G (z, y)) := hG.comp measurable_prodMk_left
  exact (Measure.map_apply (μ := ν) hC (hm hS)).symm.trans
    (congrArg (fun μ : Measure (Path Circle) => μ ((fun y => G (z, y)) ⁻¹' S)) hrot)

private def correctedKernel (d : PowerCorrectionModelData) (r : Positive) :
    Kernel (ProfiniteInt × Path Circle) (Path ℂ) :=
  ((Kernel.deterministic Prod.fst measurable_fst) ×ₖ
      (rootProcessKernel r).comap Prod.snd measurable_snd).map
        (fun p => powerCorrectionWord d p.1 p.2)

private theorem correctedKernel_apply (d : PowerCorrectionModelData) (r : Positive)
    (p : ProfiniteInt × Path Circle) :
    correctedKernel d r p =
      (rootProcessKernel r p.2).map (powerCorrectionWord d p.1) := by
  rw [correctedKernel, Kernel.map_apply _ (measurableWord d), Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map (measurableWord d) measurable_prodMk_left]
  rfl

open private measurableObserved measurableMarkReassoc markedRootProduct
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel

private theorem measurableForgetPosition :
    Measurable (fun x : MarkedPhaseSample => (x.1, x.2.2)) :=
  measurable_fst.prodMk measurableObserved

private theorem forgetLift (d : PowerCorrectionModelData) (r : Positive)
    (μ : ProbabilityMeasure MarkedPhaseSample) :
    Measure.map (fun x : MarkedPhaseSample => powerCorrectionWord d x.1 x.2.2)
      (ProbabilityMeasure.toMeasure (PhaseModelSpec.liftMarkedPhase r μ)) =
    Measure.bind
      (Measure.map (fun x : MarkedPhaseSample => (x.1, x.2.2)) (ProbabilityMeasure.toMeasure μ))
      (fun x : ProfiniteInt × Path Circle => correctedKernel d r x) := by
  let q : MarkedPhaseSample → ProfiniteInt × Path Circle := fun x => (x.1, x.2.2)
  let f : ProfiniteInt × Path Circle → Path ℂ := fun p => powerCorrectionWord d p.1 p.2
  let g := f ∘ q
  have hf : Measurable f := measurableWord d
  have hq : Measurable q := measurableForgetPosition
  have hg : Measurable g := hf.comp hq
  change ((markedRootProduct r).map (fun x => (x.1.1, x.1.2, x.2)) ∘ₘ
    (μ : Measure MarkedPhaseSample)).map g = _
  rw [Measure.map_comp _ _ hg, ← Kernel.map_comp_right _ measurableMarkReassoc hg,
    Measure.bind_map measurableForgetPosition.aemeasurable (correctedKernel d r).aemeasurable]
  apply Measure.bind_congr_right
  exact Filter.Eventually.of_forall fun p => by
    rw [Kernel.map_apply _ (hg.comp measurableMarkReassoc), markedRootProduct,
      Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply]
    let F := g ∘ (fun x : (ProfiniteInt × ℝ) × Path Circle => (x.1.1, x.1.2, x.2))
    have hF : Measurable F := hg.comp measurableMarkReassoc
    let P : Path Circle → (ProfiniteInt × ℝ) × Path Circle := Prod.mk (p.1, p.2.1)
    have hP : Measurable P := measurable_prodMk_left
    change Measure.map F ((Measure.dirac (p.1, p.2.1)).prod (rootProcessKernel r p.2.2)) =
      correctedKernel d r (p.1, p.2.2)
    rw [correctedKernel_apply, Measure.dirac_prod]
    change Measure.map F (Measure.map P (rootProcessKernel r p.2.2)) = _
    rw [Measure.map_map hF hP]
    rfl

private theorem root_rotate (r : Positive) (c g : Circle) :
    (rootKernel r g).map (fun y => c * y) = rootKernel r (c ^ (r : ℕ) * g) := by
  have hm : Measurable (fun y : Circle => c * y) := measurable_const.mul measurable_id
  rw [ShiftLimits.rootKernel_uniform r g (rootSection r g) (ShiftLimits.rootSection_pow r g),
    Measure.map_smul _ hm.aemeasurable, Measure.map_finset_sum hm.aemeasurable,
    ShiftLimits.rootKernel_uniform r _ (c * rootSection r g) (by
      rw [mul_pow, ShiftLimits.rootSection_pow])]
  simp only [Measure.map_dirac' hm, mul_assoc]

private theorem conditionalRooted (d : PowerCorrectionModelData) (M : ResidueMask)
    (r : Positive) (χ : ModelCharacter) (w : Phase)
    (hM : HasRadius d M) (hD : HasSignal d M r χ w)
    (b : MaskBackground) (G : Path Circle) :
    correctedKernel d r (b.1, poweredPhaseWord χ w b.1 b.2 G) =
      (iid (uniformRoots r) : Measure (Path Circle)).map
        (fun ε h => maskedSite M r h b (G h) (ε h)) := by
  rw [correctedKernel_apply, ShiftLimits.rootProcessKernel_eq_infinitePi]
  have h1 (h : ℤ) : Measurable (fun y : Circle =>
      PowerCorrectionSpec.correctionMultiplier d.logWeight d.correction d.drift (translate h b.1) * (y : ℂ)) :=
    measurable_const.mul measurable_subtype_coe
  have h2 (h : ℤ) : Measurable (fun ε : Circle => maskedSite M r h b (G h) ε) :=
    (measurable_maskedSite M r h).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  change (Measure.infinitePi (fun h : ℤ => rootKernel r (poweredPhaseWord χ w b.1 b.2 G h))).map (fun y h =>
    PowerCorrectionSpec.correctionMultiplier d.logWeight d.correction d.drift (translate h b.1) * (y h : ℂ)) =
    (Measure.infinitePi (fun _ : ℤ => (uniformRoots r : Measure Circle))).map _
  rw [Measure.infinitePi_map_pi _ h1, Measure.infinitePi_map_pi _ h2]
  congr 1
  funext h
  let z := translate h b.1
  let c := unitPart (residueCorrection d.correction z)
  let q := poweredPhaseWord χ w b.1 b.2 G h
  let s := scaleMasked M h b.1
  have hs : Measurable s := (measurable_scaleMasked M h).comp measurable_prodMk_left
  have hrot : Measurable (fun y : Circle => c * y) := measurable_const.mul measurable_id
  have hsite : (fun y : Circle =>
      PowerCorrectionSpec.correctionMultiplier d.logWeight d.correction d.drift z * (y : ℂ)) =
      s ∘ (fun y => c * y) := by
    funext y
    rw [multiplier_eq d M hM]
    change ((M.radius z : ℝ) : ℂ) * (c : ℂ) * (y : ℂ) =
      ((M.radius z : ℝ) : ℂ) * ((c * y : Circle) : ℂ)
    rw [Circle.coe_mul, mul_assoc]
  change (rootKernel r q).map _ = (uniformRoots r : Measure Circle).map _
  rw [hsite, ← Measure.map_map hs hrot, root_rotate, ShiftLimits.rootKernel_apply]
  change ((uniformRoots r : Measure Circle).map (fun y => rootSection r (c ^ (r : ℕ) * q) * y)).map s = _
  rw [Measure.map_map hs (show Measurable (fun y : Circle =>
    rootSection r (c ^ (r : ℕ) * q) * y) from measurable_const.mul measurable_id)]
  congr 1
  funext ε
  by_cases hz : 0 < M.radius z
  · have he : c ^ (r : ℕ) * q = maskPhase M z * b.2 h * G h := by
      have hh : AbstractMaskSpec.maskPhase M z = M.livePhase ⟨z, hz⟩ := by
        unfold AbstractMaskSpec.maskPhase
        exact dite_eq_left hz
      change c ^ (r : ℕ) * q = AbstractMaskSpec.maskPhase M z * b.2 h * G h
      rw [hh, hD z hz]
      change c ^ (r : ℕ) * (localFactor χ w z * b.2 h * G h) =
        localFactor χ w z * c ^ (r : ℕ) * b.2 h * G h
      ac_rfl
    change s (rootSection r (c ^ (r : ℕ) * q) * ε) =
      s (rootSection r (maskPhase M z * b.2 h * G h) * ε)
    rw [he]
  · have he : M.radius z = 0 := le_antisymm (le_of_not_gt hz) bot_le
    change ((M.radius z : ℝ) : ℂ) * _ = ((M.radius z : ℝ) : ℂ) * _
    simp [he]

private def poweredBackground (χ : ModelCharacter) (w : Phase)
    (p : MaskBackground × Path Circle) : ProfiniteInt × Path Circle :=
  (p.1.1, poweredPhaseWord χ w p.1.1 p.1.2 p.2)

private theorem measurablePoweredBackground (χ : ModelCharacter) (w : Phase) :
    Measurable (poweredBackground χ w) :=
  measurable_fst.fst.prodMk (Measurable.of_eval fun h =>
    ((((measurableFactor χ w).comp ((measurable_translate h).comp measurable_fst.fst)).mul
      ((measurable_pi_apply h).comp measurable_fst.snd)).mul
        ((measurable_pi_apply h).comp measurable_snd)))

private theorem bindProduct {A B C E : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace E]
    (μ : Measure A) (ν : Measure B) [SFinite ν]
    (Q : A × B → C) (hQ : Measurable Q)
    (K : Kernel C E) (L : Kernel A E)
    (hL : ∀ a, ν.bind (fun b => K (Q (a, b))) = L a) :
    K ∘ₘ (μ.prod ν).map Q = L ∘ₘ μ := by
  rw [Measure.bind_map hQ.aemeasurable K.aemeasurable]
  ext s hs
  have hm : Measurable (fun p => K (Q p)) := K.measurable.comp hQ
  have hmS : Measurable (fun p => K (Q p) s) := (K.measurable_coe hs).comp hQ
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.bind_apply hs L.aemeasurable,
    lintegral_prod _ hmS.aemeasurable]
  apply lintegral_congr
  intro a
  rw [← hL a]
  exact (Measure.bind_apply (m := ν) (f := fun b => K (Q (a, b))) hs
    (hm.comp measurable_prodMk_left).aemeasurable).symm

private theorem mapProductBind {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) [SFinite ν]
    (F : A × B → C) (hF : Measurable F) :
    (μ.prod ν).map F = μ.bind (fun a => ν.map (fun b => F (a, b))) := by
  have h := (Measurable.map_prodMk_left (ν := ν) : Measurable fun a : A => ν.map (Prod.mk a))
  rw [Measure.prod_eq_of_sfinite]
  exact (Measure.map_bind (m := μ) h.aemeasurable hF.aemeasurable).trans
    (Measure.bind_congr_right (Filter.Eventually.of_forall (fun a =>
      Measure.map_map hF measurable_prodMk_left)))

private theorem measurableTwoNoisePaths (M : ResidueMask) (r : Positive) (b : MaskBackground) :
    Measurable (fun p : Path Circle × Path Circle =>
      fun h => maskedSite M r h b (p.1 h) (p.2 h)) := by
  apply Measurable.of_eval
  intro h
  let t : Path Circle × Path Circle → MaskBackground × (Circle × Circle) :=
    fun p => (b, (p.1 h, p.2 h))
  have hn : Measurable (fun p : Path Circle × Path Circle => p.1 h) :=
    (measurable_pi_apply h).comp measurable_fst
  have hr : Measurable (fun p : Path Circle × Path Circle => p.2 h) :=
    (measurable_pi_apply h).comp measurable_snd
  have ht : Measurable t := measurable_const.prodMk (hn.prodMk hr)
  change Measurable ((fun p : MaskBackground × (Circle × Circle) =>
    maskedSite M r h p.1 p.2.1 p.2.2) ∘ t)
  exact (measurable_maskedSite M r h).comp ht

private theorem maskPath_sample (M : ResidueMask) (r : Positive) (ρ : MaskNoise)
    (b : MaskBackground) :
    maskPathKernel M r ρ b =
      ((iid ρ.val : Measure (Path Circle)).prod
        (iid (uniformRoots r) : Measure (Path Circle))).map
          (fun p h => maskedSite M r h b (p.1 h) (p.2 h)) := by
  let E : Path (Circle × Circle) → Path Circle × Path Circle :=
    fun p => (fun i => (p i).1, fun i => (p i).2)
  let H : Path Circle × Path Circle → Path ℂ :=
    fun p h => maskedSite M r h b (p.1 h) (p.2 h)
  have hfst : Measurable (fun p : Path (Circle × Circle) => fun i => (p i).1) :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  have hsnd : Measurable (fun p : Path (Circle × Circle) => fun i => (p i).2) :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  have hE : Measurable E := hfst.prodMk hsnd
  have hH : Measurable H := measurableTwoNoisePaths M r b
  have hsplit : (iid (maskInnovation r ρ) : Measure (Path (Circle × Circle))).map E =
      (iid ρ.val : Measure (Path Circle)).prod (iid (uniformRoots r) : Measure (Path Circle)) :=
    infinitePi_split (fun _ : ℤ => (ρ.val : Measure Circle))
      (fun _ => (uniformRoots r : Measure Circle))
  change maskPathKernel M r ρ b = Measure.map H
    ((iid ρ.val : Measure (Path Circle)).prod (iid (uniformRoots r) : Measure (Path Circle)))
  rw [← hsplit, Measure.map_map hH hE]
  have hh : Measurable (fun p : MaskBackground × Path (Circle × Circle) =>
      fun h => maskedSite M r h p.1 (p.2 h).1 (p.2 h).2) :=
    Measurable.of_eval fun h => (measurable_maskedSite M r h).comp
      ((measurable_fst : Measurable (Prod.fst : MaskBackground × Path (Circle × Circle) → _)).prodMk
        ((measurable_pi_apply h).comp measurable_snd))
  exact sampleKernel_apply (iid (maskInnovation r ρ)) hh b

private theorem maskPath_mix (d : PowerCorrectionModelData) (M : ResidueMask)
    (r : Positive) (χ : ModelCharacter) (w : Phase) (ρ : MaskNoise)
    (hM : HasRadius d M) (hD : HasSignal d M r χ w)
    (μ : Measure MaskBackground) :
    (correctedKernel d r) ∘ₘ
      ((μ.prod (iid ρ.val : Measure (Path Circle))).map (poweredBackground χ w)) =
        maskPathKernel M r ρ ∘ₘ μ := by
  let ν : Measure (Path Circle) := iid ρ.val
  let ε : Measure (Path Circle) := iid (uniformRoots r)
  apply bindProduct μ ν (poweredBackground χ w) (measurablePoweredBackground χ w)
    (correctedKernel d r) (maskPathKernel M r ρ)
  intro b
  let H : Path Circle × Path Circle → Path ℂ :=
    fun p h => maskedSite M r h b (p.1 h) (p.2 h)
  have hH : Measurable H := measurableTwoNoisePaths M r b
  rw [maskPath_sample]
  change ν.bind _ = (ν.prod ε).map H
  rw [mapProductBind ν ε H hH]
  exact Measure.bind_congr_right (Filter.Eventually.of_forall
    (fun G => conditionalRooted d M r χ w hM hD b G))

private theorem swapFirstTwo {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (κ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite κ] :
    (μ.prod (ν.prod κ)).map (fun p => (p.2.1, p.1, p.2.2)) = ν.prod (μ.prod κ) := by
  let e : (A × B) × C ≃ᵐ A × B × C := MeasurableEquiv.prodAssoc
  let e' : (B × A) × C ≃ᵐ B × A × C := MeasurableEquiv.prodAssoc
  let f := Prod.map (Prod.swap : A × B → B × A) (id : C → C)
  have hf : Measurable f := measurable_swap.prodMap measurable_id
  change (μ.prod (ν.prod κ)).map ((e' ∘ f) ∘ e.symm) = _
  rw [← Measure.prodAssoc_prod, ← Measure.map_map (e'.measurable.comp hf) e.symm.measurable,
    Measure.map_map e.symm.measurable e.measurable, MeasurableEquiv.symm_comp_self,
    Measure.map_id, ← Measure.map_map e'.measurable hf, ← Measure.map_prod_map _ _ measurable_swap
      measurable_id, Measure.prod_swap, Measure.map_id, Measure.prodAssoc_prod]

private theorem maskBackground_mix (k : ℕ) (τ : ProbabilityMeasure Circle) :
    maskBackgroundKernel k ∘ₘ (τ : Measure Circle) =
      residueHaar.prod (((τ : Measure Circle).prod (Measure.pi fun _ : Fin k =>
        (circleHaar : Measure Circle))).map
        (fun p => maskedPolynomial p.1 p.2)) := by
  let L : Measure (Fin k → Circle) := Measure.pi fun _ => (circleHaar : Measure Circle)
  let F := fun p : Circle × ProfiniteInt × (Fin k → Circle) =>
    (p.2.1, maskedPolynomial p.1 p.2.2)
  have hP := AbstractMaskSpec.measurable_maskedPolynomial k
  have hF : Measurable F := measurable_snd.fst.prodMk (hP.comp
    (measurable_fst.prodMk measurable_snd.snd))
  rw [sample_mix _ (residueHaar.prod L) _ hF (maskBackgroundKernelApply k)]
  have hprod := Measure.map_prod_map residueHaar ((τ : Measure Circle).prod L) measurable_id hP
  rw [Measure.map_id] at hprod
  rw [hprod, ← swapFirstTwo (τ : Measure Circle)
    residueHaar L, Measure.map_map (measurable_id.prodMap hP)
      (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))]
  rfl

private theorem forgetInnerMark {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) [SFinite μ] (ν : Measure (B × C)) [SFinite ν] (ξ : Measure D) [SFinite ξ] :
    (μ.prod (ν.prod ξ)).map (fun p => ((p.1, p.2.1.2), p.2.2)) =
      (μ.prod (ν.map Prod.snd)).prod ξ := by
  let e : (A × B × C) × D ≃ᵐ A × (B × C) × D := MeasurableEquiv.prodAssoc
  have h : Measurable (fun p : A × (B × C) × D => ((p.1, p.2.1.2), p.2.2)) :=
    (measurable_fst.prodMk measurable_snd.fst.snd).prodMk measurable_snd.snd
  rw [← Measure.prodAssoc_prod, Measure.map_map h e.measurable]
  change (((μ.prod ν).prod ξ).map (Prod.map (Prod.map id Prod.snd) id)) = _
  rw [← Measure.map_prod_map _ _ (measurable_id.prodMap measurable_snd) measurable_id,
    ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, Measure.map_id]

private theorem rootedLaw_eq (d : PowerCorrectionModelData) (r : Positive) (χ : ModelCharacter)
    (w : Phase) (μ : ProbabilityMeasure (ℝ × Path Circle)) (M : ResidueMask) (ρ : MaskNoise)
    (k : ℕ) (τ : ProbabilityMeasure Circle)
    (hM : HasRadius d M) (hD : HasSignal d M r χ w)
    (hphase : phaseModelMarkedLaw d.phase = liftMarkedPhase r (poweredPhaseMarkedLaw χ w μ ρ.val))
    (hpoly : (μ : Measure (ℝ × Path Circle)).map Prod.snd =
      ((τ : Measure Circle).prod (Measure.pi fun _ : Fin k => (circleHaar : Measure Circle))).map
        (fun p => maskedPolynomial p.1 p.2)) :
    powerCorrectionLaw d = maskLaw M r ρ k τ := by
  apply Subtype.ext
  change (PowerCorrectionSpec.powerCorrectionLaw d : Measure (Path ℂ)) = _
  rw [powerCorrectionLaw_measure, hphase]
  rw [forgetLift]
  let ν : Measure (ℝ × Path Circle) := μ
  have hν : IsFiniteMeasure ν :=
    ⟨μ.property.measure_univ.symm ▸ ENNReal.one_lt_top⟩
  letI : SigmaFinite ν := @IsFiniteMeasure.toSigmaFinite _ _ ν hν
  letI : SFinite ν := inferInstance
  let A : Measure (ProfiniteInt × ((ℝ × Path Circle) × Path Circle)) :=
    residueHaar.prod (ν.prod (iid ρ.val : Measure (Path Circle)))
  have hp := measurablePoweredPhaseSample χ w
  let q : MarkedPhaseSample → ProfiniteInt × Path Circle := fun x => (x.1, x.2.2)
  have hq : Measurable q := measurableForgetPosition
  let F := fun x : ProfiniteInt × ((ℝ × Path Circle) × Path Circle) =>
    (x.1, x.2.1.1, poweredPhaseWord χ w x.1 x.2.1.2 x.2.2)
  change correctedKernel d r ∘ₘ (A.map F).map q = _
  rw [Measure.map_map hq hp, Measure.bind_map (hq.comp hp).aemeasurable
    (correctedKernel d r).aemeasurable]
  change _ = (maskPathKernel M r ρ ∘ₖ maskBackgroundKernel k) ∘ₘ (τ : Measure Circle)
  rw [← Measure.comp_assoc, maskBackground_mix, ← hpoly, ← maskPath_mix d M r χ w ρ hM hD]
  let B := fun p : ProfiniteInt × ((ℝ × Path Circle) × Path Circle) =>
      ((p.1, p.2.1.2), p.2.2)
  have hB : Measurable B := (measurable_fst.prodMk measurable_snd.fst.snd).prodMk measurable_snd.snd
  have hAB : A.map B =
      (residueHaar.prod (ν.map Prod.snd)).prod (iid ρ.val : Measure (Path Circle)) :=
    forgetInnerMark (A := ProfiniteInt) (B := ℝ) (C := Path Circle) (D := Path Circle)
      residueHaar ν (iid ρ.val : Measure (Path Circle))
  change _ = correctedKernel d r ∘ₘ
    (((residueHaar.prod (ν.map Prod.snd)).prod (iid ρ.val : Measure (Path Circle))).map
      (poweredBackground χ w))
  rw [← hAB]
  have hQ := measurablePoweredBackground χ w
  rw [Measure.map_map hQ hB, Measure.bind_map ((hQ.comp hB).aemeasurable)
    (correctedKernel d r).aemeasurable]
  rfl

open private measurable_modelCoordinates measurable_sampleTop
  map_prod_keep_base top_seed_law from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopLaw

private theorem topLaw_eq (m : TopLawSpec.PhaseModel) :
    (((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod (circleHaar : Measure Circle)).map
      (fun p => m.sampleTop p.1 p.2)) = (classifiedTop m : Measure Circle) := by
  cases m with
  | fixed t η =>
    let f := fun u : ℝ => η * Circle.exp (t * Real.log u)
    have hf : Measurable f := measurable_const.mul
      (Circle.exp.continuous.measurable.comp (measurable_const.mul Real.measurable_log))
    change Measure.map (f ∘ Prod.fst) _ = _
    rw [← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  | moving k β =>
    by_cases hβ : β = 0
    · subst β
      simp [TopLawSpec.PhaseModel.sampleTop, classifiedTop]
    · let f := fun u : ℝ =>
        Circle.exp ((-1 : ℝ) ^ ((k : ℕ) - 1) * (((k : ℕ) - 1).factorial : ℝ) * β / u ^ (k : ℕ))
      have hf : Measurable f := Circle.exp.continuous.measurable.comp
        (measurable_const.div (measurable_id.pow_const _))
      simp only [TopLawSpec.PhaseModel.sampleTop, classifiedTop, hβ, ite_false,
        ProbabilityMeasure.toMeasure_map]
      change Measure.map (f ∘ Prod.fst) _ = _
      rw [← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

private theorem polynomialLaw_eq (m : TopLawSpec.PhaseModel) :
    (((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod m.angleMeasure).map
      (fun p => m.path p.1 p.2)) =
    (((classifiedTop m : Measure Circle).prod m.lowerMeasure).map
      (fun p => maskedPolynomial p.1 p.2)) := by
  let U : Measure ℝ := PolynomialSpec.unitIntervalUniform
  let H : Measure Circle := circleHaar
  let L := m.lowerMeasure
  let F := fun p : ℝ × (Fin m.angleCount → ℝ) => m.coordinates p.1 p.2
  let G := fun p : ℝ × Circle => m.sampleTop p.1 p.2
  let B := fun p : Circle × (Fin m.degree → Circle) => maskedPolynomial p.1 p.2
  have hF : Measurable F := measurable_modelCoordinates m
  have hG : Measurable G := measurable_sampleTop m
  have hB : Measurable B := AbstractMaskSpec.measurable_maskedPolynomial m.degree
  letI : IsProbabilityMeasure m.angleMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin m.angleCount =>
      (PolynomialSpec.uniformAngle : Measure ℝ)))
  letI : IsProbabilityMeasure L :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin m.degree => H))
  have hpath : (fun p : ℝ × (Fin m.angleCount → ℝ) => m.path p.1 p.2) = B ∘ F :=
    funext fun p => (phaseModelDegree m p.1 p.2).1
  rw [hpath, ← Measure.map_map hB hF]
  congr 1
  have h := map_prod_keep_base U m.angleMeasure (H.prod L) F
    (fun p => (G (p.1, p.2.1), p.2.2)) hF
    ((hG.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
    (top_seed_law m)
  have hs := congrArg (Measure.map Prod.snd) h
  have hgkeep : Measurable (fun p : ℝ × (Circle × (Fin m.degree → Circle)) =>
      (p.1, G (p.1, p.2.1), p.2.2)) :=
    measurable_fst.prodMk
      ((hG.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk hF),
    Measure.map_map measurable_snd hgkeep] at hs
  change (U.prod m.angleMeasure).map F =
    (U.prod (H.prod L)).map (Prod.map G id ∘ MeasurableEquiv.prodAssoc.symm) at hs
  rw [← Measure.prodAssoc_prod, ← Measure.map_map (hG.prodMap measurable_id)
    MeasurableEquiv.prodAssoc.symm.measurable, Measure.map_map
      MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id,
    ← Measure.map_prod_map _ _ hG measurable_id, Measure.map_id, topLaw_eq m] at hs
  exact hs

private theorem fixedTopLaw (t : ℝ) (η : Circle) :
    (PolynomialSpec.fixedPhasePositionLaw t η : Measure (ℝ × Path Circle)).map Prod.snd =
      (((classifiedTop (.fixed t η) : Measure Circle).prod
        (Measure.pi fun _ : Fin 0 => (circleHaar : Measure Circle))).map
          (fun p => maskedPolynomial p.1 p.2)) := by
  let m := TopLawSpec.PhaseModel.fixed t η
  have h := polynomialLaw_eq m
  letI : IsProbabilityMeasure m.angleMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin m.angleCount =>
      (PolynomialSpec.uniformAngle : Measure ℝ)))
  rw [show (((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod m.angleMeasure).map
      (fun p => m.path p.1 p.2)) = (PolynomialSpec.fixedPhaseLaw t η : Measure (Path Circle)) by
    change Measure.map (PolynomialSpec.fixedPhasePath t η ∘ Prod.fst) _ = _
    rw [← Measure.map_map (measurable_fixedPhasePath t η) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
    rfl] at h
  have hs := congrArg ProbabilityMeasure.toMeasure (fixedPhasePositionLaw_snd t η)
  rw [ProbabilityMeasure.toMeasure_map] at hs
  exact hs.trans h

private theorem movingTopLaw (k : Positive) (β : ℝ) :
    (PolynomialSpec.polynomialPhasePositionLaw k β : Measure (ℝ × Path Circle)).map Prod.snd =
      (((classifiedTop (.moving k β) : Measure Circle).prod
        (Measure.pi fun _ : Fin (TopLawSpec.PhaseModel.moving k β).degree => (circleHaar : Measure Circle))).map
          (fun p => maskedPolynomial p.1 p.2)) := by
  have hs := congrArg ProbabilityMeasure.toMeasure (polynomialPhasePositionLaw_snd k β)
  rw [ProbabilityMeasure.toMeasure_map] at hs
  exact hs.trans (polynomialLaw_eq (.moving k β))

private theorem rootedPrediction (d : PowerCorrectionModelData)
    (hd : IsAdmissiblePowerCorrectionModel d) (r : Positive) (χ : ModelCharacter) (w : Phase)
    (u : TopLawSpec.PhaseModel) (ρ : MaskNoise)
    (μ : ProbabilityMeasure (ℝ × Path Circle))
    (hρ : ClassifiedNoise u ρ)
    (hphase : phaseModelMarkedLaw d.phase = liftMarkedPhase r (poweredPhaseMarkedLaw χ w μ ρ.val))
    (hpoly : (μ : Measure (ℝ × Path Circle)).map Prod.snd =
      ((classifiedTop u : Measure Circle).prod u.lowerMeasure).map
        (fun p => maskedPolynomial p.1 p.2)) :
    RootedConclusions d r χ w u ρ.val := by
  let D := fun z => localFactor χ w z * unitPart (residueCorrection d.correction z) ^ (r : ℕ)
  have hD : Measurable D := (measurableFactor χ w).mul
    ((measurableUnitPart.comp (measurableResidueCorrection _)).pow_const _)
  obtain ⟨M, hM, hsig⟩ := existsMask d hd D hD
  have hsig' : HasSignal d M r χ w := hsig
  have heq := rootedLaw_eq d r χ w μ M ρ u.degree (classifiedTop u) hM hsig' hphase hpoly
  refine ⟨M, ρ, rfl, hM, hsig', ?_⟩
  dsimp only
  change PowerCorrectionSpec.powerCorrectionLaw d = _ at heq
  rw [heq]
  have hpred := MaskPrediction.rooted M r ρ u.degree (classifiedTop u)
  refine ⟨hpred.1, ?_, MaskComparison.dichotomy.2.1 M r ρ u hρ, ?_,
    MaskComparison.rootedInvariant M r ρ u hρ⟩
  · rw [hpred.2.1, rootedEntropy, liveDensity d hd M hM]
  · intro V _ _ v κ _ hv hκ
    exact MaskComparison.dichotomy.2.2 _ (Or.inr ⟨M, r, ρ, u, hρ, rfl⟩) v κ hv hκ

private theorem haarPrediction (d : PowerCorrectionModelData)
    (hd : IsAdmissiblePowerCorrectionModel d) (hp : d.phase = .haar) :
    HaarConclusions d := by
  obtain ⟨M, hM, _⟩ := existsMask d hd (fun _ => 1) measurable_const
  have heq := haarLaw_eq d hp M hM
  have he := MaskComparison.dichotomy.1 M
  have h := MaskPrediction.haar M
  refine ⟨M, hM, ?_⟩
  change PowerCorrectionSpec.powerCorrectionLaw d = _ at heq
  rw [heq]
  refine ⟨h.1, h.2, he, trivialInvariant _ he, ?_⟩
  intro V _ _ v κ _ hv hκ
  exact MaskComparison.dichotomy.2.2 _ (Or.inl ⟨M, rfl⟩) v κ hv hκ

theorem prediction : Prediction := by
  intro d hd
  cases hp : d.phase with
  | haar => exact haarPrediction d hd hp
  | fixed r χ w t η =>
    change RootedConclusions d r χ w (.fixed t η) LiveKernelSpec.pointOne
    let ρ : MaskNoise := ⟨LiveKernelSpec.pointOne, LiveKernel.fixedRepresentative.1⟩
    exact rootedPrediction d hd r χ w (.fixed t η) ρ
      (PolynomialSpec.fixedPhasePositionLaw t η) rfl
      (by rw [hp]; rfl) (fixedTopLaw t η)
  | moving r χ w k β ρ =>
    change RootedConclusions d r χ w (.moving k β) ρ
    have hn := hd.2.2.2.2.1
    rw [hp] at hn
    have hstab := hn.2.2
    let noise : MaskNoise := ⟨ρ, hstab⟩
    exact rootedPrediction d hd r χ w (.moving k β) noise
      (PolynomialSpec.polynomialPhasePositionLaw k β) trivial
      (by rw [hp]; rfl) (movingTopLaw k β)

private theorem entropyDirac {E : Type*} [MeasurableSpace E] (x : Path E) :
    processEntropy (⟨Measure.dirac x, inferInstance⟩ : ProcessLaw E) = 0 := by
  change ShiftLimits.EntropySpec.processEntropy (⟨Measure.dirac x, inferInstance⟩ : ProcessLaw E) = 0
  unfold ShiftLimits.EntropySpec.processEntropy
  simp only [ShiftLimits.EntropySpec.entropyRate]
  have h (b : Positive) (Q : E → Fin (b : ℕ)) (hQ : Measurable Q) (m : Positive) :
      ShiftLimits.EntropySpec.letterEntropyBits
        ((Measure.dirac x).map (ShiftLimits.EntropySpec.symbolCoding Q))
        (ShiftLimits.ProcessSpec.word (m : ℕ)) = 0 := by
    rw [Measure.map_dirac' (ShiftLimits.measurable_symbolCoding hQ)]
    exact letterEntropyBits_dirac _ (ShiftLimits.measurable_word _)
  simp only [ENNReal.iSup_eq_zero, Subtype.forall, ProbabilityMeasure.toMeasure_map]
  intro b Q hQ
  simp [h b Q hQ]

private theorem conditionalDirac {A E : Type*} [mA : MeasurableSpace A] [mE : MeasurableSpace E]
    [MeasurableSingletonClass A] (a : A) (Y : A → E) (G : MeasurableSpace A) :
    @IsConditionalLaw A E mA mE (@Measure.dirac A mA a) G Y (fun _ => ⟨Measure.dirac (Y a), inferInstance⟩) := by
  refine ⟨measurable_const, ?_⟩
  intro s hs t ht
  classical
  letI : MeasurableSpace A := mA
  let P := @Measure.dirac A mA a
  let x : @NullMeasurableSpace A mA P := a
  have he : P.completion = Measure.dirac x := by
    ext S hS
    change P S = Measure.dirac x S
    exact (Measure.dirac_apply (a := a) (s := S)).trans
      (Measure.dirac_apply (a := x) (s := S)).symm
  change (∫⁻ _ in t, Measure.dirac (Y a) s ∂P.completion) =
    P.completion (t ∩ Y ⁻¹' s)
  rw [he]
  rw [setLIntegral_dirac (a := x), Measure.dirac_apply (a := x)]
  by_cases hta : a ∈ t <;> by_cases hya : Y a ∈ s <;> simp [x, hta, hya, Measure.dirac_apply' _ hs]


theorem zero : Zero := by
  let z : Path (Unit × ℂ) := fun _ => ((), 0)
  let J : ProcessLaw (Unit × ℂ) := ⟨Measure.dirac z, inferInstance⟩
  let K : Path (Unit × ℂ) → Path (ProbabilityMeasure ℂ) :=
    fun _ _ => ⟨Measure.dirac 0, inferInstance⟩
  change Conclusions J K zeroLaw ∧ processEntropy zeroLaw = 0 ∧
    Ergodic shift (zeroLaw : Measure (Path ℂ)) ∧
    GeneratesInvariant (zeroLaw : Measure (Path ℂ)) shift (fun _ => ()) ∧ AtomDichotomy zeroLaw
  have hE : Ergodic shift (zeroLaw : Measure (Path ℂ)) := LeadingErgodic.zeroErgodic
  have hd {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
      (p : Path E) (f : E → F) (hf : Measurable f) :
      (ProbabilityMeasure.map (⟨Measure.dirac p, inferInstance⟩ : ProcessLaw E) (fun x h => f (x h)) :
        Measure (Path F)) = Measure.dirac (fun h => f (p h)) :=
    Measure.map_dirac' (Measurable.of_eval fun h => hf.comp (measurable_pi_apply h)) p
  have hsnd : ShiftLimits.ProcessSpec.secondProcessMarginal J = zeroLaw :=
    Subtype.ext (hd z Prod.snd measurable_snd)
  have hfst : ShiftLimits.ProcessSpec.firstProcessMarginal J =
      (⟨Measure.dirac (fun _ => ()), inferInstance⟩ : ProcessLaw Unit) :=
    Subtype.ext (hd z Prod.fst measurable_fst)
  have hrec : RecoveryHypotheses J K := by
    refine ⟨?_, hfst.symm ▸ entropyDirac _, measurable_const, ?_, ?_⟩
    · apply Subtype.ext
      exact Measure.map_dirac' ShiftLimits.measurable_shift z
    · exact Eventually.of_forall fun _ => rfl
    · intro I
      have hprod (x : Path (Unit × ℂ)) :
          finiteKernelProduct K I x = (⟨Measure.dirac (fun _ : I => (0 : ℂ)), inferInstance⟩ :
            ProbabilityMeasure (I → ℂ)) := by
        apply Subtype.ext
        change Measure.pi _ = _
        rw [← Measure.infinitePi_eq_pi]
        exact Measure.infinitePi_dirac _
      have hh : finiteKernelProduct K I =
          (fun _ => (⟨Measure.dirac (fun _ : I => (0 : ℂ)), inferInstance⟩ :
            ProbabilityMeasure (I → ℂ))) := funext hprod
      change IsConditionalLaw (Measure.dirac z) _ (fun x (i : I) => (x i).2) (finiteKernelProduct K I)
      rw [hh]
      exact conditionalDirac z (fun x (i : I) => (x i).2) _
  have hp := Recovery.recovery J K hrec
  refine ⟨⟨hsnd, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    hp.2.2.2.2.2.1⟩, entropyDirac _, hE, trivialInvariant _ hE, ?_⟩
  intro V _ _ v κ _ hv hκ
  exact ⟨fun _ => hE, fun _ => atomOfErgodic (zeroLaw : Measure (Path ℂ)) shift hE v κ hv hκ⟩

end
end ComplexShiftLimits.GeneralPrediction
