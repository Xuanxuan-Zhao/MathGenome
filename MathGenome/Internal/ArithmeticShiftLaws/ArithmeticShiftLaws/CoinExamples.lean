import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CoinExamples
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueErgodic
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ModelSampling
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelFields
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Set Filter ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open scoped ENNReal unitInterval

namespace ArithmeticShiftLaws.CoinExamples

open CoinExamplesSpec

noncomputable section

open private addEmpty continuous_addEmpty sampledJoint sampledJoint_fst sampledJoint_products
  sampledJoint_snd_apply sampledJoint_unique pathKernel haarProb shiftedK measurable_shiftedK
  tr_zero measurable_tr measurable_pathShift from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueErgodic

private abbrev Z := OrdinaryV89.ProfiniteInt
private abbrev parity : Z → ZMod 2 := OrdinaryV89.ProfiniteInt.residue 2
private abbrev tr := ResidueSpecs.translateValue
private abbrev haar := OrdinaryV89.ProfiniteInt.haar

private def μ : BackgroundSpec.Law PEmpty.{1} :=
  ResidueSpecs.residuePositionLawValue.map addEmpty

private theorem μ_residue : (μ : Measure (BackgroundSpec.Point PEmpty.{1})).map Prod.fst = haar := by
  change ((haar.prod ResidueSpecs.positionMeasureValue).map addEmpty).map Prod.fst = _
  rw [Measure.map_map measurable_fst continuous_addEmpty.measurable]
  change (haar.prod ResidueSpecs.positionMeasureValue).map Prod.fst = haar
  have : IsProbabilityMeasure ResidueSpecs.positionMeasureValue :=
    ⟨by simp [ResidueSpecs.positionMeasureValue]⟩
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private theorem μ_position :
    (μ : Measure (BackgroundSpec.Point PEmpty.{1})).map (fun x => x.2.1) =
      ResidueSpecs.positionMeasureValue := by
  change ((haar.prod ResidueSpecs.positionMeasureValue).map addEmpty).map (fun x => x.2.1) = _
  rw [Measure.map_map measurable_snd.fst continuous_addEmpty.measurable]
  change (haar.prod ResidueSpecs.positionMeasureValue).map Prod.snd = _
  have : IsProbabilityMeasure ResidueSpecs.positionMeasureValue :=
    ⟨by simp [ResidueSpecs.positionMeasureValue]⟩
  rw [Measure.map_snd_prod, measure_univ, one_smul]

private theorem measurable_parity : Measurable parity :=
  (OrdinaryV89.ProfiniteInt.continuous_residue 2).measurable

private theorem parity_translate (i : ℤ) (z : Z) :
    parity (tr i z) = parity z + (i : ZMod 2) := by
  change parity (z + (i : Z)) = _
  exact (map_add (OrdinaryV89.ProfiniteInt.residue 2) z (i : Z)).trans
    (congrArg (parity z + ·) (map_intCast (OrdinaryV89.ProfiniteInt.residue 2) i))

private theorem parity_mass (r : ZMod 2) : haar (parity ⁻¹' {r}) = 1 / 2 := by
  rw [show parity ⁻¹' {r} = {z | parity z = r} from rfl]
  convert OrdinaryV89.ProfiniteInt.haar_residue_mass 2 r using 1
  exact one_div _

private theorem measurable_parityKernel (a b : I) : Measurable (parityKernel a b) :=
  measurable_const.piecewise (measurable_parity (measurableSet_singleton 0)) measurable_const

private theorem full_model {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
    {κ : BackgroundSpec.Site PEmpty.{1} → ProbabilityMeasure E} (hκ : Measurable κ)
    (hK : ∀ i, Measurable (fun z => ModelSpec.siteLaws κ z i)) :
    ModelSpec.isModelJoint μ κ (sampledJoint μ (ModelSpec.siteLaws κ) hK) :=
  ⟨emptyFrequencyBackground, hκ, sampledJoint_fst _ _ _, sampledJoint_products _ _ _⟩

private theorem full_residue_law {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
    {k : Z → ProbabilityMeasure E} {joint : ProbabilityMeasure (Z × Path E)}
    (hj : ModelSpec.isResidueModelJoint k joint)
    (hK : ∀ i, Measurable (fun z =>
      ModelSpec.siteLaws (ModelSpec.residueKernel («I» := PEmpty.{1}) k) z i)) :
    ModelSpec.observationLaw (sampledJoint μ _ hK) = ModelSpec.observationLaw joint := by
  have hm : joint.map Prod.fst = haarProb := ProbabilityMeasure.toMeasure_injective hj.2.1
  have hc : joint = sampledJoint haarProb (shiftedK k) (measurable_shiftedK hj.1) :=
    (sampledJoint_unique (measurable_shiftedK hj.1) hj.2.2).trans
      (congrArg (fun ν => sampledJoint ν (shiftedK k) (measurable_shiftedK hj.1)) hm)
  rw [hc]
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [sampledJoint_snd_apply _ _ _ hs, sampledJoint_snd_apply _ _ _ hs]
  change _ = ∫⁻ z, pathKernel (shiftedK k) (measurable_shiftedK hj.1) z s ∂haar
  rw [← μ_residue, lintegral_map ((pathKernel _ _).measurable_coe hs) measurable_fst]
  rfl

private theorem coin_mass_true (p : I) : (coin p : Measure Bool) {true} = ENNReal.ofReal p := by
  rw [coin, ProbabilityMeasure.coe_mk,
    bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) (by simp) (by simp)]
  simp [ENNReal.ofReal, unitInterval.toNNReal, Real.toNNReal_of_nonneg p.2.1]
  rfl

private theorem coin_mass_false (p : I) :
    (coin p : Measure Bool) {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [coin, ProbabilityMeasure.coe_mk,
    bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) (by simp)]
  simp [ENNReal.ofReal, unitInterval.toNNReal, unitInterval.coe_symm_eq,
    Real.toNNReal_of_nonneg (sub_nonneg.mpr p.2.2)]
  rfl

private theorem entropy_term (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (if ENNReal.ofReal t = 0 then ⊤ else ENNReal.ofReal (-Real.logb 2 t)) *
      ENNReal.ofReal t = ENNReal.ofReal (Real.negMulLog t / Real.log 2) := by
  by_cases h : t = 0
  · simp [h, Real.negMulLog]
  have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm h)
  rw [ite_eq_right (ne_of_gt (ENNReal.ofReal_pos.mpr hp)), ← ENNReal.ofReal_mul
    (neg_nonneg.mpr (Real.logb_nonpos (by norm_num) ht ht'))]
  congr 1
  rw [Real.logb, Real.negMulLog]
  ring

private theorem binary_nonneg (p : I) :
    0 ≤ ShiftLimits.EntropySpec.binaryEntropy p :=
  div_nonneg (add_nonneg (Real.negMulLog_nonneg p.2.1 p.2.2)
    (Real.negMulLog_nonneg (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]))) (by positivity)

private theorem coin_entropy (p : I) :
    atomicEntropy (coin p) = ENNReal.ofReal (ShiftLimits.EntropySpec.binaryEntropy p) := by
  rw [atomicEntropy, lintegral_fintype, Fintype.sum_bool]
  simp only [pointInformation, coin_mass_true, coin_mass_false,
    ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]
  rw [entropy_term _ p.2.1 p.2.2,
    entropy_term _ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])]
  rw [← ENNReal.ofReal_add
    (div_nonneg (Real.negMulLog_nonneg p.2.1 p.2.2) (by positivity))
    (div_nonneg (Real.negMulLog_nonneg (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]))
      (by positivity)), ShiftLimits.EntropySpec.binaryEntropy, add_div]

private def schedule (a b : I) (r : ZMod 2) (i : ℤ) : ProbabilityMeasure Bool :=
  if r + (i : ZMod 2) = 0 then coin a else coin b

private theorem site_eq_schedule (a b : I) (z : Z) :
    (fun i => parityKernel a b (tr i z)) = schedule a b (parity z) := by
  funext i
  simp only [schedule, parityKernel]
  exact congrArg (fun r : ZMod 2 => if r = 0 then coin a else coin b) (parity_translate i z)

private theorem entropy_schedule (a b : I) :
    (∫⁻ z, atomicEntropy (schedule a b (parity z) 0) ∂haar) =
      ENNReal.ofReal ((ShiftLimits.EntropySpec.binaryEntropy a +
        ShiftLimits.EntropySpec.binaryEntropy b) / 2) := by
  let f (r : ZMod 2) := atomicEntropy (schedule a b r 0)
  change (∫⁻ z, f (parity z) ∂haar) = _
  rw [← lintegral_map (measurable_of_countable f) measurable_parity, lintegral_fintype,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  simp only [Measure.map_apply measurable_parity (measurableSet_singleton _), parity_mass]
  change atomicEntropy (schedule a b 0 0) * (1 / 2) +
    atomicEntropy (schedule a b 1 0) * (1 / 2) = _
  simp only [schedule, Int.cast_zero, add_zero, ite_true, one_ne_zero, ite_false]
  rw [coin_entropy, coin_entropy, ← add_mul, ← ENNReal.ofReal_add (binary_nonneg a) (binary_nonneg b)]
  simp only [div_eq_mul_inv, one_mul]
  rw [ENNReal.ofReal_mul (add_nonneg (binary_nonneg a) (binary_nonneg b)),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num


open private observed_all from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RecoveryBridge

private theorem completed_comap_congr {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} {f g : Ω → A} (h : f =ᵐ[P] g) :
    completedField P (MeasurableSpace.comap f inferInstance) =
      completedField P (MeasurableSpace.comap g inferInstance) := by
  have le_of_ae {u v : Ω → A} (he : u =ᵐ[P] v) :
      completedField P (MeasurableSpace.comap u inferInstance) ≤
        completedField P (MeasurableSpace.comap v inferInstance) := by
    rintro s ⟨_, ⟨t, ht, rfl⟩, hs⟩
    exact ⟨v ⁻¹' t, ⟨t, ht, rfl⟩, hs.trans (he.mono fun x hx => by simp [hx])⟩
  exact le_antisymm (le_of_ae h) (le_of_ae h.symm)

private def decode (a : I) (k : Path (ProbabilityMeasure Bool)) : ZMod 2 :=
  if (k 0 : Measure Bool) {true} = ENNReal.ofReal a then 0 else 1

private theorem measurable_decode (a : I) : Measurable (decode a) :=
  measurable_const.piecewise
    (((Measure.measurable_coe (measurableSet_singleton true)).comp
      (measurable_subtype_coe.comp (measurable_pi_apply (0 : ℤ)))) (measurableSet_singleton _))
    measurable_const

private theorem decode_schedule {a b : I} (hab : a ≠ b) (r : ZMod 2) :
    decode a (schedule a b r) = r := by
  fin_cases r
  · change decode a (schedule a b 0) = 0
    simp [decode, schedule, coin_mass_true]
  · have hne : ENNReal.ofReal (b : ℝ) ≠ ENNReal.ofReal (a : ℝ) :=
      fun h => hab.symm (Subtype.ext (by
        simpa [ENNReal.toReal_ofReal b.2.1, ENNReal.toReal_ofReal a.2.1] using
          congrArg ENNReal.toReal h))
    change decode a (schedule a b 1) = 1
    simp [decode, schedule, coin_mass_true, hne]

private theorem measurableSet_kernel_eq {Ω : Type*} [MeasurableSpace Ω]
    {k l : Ω → Path (ProbabilityMeasure Bool)} (hk : Measurable k) (hl : Measurable l) :
    MeasurableSet {x | k x = l x} := by
  have he : {x | k x = l x} = ⋂ (i : ℤ) (b : Bool),
      {x | (k x i : Measure Bool) {b} = (l x i : Measure Bool) {b}} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i b => by rw [h], fun h => funext fun i =>
      ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton (h i))⟩
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun b => ?_
  let e : Path (ProbabilityMeasure Bool) → ℝ≥0∞ :=
    fun w => (w i : Measure Bool) {b}
  have hm : Measurable e := (Measure.measurable_coe (measurableSet_singleton b)).comp
    (measurable_subtype_coe.comp (measurable_pi_apply i))
  exact measurableSet_eq_fun (hm.comp hk) (hm.comp hl)

private theorem recovered_coin {a b : I} (ν : ProcessLaw Bool)
    {κ : BackgroundSpec.Site PEmpty.{1} → ProbabilityMeasure Bool}
    (hκ : κ = ModelSpec.residueKernel (parityKernel a b))
    (joint : ModelSpec.JointLaw PEmpty.{1} Bool) (hj : ModelSpec.isModelJoint μ κ joint)
    (hν : ModelSpec.observationLaw joint = ν) :
    processEntropy ν =
        ENNReal.ofReal ((ShiftLimits.EntropySpec.binaryEntropy a +
          ShiftLimits.EntropySpec.binaryEntropy b) / 2) ∧
      (a ≠ b → HasOrderTwoPinsker ν) ∧ (a = b → HasTrivialPinsker ν) := by
  subst κ
  let κ := ModelSpec.residueKernel («I» := PEmpty.{1}) (parityKernel a b)
  let F (x : BackgroundSpec.Point PEmpty.{1} × Path Bool) : Path (BackgroundSpec.Site PEmpty.{1} × Bool) :=
    fun i => (BackgroundSpec.expandBackground x.1 i, x.2 i)
  let M := ModelSpec.expandedJointLaw joint
  let P := joint.toMeasure
  let Q := ν.toMeasure
  let K (x : Path (BackgroundSpec.Site PEmpty.{1} × Bool)) (i : ℤ) := κ (x i).1
  let X := (Prod.snd : BackgroundSpec.Point PEmpty.{1} × Path Bool → Path Bool)
  let R (x : BackgroundSpec.Point PEmpty.{1} × Path Bool) := parity x.1.1
  have hF : Measurable F := Measurable.of_eval fun i =>
    (((measurable_pi_apply i).comp measurableExpandBackground).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hFm : MeasurePreserving F P M.toMeasure := ⟨hF, rfl⟩
  have hX : MeasurePreserving X P Q := ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure hν⟩
  obtain ⟨k, he, ho⟩ :=
    KernelFields.observedRecovery M K (ModelSampling.recovery μ κ joint hj)
  rw [(expandedJointMarginals joint).2, hν] at ho
  obtain ⟨hk', _, _, _, hpin, _, _, _, hent⟩ :=
    (show KernelFieldsSpecs.ObservedKernel ν k from ho)
  have hk : Measurable k := Measurable.of_eval fun j => (hk' j).mono
    ((Measurable.of_eval fun i : {i : ℤ | i < j} =>
      measurable_pi_apply (i : ℤ)).comap_le) le_rfl
  have hkv : ∀ᵐ x ∂P, k (X x) = schedule a b (R x) := by
    filter_upwards [hFm.quasiMeasurePreserving.ae he] with x hx
    exact hx.symm.trans (site_eq_schedule a b x.1.1)
  have hres : P.map (fun x : BackgroundSpec.Point PEmpty.{1} × Path Bool => x.1.1) = haar := by
    rw [show (fun x : BackgroundSpec.Point PEmpty.{1} × Path Bool => x.1.1) = Prod.fst ∘ Prod.fst
      from rfl, ← Measure.map_map measurable_fst measurable_fst]
    change (joint.map Prod.fst).toMeasure.map Prod.fst = _
    rw [hj.2.2.1, μ_residue]
  have hRm (r : ZMod 2) : P (R ⁻¹' {r}) = 1 / 2 := by
    change P ((parity ∘ fun x : BackgroundSpec.Point PEmpty.{1} × Path Bool => x.1.1) ⁻¹' {r}) = _
    rw [Set.preimage_comp, ← Measure.map_apply measurable_fst.fst
      (measurable_parity (measurableSet_singleton r)), hres, parity_mass]
  refine ⟨?_, ?_, ?_⟩
  · rw [hent]
    have hf : Measurable (fun x => atomicEntropy (k x 0)) :=
      ComplexShiftLimits.AtomicEntropy.measurableInLaw.comp ((measurable_pi_apply 0).comp hk)
    rw [← hX.lintegral_comp hf]
    rw [lintegral_congr_ae (hkv.mono fun _ hx => congrArg (fun v => atomicEntropy (v 0)) hx)]
    change (∫⁻ x, (fun z => atomicEntropy (schedule a b (parity z) 0)) x.1.1 ∂P) = _
    let g (x : BackgroundSpec.Point PEmpty.{1} × Path Bool) : Z := x.1.1
    let f (z : Z) := atomicEntropy (schedule a b (parity z) 0)
    have hgm : MeasurePreserving g P haar := ⟨measurable_fst.fst, hres⟩
    have hfm : Measurable f := (measurable_of_countable (fun r : ZMod 2 =>
      atomicEntropy (schedule a b r 0))).comp measurable_parity
    exact (hgm.lintegral_comp hfm).trans (entropy_schedule a b)
  · intro hab
    let q := decode a ∘ k
    have hq : Measurable q := (measurable_decode a).comp hk
    have hqR : ∀ᵐ x ∂P, q (X x) = R x :=
      hkv.mono fun _ hx => (congrArg (decode a) hx).trans (decode_schedule hab _)
    have hs : k =ᵐ[Q] schedule a b ∘ q := by
      have hsm : Measurable (schedule a b ∘ q) := (measurable_of_countable _).comp hq
      rw [← hX.map_eq]
      apply (ae_map_iff (μ := P) hX.measurable.aemeasurable (measurableSet_kernel_eq hk hsm)).2
      filter_upwards [hkv, hqR] with x h₁ h₂
      exact h₁.trans (congrArg (schedule a b) h₂.symm)
    refine ⟨q, hq, ?_, ?_, ?_⟩
    · intro r
      change Q (q ⁻¹' {r}) = 1 / 2
      rw [← hX.map_eq, Measure.map_apply hX.measurable (hq (measurableSet_singleton r))]
      exact (measure_congr (hqR.mono fun x hx => by simp [hx])).trans (hRm r)
    · let T (x : BackgroundSpec.Point PEmpty.{1} × Path Bool) :=
        (BackgroundSpec.backgroundShift x.1, shift x.2)
      have hT : MeasurePreserving T P P := by
        refine ⟨?_, congrArg ProbabilityMeasure.toMeasure (ModelSampling.stationarity μ κ joint hj).1⟩
        exact (measurable_fst.fst.add_const _).prodMk
          (measurable_fst.snd.fst.prodMk (measurable_pathShift.comp measurable_fst.snd.snd)) |>.prodMk
            (measurable_pathShift.comp measurable_snd)
      change ∀ᵐ x ∂Q, q (shift x) = q x + 1
      rw [← hX.map_eq]
      apply (ae_map_iff (μ := P) hX.measurable.aemeasurable
        (measurableSet_eq_fun (hq.comp measurable_pathShift) (hq.add_const 1))).2
      filter_upwards [hqR, hT.quasiMeasurePreserving.ae hqR] with x hx hy
      change q (X (T x)) = q (X x) + 1
      rw [hy, hx]
      change parity (tr 1 x.1.1) = parity x.1.1 + 1
      simpa using parity_translate 1 x.1.1
    · have hc : MeasurableSpace.comap (schedule a b ∘ q) inferInstance =
          MeasurableSpace.comap q inferInstance := by
        apply le_antisymm
        · rw [← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_of_countable (schedule a b)).comap_le
        · have hleft : MeasurableSpace.comap q inferInstance =
              MeasurableSpace.comap (decode a ∘ (schedule a b ∘ q)) inferInstance := by
            congr 1
            funext x
            exact (decode_schedule hab (q x)).symm
          rw [hleft, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_decode a).comap_le
      rw [kernelField, observed_all, completed_comap_congr hs, hc] at hpin
      exact hpin
  · rintro rfl
    let L : Path (ProbabilityMeasure Bool) := fun _ => coin a
    have heq : k =ᵐ[Q] fun _ => L := by
      rw [← hX.map_eq]
      apply (ae_map_iff (μ := P) hX.measurable.aemeasurable
        (measurableSet_kernel_eq hk (measurable_const (a := L)))).2
      filter_upwards [hkv] with x hx
      exact hx.trans (funext fun i => by simp [schedule, L])
    rw [kernelField, observed_all, completed_comap_congr heq, MeasurableSpace.comap_const] at hpin
    exact hpin

theorem parityCoinExample : ParityCoinExample := by
  intro a b
  have hk := measurable_parityKernel a b
  refine ⟨residueSamplingExists _ hk, ?_⟩
  intro joint hj
  let κ := ModelSpec.residueKernel («I» := PEmpty.{1}) (parityKernel a b)
  have hK (i : ℤ) : Measurable (fun z => ModelSpec.siteLaws κ z i) :=
    (measurable_shiftedK hk i).comp measurable_fst
  refine ⟨(residueSamplingErgodic.{0, 0} _ ⟨_, joint, hj, rfl⟩).1, ?_⟩
  exact recovered_coin _ rfl _ (full_model (hk.comp measurable_fst) hK) (full_residue_law hj hK)


private def positionKernel (s : BackgroundSpec.Site PEmpty.{1}) : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac s.2.1, inferInstance⟩

private theorem measurable_positionKernel : Measurable positionKernel :=
  (Measure.measurable_dirac.comp measurable_snd.fst).subtype_mk

private def constPath (u : ℝ) : Path ℝ := fun _ => u

private theorem measurable_constPath : Measurable constPath :=
  Measurable.of_eval fun _ => measurable_id

private theorem position_model : ModelSpec.isModelLaw.{0, 0} positionConstantLaw := by
  have hK (i : ℤ) : Measurable (fun z => ModelSpec.siteLaws positionKernel z i) :=
    measurable_positionKernel.comp ((measurable_pi_apply i).comp measurableExpandBackground)
  let joint := sampledJoint μ (ModelSpec.siteLaws positionKernel) hK
  refine ⟨PEmpty.{1}, inferInstance, μ, positionKernel, joint,
    full_model measurable_positionKernel hK, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  change (ModelSpec.observationLaw (sampledJoint μ _ hK) : Measure (Path ℝ)) s = _
  rw [sampledJoint_snd_apply _ _ _ hs]
  have hd (z : BackgroundSpec.Point PEmpty.{1}) :
      pathKernel (ModelSpec.siteLaws positionKernel) hK z = Measure.dirac (constPath z.2.1) := by
    change Measure.infinitePi (fun _ : ℤ => Measure.dirac z.2.1) = _
    exact Measure.infinitePi_dirac _
  simp_rw [hd, Measure.dirac_apply' _ hs]
  let g (z : BackgroundSpec.Point PEmpty.{1}) := z.2.1
  let f := (constPath ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞))
  change (∫⁻ z, f (g z) ∂(μ : Measure (BackgroundSpec.Point PEmpty.{1}))) =
    ResidueSpecs.positionMeasureValue.map constPath s
  have hm := measurable_constPath hs
  have hg : MeasurePreserving g μ.toMeasure ResidueSpecs.positionMeasureValue :=
    ⟨measurable_snd.fst, μ_position⟩
  rw [hg.lintegral_comp (measurable_const.indicator hm : Measurable f)]
  rw [lintegral_indicator hm, lintegral_const, Measure.restrict_apply_univ,
    one_mul, Measure.map_apply measurable_constPath hs]

theorem positionConstantExample : PositionConstantExample := by
  obtain ⟨J, _, μ', κ, joint, hj, hl⟩ := position_model
  refine ⟨position_model, hl ▸ (ModelSampling.stationarity μ' κ joint hj).2.2,
    EntropyRates.constantRateZero _, ?_⟩
  intro he
  let S : Set (Path ℝ) := (fun x => x 0) ⁻¹' Icc 0 (1 / 2)
  have hS : MeasurableSet S := measurable_pi_apply (0 : ℤ) measurableSet_Icc
  have hmap : (positionConstantLaw : Measure (Path ℝ)) =
      ResidueSpecs.positionMeasureValue.map constPath := rfl
  have hmass : (positionConstantLaw : Measure (Path ℝ)) S = 1 / 2 := by
    rw [hmap, Measure.map_apply measurable_constPath hS]
    change (volume.restrict (Icc (0 : ℝ) 1)) (Icc 0 (1 / 2)) = _
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)),
      Real.volume_Icc]
    rw [sub_zero, div_eq_mul_inv, one_mul, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hinv : shift ⁻¹' S =ᵐ[(positionConstantLaw : Measure (Path ℝ))] S := by
    change ∀ᵐ x ∂(positionConstantLaw : Measure (Path ℝ)), (shift x ∈ S) = (x ∈ S)
    have hs : MeasurableSet {x : Path ℝ | (shift x ∈ S) = (x ∈ S)} := by
      have hset : {x : Path ℝ | (shift x ∈ S) = (x ∈ S)} =
          (shift ⁻¹' S ∩ S) ∪ ((shift ⁻¹' S)ᶜ ∩ Sᶜ) := by
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage, eq_iff_iff]
        tauto
      exact hset ▸ ((measurable_pathShift hS).inter hS).union
        ((measurable_pathShift hS).compl.inter hS.compl)
    rw [hmap]
    apply (ae_map_iff measurable_constPath.aemeasurable hs).2
    exact ae_of_all _ fun _ => rfl
  have hz := he.toPreErgodic.prob_eq_zero_or_one hS.nullMeasurableSet hinv
  rw [hmass] at hz
  rcases hz with hz | hz <;> norm_num at hz


end
end ArithmeticShiftLaws.CoinExamples
