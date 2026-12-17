import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.IrrationalComponents
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.QuotientRotation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RotationLimit
import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.QuotientRotation
open Function MeasureTheory ProbabilityTheory Set
open ShiftLimits.ProcessSpec
open scoped ENNReal

namespace ArithmeticShiftLaws.IrrationalComponents

open IrrationalComponentsSpec

noncomputable section

private abbrev circleMeasure := BackgroundFourierSpec.uniformCircle
private abbrev positionMeasure := ResidueSpecs.positionMeasureValue
private abbrev limitMeasure := (RotationLimitSpec.law : Measure (Path Circle))

private theorem measurable_increment : Measurable increment :=
  (measurable_pi_apply 1).mul (measurable_pi_apply 0).inv

private theorem measurable_angle : Measurable angle :=
  Circle.exp.continuous.measurable.comp (measurable_const.div measurable_id)

private theorem measurable_rotation : Measurable (fun x : Circle × Circle =>
    rotationPath x.1 x.2) := by
  apply Measurable.of_eval
  intro h
  exact measurable_snd.mul (measurable_fst.pow_const h)

private theorem measurable_rotationPath (a : Circle) : Measurable (rotationPath a) := by
  exact measurable_rotation.comp (measurable_const.prodMk measurable_id)

private theorem measurable_limitPath :
    Measurable (fun x : ℝ × Circle => RotationLimitSpec.path x.1 x.2) := by
  apply Measurable.of_eval
  intro h
  exact measurable_snd.mul (Circle.exp.continuous.measurable.comp
    (measurable_const.div measurable_fst))

private theorem limitPath_eq (u : ℝ) (w : Circle) :
    RotationLimitSpec.path u w = rotationPath (angle u) w := by
  funext h
  simp only [RotationLimitSpec.path, rotationPath, angle, ← Circle.exp_zsmul]
  rw [zsmul_eq_mul]
  congr 2
  ring

private theorem increment_rotation (a w : Circle) :
    increment (rotationPath a w) = a := by
  simp [increment, rotationPath, mul_comm]

private theorem shift_rotation (a w : Circle) :
    shift (rotationPath a w) = rotationPath a (a * w) := by
  funext h
  simp [shift, rotationPath, zpow_add, mul_comm, mul_left_comm, mul_assoc]

private theorem circleMeasure_eq_haar :
    circleMeasure = (circleHaar : Measure Circle) := BackgroundFourier.uniformCircle_eq_haar

local instance : IsProbabilityMeasure circleMeasure := by
  rw [circleMeasure_eq_haar]
  infer_instance

local instance : IsProbabilityMeasure positionMeasure :=
  ⟨by simp [positionMeasure, ResidueSpecs.positionMeasureValue]⟩

private theorem measurable_shiftPath : Measurable (shift : Path Circle → Path Circle) :=
  Measurable.of_eval fun h => measurable_pi_apply (h + 1)

private theorem law_map : limitMeasure =
    (positionMeasure.prod circleMeasure).map (fun x => RotationLimitSpec.path x.1 x.2) :=
  rfl

private theorem rotationLaw_map (a : Circle) :
    (rotationLaw a : Measure (Path Circle)) = circleMeasure.map (rotationPath a) :=
  rfl

private theorem map_increment : limitMeasure.map increment = positionMeasure.map angle := by
  rw [law_map, Measure.map_map measurable_increment measurable_limitPath]
  have he : increment ∘ (fun x : ℝ × Circle => RotationLimitSpec.path x.1 x.2) =
      angle ∘ Prod.fst := by
    funext x
    simp [limitPath_eq, increment_rotation]
  rw [he, ← Measure.map_map measurable_angle measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]

private theorem countable_exp_preimage (a : Circle) :
    (Circle.exp ⁻¹' {a}).Countable := by
  refine (countable_range (fun n : ℤ => Complex.arg (a : ℂ) + n * (2 * Real.pi))).mono ?_
  intro u hu
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp ((show Circle.exp u = a from hu).trans
    (Circle.exp_arg a).symm)
  exact ⟨n, hn.symm⟩

private theorem countable_scaled_angle_preimage (r : ℝ) (hr : r ≠ 0) (a : Circle) :
    {u : ℝ | Circle.exp (r * u⁻¹) = a}.Countable :=
  (countable_exp_preimage a).preimage
    (fun _ _ h => inv_injective (mul_left_cancel₀ hr h))

private theorem measurable_infiniteOrder : MeasurableSet {a : Circle | InfiniteOrder a} := by
  have he : {a : Circle | InfiniteOrder a} =
      ⋂ n : {n : ℕ // 0 < n}, {a : Circle | a ^ n.val ≠ 1} := by
    ext a
    simp [InfiniteOrder]
  rw [he]
  exact MeasurableSet.iInter fun n => (measurableSet_singleton (1 : Circle)).preimage
    (measurable_id.pow_const n.val) |>.compl

private theorem ae_infiniteOrder :
    ∀ᵐ a ∂(limitMeasure.map increment), InfiniteOrder a := by
  rw [map_increment, ae_map_iff measurable_angle.aemeasurable measurable_infiniteOrder]
  have hp (n : ℕ) (hn : 0 < n) : ∀ᵐ u ∂positionMeasure, (angle u) ^ n ≠ 1 := by
    rw [ae_iff]
    push Not
    apply measure_mono_null (μ := positionMeasure) (t := {u : ℝ | Circle.exp ((n : ℝ) * u⁻¹) = 1})
    · intro u hu
      change Circle.exp ((n : ℝ) * u⁻¹) = 1
      rw [← nsmul_eq_mul, Circle.exp_nsmul]
      change Circle.exp (1 / u) ^ n = 1 at hu
      rw [one_div] at hu
      exact hu
    · exact le_antisymm ((Measure.restrict_le_self (μ := volume) (s := Icc 0 1)) _ |>.trans_eq
        ((countable_scaled_angle_preimage n (by exact_mod_cast hn.ne') 1).measure_zero
          (μ := volume))) bot_le
  rw [show (fun u => InfiniteOrder (angle u)) = (fun u =>
      ∀ n : {n : ℕ // 0 < n}, (angle u) ^ n.val ≠ 1) from by
        funext u; exact propext (by simp [InfiniteOrder])]
  exact ae_all_iff.mpr fun n => hp n.val n.prop

theorem incrementLaw_conditional : incrementStatement := by
  refine ⟨?_, map_increment, ?_, ?_⟩
  · change increment ∘ shift =ᵐ[limitMeasure] increment
    rw [law_map]
    apply (ae_map_iff measurable_limitPath.aemeasurable
      (measurableSet_eq_fun (measurable_increment.comp measurable_shiftPath)
        measurable_increment)).mpr
    exact ae_of_all _ fun ⟨u,w⟩ => by simp [limitPath_eq, shift_rotation, increment_rotation]
  · intro a
    rw [map_increment, Measure.map_apply measurable_angle (measurableSet_singleton a)]
    have hz : volume (angle ⁻¹' {a}) = 0 := by
      apply Set.Countable.measure_zero
      change {u : ℝ | Circle.exp (1 / u) = a}.Countable
      simpa only [one_mul, one_div] using countable_scaled_angle_preimage (1 : ℝ) one_ne_zero a
    exact le_antisymm ((Measure.restrict_le_self (μ := volume) (s := Icc 0 1)) _ |>.trans_eq hz)
      bot_le
  · exact (ae_map_iff measurable_increment.aemeasurable measurable_infiniteOrder).mp ae_infiniteOrder

private theorem dense_powers (a : Circle) (ha : InfiniteOrder a) :
    DenseRange (fun n : ℤ => a ^ n) := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let b := e.symm a
  have hb : e b = a := e.apply_symm_apply a
  have he (x : AddCircle (1 : ℝ)) : e x = AddCircle.toCircle x :=
    AddCircle.homeomorphCircle_apply _ _
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have ho : addOrderOf b = 0 := by
    apply addOrderOf_eq_zero_iff'.mpr
    intro n hn h
    apply ha n hn
    rw [← hb, he, ← AddCircle.toCircle_nsmul, h, AddCircle.toCircle_zero]
  have hd := AddCircle.denseRange_zsmul_iff.mpr ho
  convert e.surjective.denseRange.comp hd e.continuous using 1
  funext n
  change a ^ n = e (n • b)
  rw [he, AddCircle.toCircle_zsmul, ← he b, hb]

theorem ergodicRotation_conditional : ergodicRotationStatement := by
  intro a ha
  have hm : MeasurePreserving (rotationPath a) circleMeasure (rotationLaw a : Measure (Path Circle)) :=
    ⟨measurable_rotationPath a, (rotationLaw_map a).symm⟩
  have h : Ergodic (a * ·) circleMeasure := by
    rw [circleMeasure_eq_haar]
    change Ergodic (a * ·) (Measure.haarMeasure _)
    exact ergodic_mul_left_of_denseRange_zpow (dense_powers a ha) _
  exact hm.ergodic_of_ergodic_semiconj h
    measurable_shiftPath
    (fun w => (shift_rotation a w).symm)

private def rotationKernel : Kernel Circle (Path Circle) where
  toFun a := (rotationLaw a : Measure (Path Circle))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [rotationLaw_map]
    have he : (fun a => (Measure.map (rotationPath a) circleMeasure) s) =
        (fun a => circleMeasure (Prod.mk a ⁻¹' ((fun x : Circle × Circle =>
          rotationPath x.1 x.2) ⁻¹' s))) := by
      funext a
      rw [Measure.map_apply (measurable_rotationPath a) hs]
      rfl
    rw [he]
    exact measurable_measure_prodMk_left (hs.preimage measurable_rotation)

private instance : IsMarkovKernel rotationKernel :=
  ⟨fun a => inferInstanceAs (IsProbabilityMeasure (rotationLaw a).toMeasure)⟩

private theorem conditional_rotation :
    condDistrib id increment limitMeasure =ᵐ[limitMeasure.map increment] rotationKernel := by
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_increment measurable_id
  rw [map_increment, law_map,
    Measure.map_map (measurable_increment.prodMk measurable_id) measurable_limitPath]
  have he : (fun x : Path Circle => (increment x, id x)) ∘
      (fun x : ℝ × Circle => RotationLimitSpec.path x.1 x.2) =
      (fun x : Circle × Circle => (x.1, rotationPath x.1 x.2)) ∘ Prod.map angle id := by
    funext x
    simp [limitPath_eq, increment_rotation]
  rw [he, ← Measure.map_map (measurable_fst.prodMk measurable_rotation)
    (measurable_angle.prodMap measurable_id), ← Measure.map_prod_map positionMeasure circleMeasure measurable_angle
    measurable_id, Measure.map_id]
  ext s hs
  rw [Measure.map_apply (measurable_fst.prodMk measurable_rotation) hs,
    Measure.prod_apply (hs.preimage (measurable_fst.prodMk measurable_rotation)),
    Measure.compProd_apply hs]
  congr 1
  funext a
  change circleMeasure _ = (rotationLaw a : Measure (Path Circle)) _
  rw [rotationLaw_map, Measure.map_apply (measurable_rotationPath a)
    (hs.preimage measurable_prodMk_left)]
  rfl

theorem decomposition_conditional : decompositionStatement := by
  filter_upwards [conditional_rotation, ae_infiniteOrder] with a hcond ha
  refine ⟨hcond, ?_, ha, ergodicRotation_conditional a ha⟩
  rw [rotationLaw_map]
  apply (ae_map_iff (measurable_rotationPath a).aemeasurable
    ((measurableSet_singleton a).preimage measurable_increment)).mpr
  exact ae_of_all _ (increment_rotation a)

private theorem rotation_eigenvalue (a : Circle) :
    InvariantDataSpec.isShiftEigenvalue (rotationLaw a) (a : ℂ) := by
  let ν := (rotationLaw a : Measure (Path Circle))
  let f : Path Circle → ℂ := fun x => (x 0 : ℂ)
  have hf : Measurable f := continuous_subtype_val.measurable.comp (measurable_pi_apply 0)
  have hp : MemLp f 2 ν := MemLp.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun x => (Circle.norm_coe (x 0)).le)
  have hfe : (hp.toLp f : Path Circle → ℂ) =ᵐ[ν] f := hp.coeFn_toLp
  refine ⟨hp.toLp f, ?_, ?_⟩
  · intro hz
    have hzero := Lp.eq_zero_iff_ae_eq_zero.mp hz
    have hn : ∀ᵐ x ∂ν, False := by
      filter_upwards [hzero, hfe] with x h₀ h₁
      exact (Circle.coe_ne_zero (x 0)) (h₁.symm.trans h₀)
    have hz : ν = 0 := by simpa using hn
    exact (IsProbabilityMeasure.ne_zero ν) hz
  · have hraw : ∀ᵐ x ∂ν, f (shift x) = (a : ℂ) * f x := by
      rw [show ν = circleMeasure.map (rotationPath a) from rotationLaw_map a]
      have hmeas : MeasurableSet {x : Path Circle | f (shift x) = (a : ℂ) * f x} :=
        measurableSet_eq_fun (hf.comp measurable_shiftPath) (measurable_const.mul hf)
      apply (ae_map_iff (measurable_rotationPath a).aemeasurable hmeas).mpr
      exact ae_of_all _ fun w => by simp [f, shift_rotation, rotationPath]
    have hpres : MeasurePreserving (shift : Path Circle → Path Circle) ν ν := by
      have hleft : MeasurePreserving (a * ·) circleMeasure circleMeasure := by
        rw [circleMeasure_eq_haar]
        change MeasurePreserving _ (Measure.haarMeasure _) (Measure.haarMeasure _)
        exact measurePreserving_mul_left _ _
      exact (⟨measurable_rotationPath a, (rotationLaw_map a).symm⟩ :
        MeasurePreserving (rotationPath a) circleMeasure ν).of_semiconj hleft
        (fun w => (shift_rotation a w).symm)
        measurable_shiftPath
    filter_upwards [hpres.quasiMeasurePreserving.ae hfe, hfe, hraw] with x h₁ h₂ h₃
    change hp.toLp f (shift x) = f (shift x) at h₁
    change hp.toLp f (shift x) = (a : ℂ) * hp.toLp f x
    rw [h₁, h₂, h₃]

theorem outsideModel_conditional.{v}
    (spectrum : QuotientRotationSpec.rootOfUnitySpectrumStatement.{0,v}) :
    outsideModelStatement.{v} := by
  intro a ha hmodel
  obtain ⟨n, hn, hp⟩ := spectrum (rotationLaw a) hmodel
    (ergodicRotation_conditional a ha) (a : ℂ) (rotation_eigenvalue a)
  exact ha n hn (Subtype.ext (by simpa using hp))

end

end ArithmeticShiftLaws.IrrationalComponents

universe v8_closure_bee59af9aa8b559a_u0
theorem _root_.«ArithmeticShiftLaws».«IrrationalComponents».«decomposition» : _root_.«ArithmeticShiftLaws».«IrrationalComponentsSpec».«decompositionStatement» :=
  @_root_.«ArithmeticShiftLaws».«IrrationalComponents».«decomposition_conditional»
theorem _root_.«ArithmeticShiftLaws».«IrrationalComponents».«ergodicRotation» : _root_.«ArithmeticShiftLaws».«IrrationalComponentsSpec».«ergodicRotationStatement» :=
  @_root_.«ArithmeticShiftLaws».«IrrationalComponents».«ergodicRotation_conditional»
theorem _root_.«ArithmeticShiftLaws».«IrrationalComponents».«incrementLaw» : _root_.«ArithmeticShiftLaws».«IrrationalComponentsSpec».«incrementStatement» :=
  @_root_.«ArithmeticShiftLaws».«IrrationalComponents».«incrementLaw_conditional»
theorem _root_.«ArithmeticShiftLaws».«IrrationalComponents».«outsideModel» : _root_.«ArithmeticShiftLaws».«IrrationalComponentsSpec».«outsideModelStatement».{v8_closure_bee59af9aa8b559a_u0} :=
  @_root_.«ArithmeticShiftLaws».«IrrationalComponents».«outsideModel_conditional».{v8_closure_bee59af9aa8b559a_u0} (@_root_.«ArithmeticShiftLaws».«QuotientRotation».«rootOfUnitySpectrum».{0, v8_closure_bee59af9aa8b559a_u0})
