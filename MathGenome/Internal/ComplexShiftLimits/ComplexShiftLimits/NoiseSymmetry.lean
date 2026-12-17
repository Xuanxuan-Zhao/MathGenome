import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseSymmetry
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Noise
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiftProperties
import Mathlib.GroupTheory.SpecificGroups.Cyclic

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.NoiseSymmetry

noncomputable section

abbrev fourierSupportGroup := NoiseSymmetrySpec.fourierSupportGroup

private theorem continuous_character (b : ℤ) : Continuous (fun z : Circle => (z : ℂ) ^ b) := by
  simp only [← Circle.coe_zpow]
  exact continuous_subtype_val.comp (continuous_id.zpow b)

theorem fourierMoment_rotateLaw : NoiseSymmetrySpec.fourierMoment_rotateLaw := by
  intro ρ v b
  unfold NoiseSpec.fourierMoment ShiftLimits.MomentsSpec.fourierMoment
  unfold NoiseSpec.rotateLaw ShiftLimits.ProcessSpec.rotateLaw
  have hv : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map hv.aemeasurable (continuous_character b).aestronglyMeasurable]
  simp only [Circle.coe_mul, mul_zpow, integral_const_mul]

private theorem circleLaw_eq_of_moments (μ ν : ProbabilityMeasure Circle)
    (hm : ∀ b : ℤ, fourierMoment μ b = fourierMoment ν b) : μ = ν := by
  classical
  let c (z : Circle) (_ : Unit) := z
  have hc : Measurable c := Measurable.of_eval fun _ => measurable_id
  have h : μ.map c = ν.map c := by
    apply (ComplexShiftLimits.FourierTests.torusLaw_eq_iff_moments _ _).mpr
    intro H a
    by_cases hH : () ∈ H
    · have hsingle : H = {()} := by
        ext i
        cases i
        simp [hH]
      subst H
      have hcont : Continuous (fun x : Unit → Circle => (x () : ℂ) ^ a ()) :=
        (continuous_character (a ())).comp (continuous_apply ())
      have hp (η : ProbabilityMeasure Circle) :
          (∫ x : Unit → Circle, (x () : ℂ) ^ a () ∂(η.map c : Measure (Unit → Circle))) =
            fourierMoment η (a ()) := by
        rw [ProbabilityMeasure.toMeasure_map, integral_map hc.aemeasurable hcont.aestronglyMeasurable]
        rfl
      simp only [ShiftLimits.TorusTestsSpec.moment, ShiftLimits.MomentsSpec.circleMonomial,
        Finset.prod_singleton, hp]
      exact hm (a ())
    · have hempty : H = ∅ := by
        ext i
        cases i
        simp [hH]
      subst H
      simp [ShiftLimits.TorusTestsSpec.moment, ShiftLimits.MomentsSpec.circleMonomial]
  have heval := congrArg (fun ρ : ProbabilityMeasure (Unit → Circle) =>
    (ρ : Measure (Unit → Circle)).map (fun x => x ())) h
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_pi_apply ()) hc,
    show (fun x : Unit → Circle => x ()) ∘ c = id from rfl, Measure.map_id] using heval

theorem stabilizer_eq_annihilator : NoiseSymmetrySpec.stabilizer_eq_annihilator := by
  intro ρ
  ext v
  change NoiseSpec.rotateLaw v ρ = ρ ↔ ∀ b ∈ fourierSupportGroup ρ, v ^ b = 1
  constructor
  · intro hv
    let K : AddSubgroup ℤ :=
      { carrier := {b | v ^ b = 1}
        zero_mem' := zpow_zero v
        add_mem' := fun {a b} ha hb => by
          change v ^ (a + b) = 1
          rw [zpow_add, show v ^ a = 1 from ha, show v ^ b = 1 from hb, mul_one]
        neg_mem' := fun {a} ha => by
          change v ^ (-a) = 1
          rw [zpow_neg, show v ^ a = 1 from ha, inv_one] }
    have hle : fourierSupportGroup ρ ≤ K := by
      apply (AddSubgroup.closure_le K).mpr
      intro b hb
      have h := fourierMoment_rotateLaw ρ v b
      rw [hv] at h
      have hvb := (mul_eq_right₀ (show NoiseSpec.fourierMoment ρ b ≠ 0 from hb)).mp h.symm
      exact Subtype.ext hvb
    exact fun b hb => hle hb
  · intro hv
    apply circleLaw_eq_of_moments
    intro b
    change NoiseSpec.fourierMoment (NoiseSpec.rotateLaw v ρ) b = NoiseSpec.fourierMoment ρ b
    rw [fourierMoment_rotateLaw ρ v b]
    by_cases hb : NoiseSpec.fourierMoment ρ b = 0
    · rw [hb, mul_zero]
    · have hvb : v ^ b = 1 := hv b (AddSubgroup.subset_closure hb)
      rw [← Circle.coe_zpow, hvb, Circle.coe_one, one_mul]

private theorem annihilator_witness (n : ℕ) (hn : n ≠ 0) (hn₁ : n ≠ 1) :
    ∃ v : Circle, v ≠ 1 ∧ ∀ b : ℤ, (n : ℤ) ∣ b → v ^ b = 1 := by
  let v := Circle.exp (2 * Real.pi / n)
  have hp : IsPrimitiveRoot (v : ℂ) n := by
    dsimp only [v]
    rw [Circle.coe_exp]
    push_cast
    rw [div_mul_eq_mul_div]
    exact Complex.isPrimitiveRoot_exp n hn
  refine ⟨v, ?_, fun b hb => Subtype.ext ((hp.zpow_eq_one_iff_dvd b).mpr hb)⟩
  intro hv
  have hdvd := (hp.zpow_eq_one_iff_dvd 1).mp (by simp [hv])
  exact hn₁ (Int.natCast_dvd_natCast.mp hdvd |> Nat.dvd_one.mp)

theorem stabilizer_trivial_iff : NoiseSymmetrySpec.stabilizer_trivial_iff := by
  intro ρ
  rw [stabilizer_eq_annihilator ρ]
  have hone : AddSubgroup.zmultiples (1 : ℤ) = ⊤ := by
    ext b
    simp
  constructor
  · intro h
    by_contra hproper
    obtain ⟨d, hd⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top hone
      (fourierSupportGroup ρ)
    rw [zsmul_eq_mul, mul_one] at hd
    have hgen : AddSubgroup.zmultiples (d.natAbs : ℤ) = fourierSupportGroup ρ :=
      (Int.zmultiples_natAbs d).trans hd
    have hn₁ : d.natAbs ≠ 1 := by
      intro heq
      apply hproper
      rw [heq, Int.natCast_one, hone] at hgen
      exact hgen.symm
    have hex : ∃ v : Circle, v ≠ 1 ∧ ∀ b ∈ fourierSupportGroup ρ, v ^ b = 1 := by
      by_cases hn : d.natAbs = 0
      · obtain ⟨v, hv, hpow⟩ := annihilator_witness 2 (by decide) (by decide)
        refine ⟨v, hv, fun b hb => hpow b ?_⟩
        rw [← hgen, Int.mem_zmultiples_iff, hn, Int.natCast_zero, zero_dvd_iff] at hb
        simp [hb]
      · obtain ⟨v, hv, hpow⟩ := annihilator_witness d.natAbs hn hn₁
        exact ⟨v, hv, fun b hb => hpow b (Int.mem_zmultiples_iff.mp (hgen.symm ▸ hb))⟩
    obtain ⟨v, hv, hpow⟩ := hex
    have hmem : v ∈ {v | ∀ b ∈ fourierSupportGroup ρ, v ^ b = 1} := hpow
    exact hv (Set.mem_singleton_iff.mp (h ▸ hmem))
  · intro h
    ext v
    change (∀ b ∈ fourierSupportGroup ρ, v ^ b = 1) ↔ v = 1
    change fourierSupportGroup ρ = ⊤ at h
    rw [h]
    exact ⟨fun hv => by simpa using hv 1 (AddSubgroup.mem_top _), by rintro rfl; simp⟩

theorem uniformRootFiber : NoiseSymmetrySpec.uniformRootFiber := by
  intro r z
  let s := ShiftLimits.rootSection r z
  have hs : s ^ (r : ℕ) = z := ShiftLimits.rootSection_pow r z
  have hf := ShiftLimits.rootFiber r s
  exact ⟨fun j => s * ShiftLimits.rootOfUnity r j, hf.1, hs ▸ hf.2,
    ShiftLimits.rootKernel_uniform r z s hs⟩

theorem measurableRootKernels : NoiseSymmetrySpec.measurableRootKernels :=
  fun r => ⟨Kernel.measurable (NoiseSpec.rootKernel r),
    Kernel.measurable (NoiseSpec.rootProcessKernel r)⟩

theorem rootProcessKernel_product : NoiseSymmetrySpec.rootProcessKernel_product :=
  ShiftLimits.rootProcessKernel_eq_infinitePi

theorem fourierMoment_liftLaw : NoiseSymmetrySpec.fourierMoment_liftLaw :=
  ShiftLimits.fourierMoment_liftLaw

theorem rootKernel_moment : NoiseSymmetrySpec.rootKernel_moment := by
  intro r z a
  let δ : ProbabilityMeasure Circle := ⟨Measure.dirac z, inferInstance⟩
  have hδ : (NoiseSpec.liftLaw r δ : Measure Circle) = NoiseSpec.rootKernel r z :=
    Measure.dirac_bind (Kernel.measurable _) z
  have hm := fourierMoment_liftLaw r δ a
  change (∫ w : Circle, (w : ℂ) ^ a ∂(NoiseSpec.liftLaw r δ : Measure Circle)) = _ at hm
  rw [hδ] at hm
  simpa only [NoiseSpec.fourierMoment, ShiftLimits.MomentsSpec.fourierMoment, δ,
    ProbabilityMeasure.coe_mk, integral_dirac] using hm

theorem rootProcessKernel_moment : NoiseSymmetrySpec.rootProcessKernel_moment := by
  classical
  intro r z H a
  let μ : ShiftSpec.ProcessLaw Circle := ⟨NoiseSpec.rootProcessKernel r z, inferInstance⟩
  let ν (i : ℤ) : ProbabilityMeasure Circle := ⟨NoiseSpec.rootKernel r (z i), inferInstance⟩
  have hp : (μ : Measure (ShiftSpec.Path Circle)) =
      Measure.infinitePi (fun i => (ν i : Measure Circle)) :=
    rootProcessKernel_product r z
  have hm := (ShiftLimits.torusLaw_eq_product_iff_moments μ ν).mp hp H a
  change (∫ x, ShiftLimits.MomentsSpec.circleMonomial H a x ∂(NoiseSpec.rootProcessKernel r z)) =
    ∏ i ∈ H, (∫ w : Circle, (w : ℂ) ^ a i ∂(NoiseSpec.rootKernel r (z i))) at hm
  rw [hm]
  simp_rw [rootKernel_moment r]
  split_ifs with h
  · exact Finset.prod_congr rfl fun i hi => ite_eq_left (h i hi)
  · push Not at h
    obtain ⟨i, hi, hdiv⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right hdiv)

theorem processMoment_liftProcessLaw : NoiseSymmetrySpec.processMoment_liftProcessLaw := by
  classical
  intro r ν H a
  have hc := (FourierTestsSpec.cylinderMonomial H a).continuous
  let κ := NoiseSpec.rootProcessKernel r
  have hκ : Integrable (ShiftLimits.MomentsSpec.circleMonomial H a)
      (κ ∘ₘ (ν : Measure (ShiftSpec.Path Circle))) := hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  change (∫ x, ShiftLimits.MomentsSpec.circleMonomial H a x
    ∂(κ ∘ₘ (ν : Measure (ShiftSpec.Path Circle)))) = _
  rw [Measure.comp_eq_comp_const_apply] at hκ ⊢
  rw [Kernel.integral_comp hκ]
  simp only [Kernel.const_apply]
  change (∫ z, ∫ x, ShiftLimits.MomentsSpec.circleMonomial H a x
    ∂(NoiseSpec.rootProcessKernel r z) ∂(ν : Measure (ShiftSpec.Path Circle))) = _
  simp_rw [rootProcessKernel_moment r]
  by_cases h : ∀ i ∈ H, (r : ℤ) ∣ a i
  · simp only [ite_eq_left h, ShiftLimits.MomentsSpec.processMoment]
  · simp only [ite_eq_right h, integral_zero]

end

end ComplexShiftLimits.NoiseSymmetry
