import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Field
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Fields
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CoefficientLaws
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open Set Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace YeChenII

open DiskSpec (S sphericalArea)
open ChangeSpec (area)
open FieldSpec (BoundedSphereCoefficients)
open CoefficientLawsSpec (coefficientPull)

abbrev juliaFieldSubspace := @FieldSpec.juliaFieldSubspace
abbrev normalizeSphereCoefficient := FieldSpec.normalizeSphereCoefficient

private theorem rat_coefficient_context {d : ℕ} (f : Rat d) :
    GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ f.val ∧
      GermSpec.ComponentwiseNonconstant univ f.val :=
  ⟨rat_holomorphic f, fun x _ hx => rat_nonconstant f
    ⟨f.val x, funext fun y => hx (by simp [connectedComponentIn_univ])⟩⟩

private theorem juliaField_linear {d : ℕ} {hd : 2 ≤ d} {f : Rat d}
    {u v : SphereCoefficient univ} (hu : JuliaField hd f u) (hv : JuliaField hd f v)
    (a b : ℂ) : JuliaField hd f (a • u + b • v) := by
  let w : SphereCoefficient univ := a • u + b • v
  have hw : (w : S → ℂ) =ᵐ[sphericalArea.restrict univ] fun z => a * u z + b * v z := by
    filter_upwards [AEEqFun.coeFn_add (a • u) (b • v),
      AEEqFun.coeFn_smul a u, AEEqFun.coeFn_smul b v] with z h₁ h₂ h₃
    rw [h₁]
    change (a • u) z + (b • v) z = _
    rw [h₂, h₃]
    rfl
  have hw' : (w : S → ℂ) =ᵐ[sphericalArea] fun z => a * u z + b * v z := by
    simpa only [Measure.restrict_univ] using hw
  obtain ⟨⟨U, hU⟩, huInv, huF⟩ := hu
  obtain ⟨⟨V, hV⟩, hvInv, hvF⟩ := hv
  refine ⟨⟨‖a‖ * U + ‖b‖ * V, ?_⟩, ?_, ?_⟩
  · filter_upwards [hw', hU, hV] with z hz hzu hzv
    rw [hz]
    calc
      ‖a * u z + b * v z‖ ≤ ‖a * u z‖ + ‖b * v z‖ := norm_add_le _ _
      _ ≤ ‖a‖ * U + ‖b‖ * V := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hzu (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hzv (norm_nonneg _))
  · have h := rat_coefficient_context f
    have hpull := coefficientPull_ae (M := .sphere) (N := .sphere)
      h.1 h.2 isOpen_univ (mapsTo_univ _ _) hw
    change CoefficientSpec.sphereBeltramiPull f.val w =ᵐ[_] (w : S → ℂ)
    rw [← coefficientPull_coordinates.2.2]
    change CoefficientSpec.sphereBeltramiPull f.val u =ᵐ[_] (u : S → ℂ) at huInv
    change CoefficientSpec.sphereBeltramiPull f.val v =ᵐ[_] (v : S → ℂ) at hvInv
    rw [← coefficientPull_coordinates.2.2] at huInv hvInv
    refine hpull.trans ?_
    filter_upwards [hw, huInv, hvInv] with z hz hzu hzv
    rw [coefficientPull_linear (M := .sphere) (N := .sphere), hzu, hzv, hz]
  · filter_upwards [hw'.restrict, huF, hvF] with z hz hzu hzv
    rw [hz, hzu, hzv, mul_zero, mul_zero, add_zero]

theorem mem_juliaFieldSubspace : FieldSpec.mem_juliaFieldSubspace_type := by
  intro d hd f v
  let fields : Submodule ℂ BoundedSphereCoefficients :=
    { carrier := {w | JuliaField hd f w.val}
      zero_mem' := juliaField_zero hd f
      add_mem' := by
        intro u w hu hw
        simpa using juliaField_linear hu hw 1 1
      smul_mem' := by
        intro a u hu
        change JuliaField hd f (a • u.val)
        simpa only [one_smul, add_zero] using juliaField_linear hu (juliaField_zero hd f) a 1 }
  change v ∈ Submodule.span ℂ (fields : Set BoundedSphereCoefficients) ↔ v ∈ fields
  rw [Submodule.span_eq]

theorem juliaField_iff_exists_mem_subspace : FieldSpec.juliaField_iff_exists_mem_subspace_type := by
  intro d hd f v
  constructor
  · intro h
    obtain ⟨C, hC⟩ := h.1
    have hv : MemLp v ∞ (sphericalArea.restrict univ) :=
      memLp_top_of_bound v.aestronglyMeasurable C (by simpa only [Measure.restrict_univ])
    let w : BoundedSphereCoefficients := ⟨v, Lp.mem_Lp_iff_memLp.mpr hv⟩
    exact ⟨w, (mem_juliaFieldSubspace hd f w).mpr h, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact (mem_juliaFieldSubspace hd f w).mp hw

theorem sphereCoefficient_ne_zero_iff : FieldSpec.sphereCoefficient_ne_zero_iff_type := by
  intro v
  have hzero : v = 0 ↔ ∀ᵐ z ∂sphericalArea, v z = 0 := by
    have hz : (⇑(0 : SphereCoefficient univ)) =ᵐ[sphericalArea.restrict univ] (fun _ : S => (0 : ℂ)) :=
      AEEqFun.coeFn_zero
    constructor
    · rintro rfl
      change ∀ᵐ z ∂sphericalArea.restrict univ, (0 : SphereCoefficient univ) z = 0 at hz
      simpa only [Measure.restrict_univ] using hz
    · intro h
      apply AEEqFun.ext
      have hv : ∀ᵐ z ∂sphericalArea.restrict univ, v z = 0 := by
        simpa only [Measure.restrict_univ] using h
      exact (show (v : S → ℂ) =ᵐ[sphericalArea.restrict univ] (fun _ => 0) from hv).trans hz.symm
  rw [ne_eq, hzero, ae_iff, pos_iff_ne_zero]

private theorem normalize_representative (v : SphereCoefficient univ) :
    (normalizeSphereCoefficient v : S → ℂ) =ᵐ[sphericalArea.restrict univ]
      fun z => v z / (‖v z‖ : ℂ) :=
  AEEqFun.coeFn_compMeasurable _ _ v

theorem normalizeSphereCoefficient_ae : FieldSpec.normalizeSphereCoefficient_ae_type := by
  intro v
  have hv : (normalizeSphereCoefficient v : S → ℂ) =ᵐ[sphericalArea]
      fun z => v z / (‖v z‖ : ℂ) := by
    simpa only [Measure.restrict_univ] using normalize_representative v
  filter_upwards [hv] with z hz
  rw [hz]
  by_cases h : v z = 0
  · simp [h]
  · have hnorm : ‖v z / (‖v z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
    exact ⟨iff_of_false (div_ne_zero h (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))) h,
      fun _ => hnorm⟩

theorem normalizeJuliaField : FieldSpec.normalizeJuliaField_type := by
  intro d hd f v hv
  refine (normalizedJuliaField_iff hd f _).mpr ⟨?_, ?_, ?_⟩
  · change ∀ᵐ z ∂sphericalArea.restrict univ,
      ‖normalizeSphereCoefficient v z‖ = 0 ∨ ‖normalizeSphereCoefficient v z‖ = 1
    apply ae_restrict_of_ae
    filter_upwards [normalizeSphereCoefficient_ae v] with z hz
    by_cases h : v z = 0
    · exact Or.inl (norm_eq_zero.mpr (hz.1.mpr h))
    · exact Or.inr (hz.2 h)
  · have h := rat_coefficient_context f
    have he := normalize_representative v
    have hpull := coefficientPull_ae (M := .sphere) (N := .sphere)
      h.1 h.2 isOpen_univ (mapsTo_univ _ _) he
    have hinv := hv.2.1
    change CoefficientSpec.sphereBeltramiPull f.val v =ᵐ[_] (v : S → ℂ) at hinv
    change CoefficientSpec.sphereBeltramiPull f.val (normalizeSphereCoefficient v) =ᵐ[_] _
    rw [← coefficientPull_coordinates.2.2] at hinv ⊢
    refine hpull.trans ?_
    filter_upwards [he, hinv] with z hz hzInv
    rw [coefficientPull_normalize (M := .sphere) (N := .sphere), hzInv, hz]
  · have he := normalizeSphereCoefficient_ae v
    filter_upwards [ae_restrict_of_ae he, hv.2.2] with z hz h
    exact hz.1.mpr h

theorem normalizedJuliaField_angle : FieldSpec.normalizedJuliaField_angle_type := by
  intro d hd f v hv hvne
  let A : Set S := {z | v z ≠ 0} ∩ DynSpec.juliaSet f
  let θ : S → ℝ := fun z => Complex.arg (v z) / 2
  have hF : IsOpen (DynSpec.fatouSet f) := isOpen_sUnion fun U hU => hU.1
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun v.measurable measurable_const).compl.inter hF.measurableSet.compl
  have hθ : Measurable θ := (Complex.measurable_arg.comp v.measurable).div_const _
  have hzF : ∀ᵐ z ∂sphericalArea, z ∈ DynSpec.fatouSet f → v z = 0 :=
    (ae_restrict_iff' hF.measurableSet).mp hv.1.2.2
  have hAe : A =ᵐ[sphericalArea] {z | v z ≠ 0} := by
    filter_upwards [hzF] with z hz
    apply propext
    exact ⟨And.left, fun hn => ⟨hn, fun hFz => hn (hz hFz)⟩⟩
  refine ⟨A, θ, hA, hθ, inter_subset_right, ?_, ?_⟩
  · rw [measure_congr hAe]
    exact (sphereCoefficient_ne_zero_iff v).mp hvne
  · have hnorm : ∀ᵐ z ∂sphericalArea, ‖v z‖ = 0 ∨ ‖v z‖ = 1 := by
      simpa only [CoefficientSpec.CoefficientNormalized, Measure.restrict_univ] using hv.2
    have hEq : ∀ᵐ z ∂sphericalArea, z ∈ A ↔ v z ≠ 0 := hAe.mono fun _ h => Iff.of_eq h
    filter_upwards [hnorm, hEq] with z hz hzA
    classical
    by_cases h : z ∈ A
    · have hn : ‖v z‖ = 1 := hz.resolve_left (fun h0 => hzA.mp h (norm_eq_zero.mp h0))
      have hphase := Complex.norm_mul_exp_arg_mul_I (v z)
      rw [hn, Complex.ofReal_one, one_mul] at hphase
      rw [Set.indicator_of_mem h, Circle.coe_exp]
      change v z = Complex.exp (((2 * (Complex.arg (v z) / 2) : ℝ) : ℂ) * Complex.I)
      rw [show 2 * (Complex.arg (v z) / 2) = Complex.arg (v z) by ring]
      exact hphase.symm
    · rw [Set.indicator_of_notMem h]
      exact not_ne_iff.mp (mt hzA.mpr h)

theorem juliaField_iterate : FieldSpec.juliaField_iterate_type := by
  intro d hd f v hv n
  have h := rat_coefficient_context f
  have hinv := hv.2.1
  change CoefficientSpec.sphereBeltramiPull f.val v =ᵐ[_] (v : S → ℂ) at hinv
  change CoefficientSpec.sphereBeltramiPull (f.val^[n]) v =ᵐ[_] (v : S → ℂ)
  rw [← coefficientPull_coordinates.2.2] at hinv ⊢
  exact coefficientPull_iterate (M := .sphere) h.1 h.2 (mapsTo_univ _ _) hinv n

end YeChenII
