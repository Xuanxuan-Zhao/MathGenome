import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Process
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.OrbitSection
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory ProbabilityTheory

namespace ShiftLimits

noncomputable section

abbrev RotationOrbit := OrbitSectionSpec.RotationOrbit
abbrev orbitLaw := @OrbitSectionSpec.orbitLaw
abbrev orbitAngle := OrbitSectionSpec.orbitAngle
abbrev orbitSection := OrbitSectionSpec.orbitSection

private theorem continuous_circleExp : Continuous circleExp := by
  change Continuous (fun t : ℝ => Circle.exp (2 * Real.pi * t))
  exact Circle.exp.continuous.comp (continuous_const.mul continuous_id)

private theorem circleExp_image_unitInterval :
    circleExp '' Icc (0 : ℝ) 1 = univ := by
  have hper : Function.Periodic circleExp 1 := by
    intro t
    change Circle.exp (2 * Real.pi * (t + 1)) = Circle.exp (2 * Real.pi * t)
    simpa only [mul_add, mul_one] using Circle.periodic_exp (2 * Real.pi * t)
  have hsurj : Function.Surjective circleExp := by
    intro v
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
    refine ⟨θ / (2 * Real.pi), ?_⟩
    change Circle.exp (2 * Real.pi * (θ / (2 * Real.pi))) = Circle.exp θ
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt Real.two_pi_pos)]
  simpa only [zero_add, hsurj.range_eq] using hper.image_Icc zero_lt_one 0

private theorem continuous_rotateLaw (ν : ProbabilityMeasure Circle) :
    Continuous (fun v : Circle => rotateLaw v ν) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  have hcont : Continuous (Function.uncurry (fun v z : Circle => f (v * z))) :=
    f.continuous.comp (continuous_fst.mul continuous_snd)
  have h := continuous_parametric_integral_of_continuous (μ := (ν : Measure Circle))
    hcont isCompact_univ
  convert (by simpa only [Measure.restrict_univ] using h :
      Continuous (fun v : Circle => ∫ z, f (v * z) ∂(ν : Measure Circle))) using 1
  funext v
  exact integral_map (continuous_const.mul continuous_id).measurable.aemeasurable
    f.continuous.aestronglyMeasurable

/-- The closed fiber in the unit interval is nonempty and contains its infimum. -/
theorem orbitAngle_isLeast : OrbitSectionSpec.orbitAngleLeastStatement := by
  intro ν κ
  have hcompact : IsCompact {t ∈ Icc (0 : ℝ) 1 | rotateLaw (circleExp t) ν = orbitLaw κ} :=
    isCompact_Icc.inter_right
      (isClosed_eq ((continuous_rotateLaw ν).comp continuous_circleExp) continuous_const)
  have hne : {t ∈ Icc (0 : ℝ) 1 | rotateLaw (circleExp t) ν = orbitLaw κ}.Nonempty := by
    obtain ⟨v, hv⟩ := κ.property
    have hmem : v ∈ circleExp '' Icc (0 : ℝ) 1 := by rw [circleExp_image_unitInterval]; trivial
    obtain ⟨t, ht, rfl⟩ := hmem
    exact ⟨t, ht, hv⟩
  exact hcompact.isLeast_sInf hne

private theorem measurable_orbitAngle (ν : ProbabilityMeasure Circle) :
    Measurable (orbitAngle ν) := by
  apply measurable_of_Iic
  intro b
  have himage :
      orbitAngle ν ⁻¹' Iic b =
        orbitLaw ⁻¹' ((fun t : ℝ => rotateLaw (circleExp t) ν) '' (Icc 0 1 ∩ Iic b)) := by
    ext κ
    constructor
    · intro hb
      have h := (orbitAngle_isLeast ν κ).1
      exact ⟨orbitAngle ν κ, ⟨h.1, hb⟩, h.2⟩
    · rintro ⟨t, ⟨ht, htb⟩, heq⟩
      exact ((orbitAngle_isLeast ν κ).2 ⟨ht, heq⟩).trans htb
  rw [himage]
  have hsegment : IsCompact (Icc (0 : ℝ) 1 ∩ Iic b) :=
    isCompact_Icc.inter_right isClosed_Iic
  have hcompact := hsegment.image ((continuous_rotateLaw ν).comp continuous_circleExp)
  have hval : Continuous (orbitLaw (ν := ν)) := continuous_subtype_val
  exact (hcompact.isClosed.preimage hval).measurableSet

/-- The least-angle choice is Borel. -/
theorem measurable_orbitSection : OrbitSectionSpec.orbitSectionMeasurableStatement := by
  intro ν
  exact continuous_circleExp.measurable.comp (measurable_orbitAngle ν)

/-- The selected phase rotates the base law to the prescribed law. -/
theorem rotateLaw_orbitSection : OrbitSectionSpec.orbitSectionRightInverseStatement := by
  intro ν κ
  exact (orbitAngle_isLeast ν κ).1.2

/-- Under the conditional law hypothesis, undoing the selected rotation gives the base law. -/
theorem map_mul_inv_orbitSection : OrbitSectionSpec.residualLawStatement := by
  intro Ω mΩ μ ν X K hX hK hcond
  let P : Ω → RotationOrbit ν × Circle := fun ω => (K ω, X ω)
  let r : RotationOrbit ν × Circle → Circle := fun p => p.2 * (orbitSection ν p.1)⁻¹
  have hr : Measurable r :=
    measurable_snd.mul (((measurable_orbitSection ν).comp measurable_fst).inv)
  have hP : AEMeasurable P (μ : Measure Ω) := hK.prodMk hX
  apply Subtype.ext
  change (μ : Measure Ω).map (r ∘ P) = (ν : Measure Circle)
  rw [← hr.aemeasurable.map_map_of_aemeasurable hP, ← compProd_map_condDistrib hK hX]
  ext A hA
  have hpre : MeasurableSet (r ⁻¹' A) := hr hA
  rw [Measure.map_apply hr hA, Measure.compProd_apply hpre,
    lintegral_map' (Kernel.measurable_kernel_prodMk_left hpre).aemeasurable hK]
  calc
    _ = ∫⁻ _ : Ω, (ν : Measure Circle) A ∂(μ : Measure Ω) := by
      apply lintegral_congr_ae
      filter_upwards [hcond] with ω hω
      rw [hω]
      let v := orbitSection ν (K ω)
      have hv : orbitLaw (K ω) = rotateLaw v ν := (rotateLaw_orbitSection ν (K ω)).symm
      rw [show OrbitSectionSpec.orbitLaw (K ω) = rotateLaw v ν from hv]
      change ((ν : Measure Circle).map (fun z => v * z)) ((fun z : Circle => z * v⁻¹) ⁻¹' A) =
        (ν : Measure Circle) A
      have hleft : Measurable (fun z : Circle => v * z) :=
        measurable_const.mul measurable_id
      have hright : Measurable (fun z : Circle => z * v⁻¹) :=
        measurable_id.mul measurable_const
      rw [Measure.map_apply hleft (hright hA), ← preimage_comp]
      have hcancel : ((fun z : Circle => z * v⁻¹) ∘ fun z => v * z) = id := by
        funext z
        simp [mul_comm v z, mul_assoc]
      rw [hcancel, preimage_id]
    _ = _ := by simp

end

end ShiftLimits
