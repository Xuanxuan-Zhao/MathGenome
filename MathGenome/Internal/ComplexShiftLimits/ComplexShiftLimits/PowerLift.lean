import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerLift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerIndex
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory ProbabilityTheory
open ShiftLimits.MomentsSpec (processMoment circleMonomial)

namespace ComplexShiftLimits.PowerLift

noncomputable section

abbrev powerPath := PowerLiftSpec.powerPath
abbrev powerLaw := PowerLiftSpec.powerLaw
abbrev rootTags := PowerLiftSpec.rootTags

theorem measurable_powerPath (b : ℕ) : Measurable (powerPath b) :=
  Measurable.of_eval fun h => (measurable_pi_apply h).pow_const b

private theorem processMoment_powerLaw (b : ℕ) (X : ProcessLaw Circle)
    (H : Finset ℤ) (a : ℤ → ℤ) :
    processMoment (powerLaw b X) H a = processMoment X H (fun h => (b : ℤ) * a h) := by
  change (∫ x, circleMonomial H a x ∂((X.map (powerPath b)).toMeasure)) = _
  have hm : Continuous (circleMonomial H a) :=
    (FourierTestsSpec.cylinderMonomial H a).continuous
  rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_powerPath b).aemeasurable
    hm.aestronglyMeasurable]
  change (∫ x, circleMonomial H a (powerPath b x) ∂X.toMeasure) =
    ∫ x, circleMonomial H (fun h => (b : ℤ) * a h) x ∂X.toMeasure
  congr 1
  funext x
  apply Finset.prod_congr rfl
  intro h _
  change ((x h ^ b : Circle) : ℂ) ^ a h = (x h : ℂ) ^ ((b : ℤ) * a h)
  rw [Circle.coe_pow, zpow_mul, zpow_natCast]

private theorem fourierMoment_haar_of_ne_zero {a : ℤ} (ha : a ≠ 0) :
    ShiftLimits.MomentsSpec.fourierMoment ShiftLimits.ProcessSpec.circleHaar a = 0 := by
  let c := Circle.exp (Real.pi / (a : ℝ))
  have hcast : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hc : c ^ a ≠ 1 := by
    dsimp [c]
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hcast]
    exact Circle.exp_pi_ne_one
  have hc' : (c : ℂ) ^ a ≠ 1 := by
    intro h
    exact hc (Circle.coe_eq_one.mp ((Circle.coe_zpow c a).trans h))
  let ν := (ShiftLimits.ProcessSpec.circleHaar : Measure Circle)
  have : ν.IsMulLeftInvariant := by
    change (Measure.haarMeasure _).IsMulLeftInvariant
    infer_instance
  have h := integral_mul_left_eq_self (μ := ν) (fun z : Circle => (z : ℂ) ^ a) c
  simp only [Circle.coe_mul, mul_zpow, integral_const_mul] at h
  have hzero : ((c : ℂ) ^ a - 1) * (∫ z : Circle, (z : ℂ) ^ a ∂ν) = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc')

private theorem processMoment_of_all_zero (X : ProcessLaw Circle)
    (H : Finset ℤ) (a : ℤ → ℤ) (ha : ∀ h ∈ H, a h = 0) :
    processMoment X H a = 1 := by
  have hm (x : Path Circle) : circleMonomial H a x = 1 :=
    (Finset.prod_congr rfl fun h hh => by rw [ha h hh, zpow_zero]).trans
      Finset.prod_const_one
  simp [processMoment, hm]

private theorem processMoment_iid_haar_zero (H : Finset ℤ) (a : ℤ → ℤ)
    {h : ℤ} (hh : h ∈ H) (ha : a h ≠ 0) :
    processMoment (ShiftLimits.ProcessSpec.iid ShiftLimits.ProcessSpec.circleHaar) H a = 0 := by
  let ν := ShiftLimits.ProcessSpec.circleHaar
  have hm := (ShiftLimits.torusLaw_eq_product_iff_moments
    (ShiftLimits.ProcessSpec.iid ν) (fun _ => ν)).mp rfl H a
  change processMoment (ShiftLimits.ProcessSpec.iid ν) H a =
    ∏ i ∈ H, ShiftLimits.MomentsSpec.fourierMoment ν (a i) at hm
  rw [hm]
  exact Finset.prod_eq_zero hh (fourierMoment_haar_of_ne_zero ha)

theorem indexZeroIidHaar : PowerLiftSpec.indexZeroIidHaar := by
  intro X
  change powerIndex X = 0 ↔ X = _
  rw [powerIndex_eq_zero_iff]
  constructor
  · intro he
    apply (FourierTests.processLaw_eq_iff_moments _ _).mpr
    intro H a
    by_cases ha : ∀ h ∈ H, a h = 0
    · rw [processMoment_of_all_zero _ H a ha, processMoment_of_all_zero _ H a ha]
    · push Not at ha
      obtain ⟨h, hh, hne⟩ := ha
      rw [processMoment_iid_haar_zero H a hh hne]
      by_contra hm
      have hx : a h ∈ momentExponents X := ⟨hne, H, a, h, hh, rfl, hm⟩
      rw [he] at hx
      exact hx
  · rintro rfl
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro b ⟨hb, H, a, h, hh, rfl, hm⟩
    exact hm (processMoment_iid_haar_zero H a hh hb)

theorem finiteGcdWitness : PowerLiftSpec.finiteGcdWitness := by
  classical
  intro X hr
  change 0 < powerIndex X at hr
  let S := momentExponents X
  let r := powerIndex X
  change ∃ (B : Finset ℤ) (c : ℤ → ℤ), B.Nonempty ∧ (↑B : Set ℤ) ⊆ S ∧
    B.gcd Int.natAbs = r ∧ ∑ b ∈ B, c b * b = (r : ℤ)
  have hrS : (r : ℤ) ∈ Ideal.span S := by
    change (r : ℤ) ∈ (Submodule.span ℤ (momentExponents X)).toAddSubgroup
    rw [Submodule.span_int_eq_addSubgroupClosure, powerIndex_generates, Int.mem_zmultiples_iff]
  have hRange : Set.range ((↑) : S → ℤ) = S := Subtype.range_coe_subtype
  rw [← hRange] at hrS
  obtain ⟨l, hl⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hrS
  let B := l.support.image Subtype.val
  let c (b : ℤ) := if hb : b ∈ S then l ⟨b, hb⟩ else 0
  have hB : (↑B : Set ℤ) ⊆ S := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact i.property
  have hsum : ∑ b ∈ B, c b * b = (r : ℤ) := by
    rw [Finset.sum_image (fun _ _ _ _ hij => Subtype.ext hij)]
    simpa [c, Finsupp.sum] using hl
  have hnonempty : B.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    exact hr.ne' (by exact_mod_cast (by simpa [he] using hsum.symm : (r : ℤ) = 0))
  refine ⟨B, c, hnonempty, hB, Nat.dvd_antisymm ?_ ?_, hsum⟩
  · rw [← Int.natCast_dvd_natCast, ← hsum]
    apply Finset.dvd_sum
    intro b hb
    exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Finset.gcd_dvd hb)) _
  · apply Finset.dvd_gcd
    intro b hb
    exact Int.natCast_dvd.mp ((dvd_powerIndex_iff X r).mp dvd_rfl b (hB hb))

theorem liftOfDivisibleExponents : PowerLiftSpec.liftOfDivisibleExponents := by
  classical
  intro X b hdiv
  apply (FourierTests.processLaw_eq_iff_moments _ _).mpr
  intro H a
  rw [NoiseSymmetry.processMoment_liftProcessLaw]
  split_ifs with ha
  · rw [processMoment_powerLaw]
    unfold processMoment
    congr 1
    funext x
    apply Finset.prod_congr rfl
    intro h hh
    change (x h : ℂ) ^ a h = (x h : ℂ) ^ ((b : ℤ) * (a h / (b : ℤ)))
    rw [Int.mul_comm, Int.ediv_mul_cancel (ha h hh)]
  · push Not at ha
    obtain ⟨h, hh, hn⟩ := ha
    by_contra hm
    have hb : a h ≠ 0 := fun he => hn (he.symm ▸ dvd_zero _)
    exact hn (hdiv _ ⟨hb, H, a, h, hh, rfl, hm⟩)

theorem liftAtPowerIndex : PowerLiftSpec.liftAtPowerIndex := by
  intro X r hr
  change (r : ℕ) = powerIndex X at hr
  have hdiv := (dvd_powerIndex_iff X (r : ℕ)).mp (hr ▸ dvd_rfl)
  have hl := liftOfDivisibleExponents X r hdiv
  refine ⟨?_, hl⟩
  let d := powerIndex (powerLaw (r : ℕ) X)
  change d = 1
  have hrd : (r : ℕ) * d ∣ powerIndex X := by
    apply (dvd_powerIndex_iff X _).mpr
    rintro b ⟨hb, H, a, h, hh, rfl, hm⟩
    have ha (i : ℤ) (hi : i ∈ H) : (r : ℤ) ∣ a i := by
      by_cases hi0 : a i = 0
      · simp [hi0]
      · exact hdiv _ ⟨hi0, H, a, i, hi, rfl, hm⟩
    let q (i : ℤ) := a i / (r : ℤ)
    have hq (i : ℤ) (hi : i ∈ H) : (r : ℤ) * q i = a i := by
      rw [mul_comm, Int.ediv_mul_cancel (ha i hi)]
    have hne : q h ≠ 0 := by
      intro he
      exact hb (by simpa [he] using (hq h hh).symm)
    have hsurv : processMoment (powerLaw (r : ℕ) X) H q ≠ 0 := by
      rw [processMoment_powerLaw]
      convert hm using 1
      unfold processMoment
      congr 1
      funext x
      apply Finset.prod_congr rfl
      intro i hi
      change (x i : ℂ) ^ ((r : ℤ) * q i) = (x i : ℂ) ^ a i
      rw [hq i hi]
    have hd : (d : ℤ) ∣ q h :=
      (dvd_powerIndex_iff (powerLaw (r : ℕ) X) d).mp dvd_rfl _
        ⟨hne, H, q, h, hh, rfl, hsurv⟩
    rw [Nat.cast_mul, ← hq h hh]
    exact mul_dvd_mul_left _ hd
  have h : (r : ℕ) * d ∣ (r : ℕ) * 1 := by simpa [hr] using hrd
  exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left r.pos).mp h)

private abbrev tagLaw (b : ℕ+) : Measure (Path Circle) :=
  ShiftLimits.ProcessSpec.iid (ShiftLimits.LiftingSpec.uniformRoots b)

private def assemble (b : ℕ+) (p : Path Circle × Path Circle) : Path Circle :=
  fun h => ShiftLimits.LiftingSpec.rootSection b (p.1 h) * p.2 h

private theorem measurable_assemble (b : ℕ+) : Measurable (assemble b) :=
  Measurable.of_eval fun h =>
    ((ShiftLimits.measurable_rootSection b).comp ((measurable_pi_apply h).comp measurable_fst)).mul
      ((measurable_pi_apply h).comp measurable_snd)

theorem measurable_rootTags (b : ℕ+) : Measurable (rootTags b) :=
  Measurable.of_eval fun h => (measurable_pi_apply h).div
    ((ShiftLimits.measurable_rootSection b).comp
      ((measurable_pi_apply h).comp (measurable_powerPath (b : ℕ))))

theorem rootTags_pow (b : ℕ+) (x : Path Circle) (h : ℤ) :
    rootTags b x h ^ (b : ℕ) = 1 := by
  change (x h / ShiftLimits.LiftingSpec.rootSection b (x h ^ (b : ℕ))) ^ (b : ℕ) = 1
  rw [div_pow, ShiftLimits.rootSection_pow, div_self']

private theorem joint_assemble (b : ℕ+) (ν : Measure (Path Circle)) [IsProbabilityMeasure ν] :
    (ν.prod (tagLaw b)).map (fun p => (p.1, assemble b p)) =
      ν ⊗ₘ NoiseSpec.rootProcessKernel b := by
  ext s hs
  have hf := measurable_fst.prodMk (measurable_assemble b)
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs), Measure.compProd_apply hs]
  apply lintegral_congr
  intro z
  rw [ShiftLimits.rootProcessKernel_apply]
  have hmeas : Measurable (fun ε => assemble b (z, ε)) :=
    (measurable_assemble b).comp measurable_prodMk_left
  change (tagLaw b) _ = ((tagLaw b).map (fun ε => assemble b (z, ε))) _
  rw [Measure.map_apply hmeas (measurable_prodMk_left hs)]
  rfl

private theorem ae_tagLaw_power (b : ℕ+) :
    ∀ᵐ ε ∂tagLaw b, ∀ h, ε h ^ (b : ℕ) = 1 := by
  rw [ae_all_iff]
  intro h
  have heval := Measure.infinitePi_map_eval
    (fun _ : ℤ => (ShiftLimits.LiftingSpec.uniformRoots b : Measure Circle)) h
  change (tagLaw b).map (fun x => x h) =
    (ShiftLimits.LiftingSpec.uniformRoots b : Measure Circle) at heval
  have hs : MeasurableSet {z : Circle | z ^ (b : ℕ) = 1} :=
    measurableSet_eq_fun (measurable_id.pow_const _) measurable_const
  have hev : Measurable (fun x : Path Circle => x h) := measurable_pi_apply h
  rw [← ae_map_iff hev.aemeasurable hs, heval]
  change ∀ᵐ z ∂(uniformOn (Set.univ : Set (Fin (b : ℕ)))).map
    (ShiftLimits.LiftingSpec.rootOfUnity b), z ^ (b : ℕ) = 1
  have hroot : Measurable (ShiftLimits.LiftingSpec.rootOfUnity b) := Measurable.of_discrete
  rw [ae_map_iff hroot.aemeasurable hs]
  exact Filter.Eventually.of_forall fun j =>
    (ShiftLimits.range_rootOfUnity b).le ⟨j, rfl⟩

private theorem ae_power_assemble (b : ℕ+) (ν : Measure (Path Circle)) [IsProbabilityMeasure ν] :
    ∀ᵐ p ∂ν.prod (tagLaw b), powerPath (b : ℕ) (assemble b p) = p.1 := by
  have h := ae_tagLaw_power b
  have hsnd : (ν.prod (tagLaw b)).map Prod.snd = tagLaw b := measurePreserving_snd.map_eq
  rw [← hsnd, ae_map_iff measurable_snd.aemeasurable] at h
  · filter_upwards [h] with p hp
    funext i
    change (ShiftLimits.LiftingSpec.rootSection b (p.1 i) * p.2 i) ^ (b : ℕ) = p.1 i
    rw [mul_pow, ShiftLimits.rootSection_pow, hp i, mul_one]
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun (i : ℤ) => measurableSet_eq_fun
      ((measurable_pi_apply i : Measurable (fun ε : Path Circle => ε i)).pow_const _)
      measurable_const

private theorem liftMeasure_eq_map (b : ℕ+) (Y : ProcessLaw Circle) :
    (NoiseSpec.liftProcessLaw b Y).toMeasure =
      (Y.toMeasure.prod (tagLaw b)).map (assemble b) := by
  change NoiseSpec.rootProcessKernel b ∘ₘ Y.toMeasure = _
  rw [← Measure.snd_compProd, ← joint_assemble b, Measure.snd,
    Measure.map_map measurable_snd (measurable_fst.prodMk (measurable_assemble b))]
  rfl

private theorem realization_lift {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Path Circle) (hX : Measurable X)
    (b : ℕ+) (hdiv : ∀ a ∈ momentExponents
      (ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) X), (b : ℤ) ∣ a) :
    let W := powerPath (b : ℕ) ∘ X
    μ.map X = ((μ.map W).prod (tagLaw b)).map (assemble b) := by
  dsimp only
  let P := ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) X
  have hμ : P.toMeasure = μ.map X := ProbabilityMeasure.toMeasure_map _
  have hW : (powerLaw (b : ℕ) P).toMeasure = μ.map (powerPath (b : ℕ) ∘ X) := by
    change ((P.map (powerPath (b : ℕ))).toMeasure) = _
    rw [ProbabilityMeasure.toMeasure_map, hμ, Measure.map_map (measurable_powerPath _) hX]
  calc
    μ.map X = P.toMeasure := hμ.symm
    _ = (NoiseSpec.liftProcessLaw b (powerLaw (b : ℕ) P)).toMeasure :=
      congrArg ProbabilityMeasure.toMeasure (liftOfDivisibleExponents P b hdiv)
    _ = _ := by rw [liftMeasure_eq_map, hW]

universe u
theorem conditionalRootLaw : PowerLiftSpec.conditionalRootLaw.{u} := by
  intro Ω _ μ _ X hX b hdiv
  let W := powerPath (b : ℕ) ∘ X
  change condDistrib X W μ =ᵐ[μ.map W] NoiseSpec.rootProcessKernel b
  have hW : Measurable W := (measurable_powerPath _).comp hX
  have : IsProbabilityMeasure (μ.map W) := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  apply condDistrib_ae_eq_of_measure_eq_compProd hW.aemeasurable hX.aemeasurable
  let f : Path Circle → Path Circle × Path Circle := fun x => (powerPath (b : ℕ) x, x)
  have hf : Measurable f := (measurable_powerPath _).prodMk measurable_id
  change μ.map (f ∘ X) = _
  rw [← Measure.map_map hf hX, realization_lift μ X hX b hdiv,
    Measure.map_map hf (measurable_assemble b), ← joint_assemble b]
  apply Measure.map_congr
  filter_upwards [ae_power_assemble b (μ.map W)] with p hp
  exact Prod.ext hp rfl

theorem independentRootTags : PowerLiftSpec.independentRootTags.{u} := by
  intro Ω _ μ _ X hX b hdiv
  let W := powerPath (b : ℕ) ∘ X
  let C := rootTags b ∘ X
  change Measurable C ∧ (∀ ω h, C ω h ^ (b : ℕ) = 1) ∧
    μ.map (fun ω => (W ω, C ω)) = (μ.map W).prod (tagLaw b)
  refine ⟨(measurable_rootTags b).comp hX, fun ω h => rootTags_pow b (X ω) h, ?_⟩
  have hW : Measurable W := (measurable_powerPath _).comp hX
  have : IsProbabilityMeasure (μ.map W) := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  let f : Path Circle → Path Circle × Path Circle := fun x => (powerPath (b : ℕ) x, rootTags b x)
  have hf : Measurable f := (measurable_powerPath _).prodMk (measurable_rootTags b)
  change μ.map (f ∘ X) = _
  rw [← Measure.map_map hf hX, realization_lift μ X hX b hdiv,
    Measure.map_map hf (measurable_assemble b)]
  calc
    _ = Measure.map id ((μ.map W).prod (tagLaw b)) := Measure.map_congr ?_
    _ = _ := Measure.map_id
  filter_upwards [ae_power_assemble b (μ.map W)] with p hp
  apply Prod.ext hp
  funext h
  change assemble b p h / ShiftLimits.LiftingSpec.rootSection b
    (powerPath (b : ℕ) (assemble b p) h) = p.2 h
  rw [hp]
  exact mul_div_cancel_left _ _


end

end ComplexShiftLimits.PowerLift
