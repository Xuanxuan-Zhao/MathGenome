import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralRadius
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralAdmissibility
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralModulus
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.GeneralRadius

open ShiftSpec PowerCorrectionSpec ResidueSpec
open GeneralModulusSpec (Alphabet admissibleModulus integerObservation residueObservation)
open ShiftLimits.ProcessSpec (shiftedRow)
open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private residueObservation_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralModulus

noncomputable section

theorem admissibility : GeneralRadiusSpec.admissibilityStatement := by
  intro f N μ hmul hlim hnz
  obtain ⟨hf, hB, ha⟩ := generalAdmissibility f N μ hmul hlim hnz
  refine ⟨hf, hB, ?_⟩
  have hgood (p : {p : Nat.Primes // p ∉ badPrimes f}) :
      canonicalLogWeight f p.val = Real.log ‖f ⟨p.val.val, p.val.property.pos⟩‖ :=
    ite_eq_right p.property
  simpa only [hgood] using ha

theorem fullLimit : GeneralRadiusSpec.fullLimitStatement :=
  GeneralModulus.fullLimit

theorem adjoin : GeneralRadiusSpec.adjoinStatement :=
  GeneralModulus.adjoin

theorem identify : GeneralRadiusSpec.identifyStatement :=
  GeneralModulus.identify

theorem finiteDrift : GeneralRadiusSpec.finiteDriftStatement := by
  intro f N μ hmul hlim hnz
  obtain ⟨hf, ha⟩ := admissibility f N μ hmul hlim hnz
  classical
  let J := canonicalCorrection f
  let a := canonicalLogWeight f
  let c (j : ℕ) := correctionCentre a (N j)
  let haar : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let model (z : ProfiniteInt) : ProfiniteInt × Path Alphabet := (z, residueObservation J a z)
  let magnitude (y : ProfiniteInt × Path Alphabet) : Path ℝ := fun h => (y.2 h).2.1
  let radius : ProcessLaw ℝ := haar.map (magnitude ∘ model)
  have hmagnitude : Continuous magnitude :=
    continuous_pi fun h => ((continuous_apply h).comp continuous_snd).snd.fst
  have hmodel : Measurable model :=
    measurable_id.prodMk (residueObservation_measurable J a)
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (tendsto_atTop.mp hlim.1 (b : ℕ)).mono fun _ hj => hj
  have hfull := (GeneralModulus.canonicalLimit f hf hmul ha).comp hN
  change Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
    ((n : ProfiniteInt), integerObservation f J a (N j) n))) atTop (𝓝 (haar.map model)) at hfull
  have hrad := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hfull hmagnitude
  rw [probability_map_comp haar hmodel hmagnitude.measurable] at hrad
  simp_rw [probability_map_comp _ (measurable_of_countable _) hmagnitude.measurable] at hrad
  -- This extension makes the normalized magnitude equal to one at nonpositive sites.
  let rows (j : ℕ) (i : ℤ) : ℂ := if 0 < i then extend f i else (Real.exp (c j) : ℂ)
  have hrows : IsShiftLimitAlong rows N μ :=
    (ShiftLimits.isShiftLimitAlong_iff_agree_on_prefix (fun _ => extend f) rows N μ
      (fun j i hi => by simp [rows, Int.zero_lt_one.trans_le hi.1])).mp hlim
  have hrow (j : ℕ) :
      magnitude ∘ (fun n : ℕ => ((n : ProfiniteInt), integerObservation f J a (N j) n)) =
        normalizedModulus (c j) ∘ shiftedRow (rows j) := by
    funext n h
    let i : ℤ := (n : ℤ) + h
    change extend (fun m => Real.exp (-c j) * ‖f m‖) i = Real.exp (-c j) * ‖rows j i‖
    by_cases hi : 0 < i
    · simp [rows, ShiftSpec.extend, hi]
    · simp only [rows, hi, ite_false, ShiftSpec.extend, dite_false, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hnorm (j : ℕ) : Measurable (normalizedModulus (c j)) :=
    (continuous_pi fun h => continuous_const.mul (continuous_apply h).norm).measurable
  have hnormalized : Tendsto
      (fun j => (empiricalLaw (rows j) (N j)).map (normalizedModulus (c j)))
      atTop (𝓝 radius) := by
    simpa only [radius, hrow, ShiftLimits.ProcessSpec.empiricalLaw,
      probability_map_comp _ (measurable_of_countable _) (hnorm _)] using hrad
  have hpos : (radius : Measure (Path ℝ)) {x | 0 < x 0} ≠ 0 := by
    change ((haar.map (magnitude ∘ model)) : Measure (Path ℝ)) {x | 0 < x 0} ≠ 0
    rw [ProbabilityMeasure.map_apply' _ (hmagnitude.measurable.comp hmodel).aemeasurable
      (isOpen_lt continuous_const (continuous_apply (0 : ℤ))).measurableSet]
    have hpre : (magnitude ∘ model) ⁻¹' {x | 0 < x 0} =
        {z | residueCorrection J (translate 0 z) ≠ 0} := by
      ext z
      change (0 < ‖residueCorrection J (translate 0 z)‖ *
        RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights a) (translate 0 z)) ↔ _
      rw [mul_pos_iff_of_pos_right (unmaskedRadiusPos _ _ _), norm_pos_iff]
      rfl
    rw [hpre]
    have hd := CorrectionLimit.liveDensity (badPrimes f) J (canonicalCorrectionConditions f hf) ha.1
    intro hz
    have hz' : residueHaar.real {z | residueCorrection J (translate 0 z) ≠ 0} = 0 := by
      change residueHaar {z | residueCorrection J (translate 0 z) ≠ 0} = 0 at hz
      simp [Measure.real, hz]
    rw [(hd.2 0).1] at hz'
    exact hd.1.ne' hz'
  exact finiteCentreLimit (fun j => empiricalLaw (rows j) (N j)) c radius μ hnormalized hpos
    hrows.2 hnz

end
end ComplexShiftLimits.GeneralRadius
