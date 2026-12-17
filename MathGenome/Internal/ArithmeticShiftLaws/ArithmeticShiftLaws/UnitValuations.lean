import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UnitValuations
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueQuotient
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

namespace ArithmeticShiftLaws.UnitValuations

open ResidueSpecs UnitValuationsSpec
open OrdinaryV89 (PrimeIntegers)
open private unitPart_apply unitPart_mul from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueQuotient

noncomputable section

local instance : MeasurableSpace profiniteIntValueˣ := borel _
local instance : BorelSpace profiniteIntValueˣ := ⟨rfl⟩

abbrev unitHaar := UnitValuationsSpec.unitHaar

local instance : IsProbabilityMeasure unitHaar := by
  let K : PositiveCompacts profiniteIntValueˣ := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  exact ⟨Measure.haarMeasure_self (K₀ := K)⟩

local instance : unitHaar.IsMulLeftInvariant := by
  unfold unitHaar UnitValuationsSpec.unitHaar
  infer_instance

local instance : SecondCountableTopology profiniteIntValue := by
  change SecondCountableTopology ((p : Nat.Primes) → PrimeIntegers p)
  infer_instance

local instance : SecondCountableTopology profiniteIntValueᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.secondCountableTopology

local instance : SecondCountableTopology profiniteIntValueˣ :=
  Units.isEmbedding_embedProduct.secondCountableTopology

private abbrev valuations (z : profiniteIntValue) (p : Nat.Primes) := valuationValue p z
private abbrev τ := ResidueQuotientSpec.unitPart

private theorem measurableValuations : Measurable valuations :=
  Measurable.of_eval ComplexShiftLimits.measurableValuation

private theorem measurableUnitPart : Measurable τ := ResidueQuotient.unitPartMeasurable

private theorem valuationTail (p : Nat.Primes) (k : ℕ) :
    haarValue {z | k ≤ valuationValue p z} = ((p.val : ℝ≥0∞)⁻¹) ^ k := by
  have hsets : {z | k ≤ valuationValue p z} =ᵐ[haarValue] {z | dividesValue (p.val ^ k) z} := by
    filter_upwards [ResidueQuotient.coordinatesNonzero] with z hz
    apply propext
    change _ ↔ ComplexShiftLimits.ResidueSpec.residue (p.val ^ k) z = 0
    rw [← ComplexShiftLimits.leExtendedValuationIffResidueZero p z k,
      ComplexShiftLimits.extendedValuationOfNonzero p z (hz p)]
    norm_cast
  rw [measure_congr hsets]
  have h := ResidueQuotient.affineClassMass (p.val ^ k) 0
  simp only [Int.cast_zero, Nat.cast_pow] at h
  rw [← ENNReal.inv_pow]
  exact h

theorem valuationLaw : valuationLawStatement := by
  refine ⟨?_, ?_⟩
  · classical
    apply ResidueLimits.primeCoordinateLaws.1.comp
      (fun p (x : PrimeIntegers p) => x.valuation)
    intro p
    have h := (ComplexShiftLimits.measurableValuation p).comp
      (measurable_update (0 : profiniteIntValue) (a := p))
    simpa only [Function.comp_def, valuationValue, ComplexShiftLimits.ResidueSpec.valuation,
      Function.update_self] using h
  · intro p k
    let A (n : ℕ) : Set profiniteIntValue := {z | n ≤ valuationValue p z}
    have hA (n : ℕ) : MeasurableSet (A n) :=
      (ComplexShiftLimits.measurableValuation p) (t := Ici n) (measurableSet_Ici)
    have hpre : valuationValue p ⁻¹' ({k} : Set ℕ) = A k \ A (k + 1) := by
      ext z
      change valuationValue p z = k ↔ k ≤ valuationValue p z ∧ ¬ k + 1 ≤ valuationValue p z
      omega
    rw [Measure.map_apply (ComplexShiftLimits.measurableValuation p) (measurableSet_singleton _),
      hpre, measure_sdiff (by intro z hz; exact Nat.le_trans (Nat.le_succ k) hz)
        (hA (k + 1)).nullMeasurableSet (measure_ne_top _ _)]
    change haarValue {z | k ≤ valuationValue p z} -
      haarValue {z | k + 1 ≤ valuationValue p z} = _
    rw [valuationTail, valuationTail, pow_succ',
      ENNReal.sub_mul (fun _ _ => ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by
        exact_mod_cast p.prop.ne_zero))), one_mul]

private theorem unitMulPreserving (a : profiniteIntValueˣ) :
    MeasurePreserving (fun z => (a : profiniteIntValue) * z) haarValue haarValue := by
  have hm : Measurable (fun z => (a : profiniteIntValue) * z) :=
    (continuous_const.mul continuous_id).measurable
  refine ⟨hm, (ResidueLimits.uniformResidues.2.2 _).2 ?_⟩
  intro q hq b
  let u : (ZMod q)ˣ := Units.map (residueValue q).toMonoidHom a
  rw [Measure.map_apply hm (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber q b).1.measurableSet]
  have hpre : (fun z => (a : profiniteIntValue) * z) ⁻¹' {z | residueValue q z = b} =
      {z | residueValue q z = (↑u⁻¹ : ZMod q) * b} := by
    ext z
    change residueValue q ((a : profiniteIntValue) * z) = b ↔ _
    rw [map_mul]
    change (↑u : ZMod q) * residueValue q z = b ↔
      residueValue q z = (↑u⁻¹ : ZMod q) * b
    constructor
    · intro h
      rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
    · intro h
      rw [h, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hpre]
  exact (ResidueLimits.uniformResidues.2.2 haarValue).1 rfl q _

private theorem unitValuation (a : profiniteIntValueˣ) (p : Nat.Primes) :
    ((a : profiniteIntValue) p).valuation = 0 := by
  let u : (PrimeIntegers p)ˣ := MulEquiv.piUnits a p
  have h := PadicInt.valuation_mul (Units.ne_zero u) (Units.ne_zero u⁻¹)
  rw [Units.mul_inv, PadicInt.valuation_one] at h
  exact Nat.eq_zero_of_add_eq_zero_right h.symm

private theorem unitPartOfUnit (a : profiniteIntValueˣ) : τ (a : profiniteIntValue) = a := by
  apply Units.ext
  funext p
  let u : (PrimeIntegers p)ˣ := MulEquiv.piUnits a p
  rw [unitPart_apply _ _ (Units.ne_zero u)]
  have h := PadicInt.unitCoeff_spec (Units.ne_zero u)
  change (a : profiniteIntValue) p = _ at h
  have hv : (u : PrimeIntegers p).valuation = 0 := unitValuation a p
  rw [hv, pow_zero, mul_one] at h
  exact h.symm

private theorem valuationsUnitMul (a : profiniteIntValueˣ) (z : profiniteIntValue) :
    valuations ((a : profiniteIntValue) * z) = valuations z := by
  funext p
  let u : (PrimeIntegers p)ˣ := MulEquiv.piUnits a p
  change ((a : profiniteIntValue) p * z p).valuation = (z p).valuation
  by_cases hz : z p = 0
  · rw [hz, mul_zero]
  · change ((u : PrimeIntegers p) * z p).valuation = (z p).valuation
    have hv : (u : PrimeIntegers p).valuation = 0 := unitValuation a p
    rw [PadicInt.valuation_mul (Units.ne_zero u) hz, hv, zero_add]

private theorem unitPartUnitMul (a : profiniteIntValueˣ) :
    ∀ᵐ z ∂haarValue, τ ((a : profiniteIntValue) * z) = a * τ z := by
  filter_upwards [ResidueQuotient.coordinatesNonzero] with z hz
  have ha (p : Nat.Primes) : (a : profiniteIntValue) p ≠ 0 :=
    Units.ne_zero (MulEquiv.piUnits a p)
  exact (unitPart_mul (a : profiniteIntValue) z ha hz).trans
    (congrArg (· * τ z) (unitPartOfUnit a))

private theorem restrictedUnitLaw (A : Set (Nat.Primes → ℕ)) (hA : MeasurableSet A) :
    (haarValue.restrict (valuations ⁻¹' A)).map τ =
      haarValue (valuations ⁻¹' A) • unitHaar := by
  let S := valuations ⁻¹' A
  let ν := haarValue.restrict S
  let θ := ν.map τ
  let : IsFiniteMeasure θ := Measure.isFiniteMeasure_map _ _
  have hν (a : profiniteIntValueˣ) :
      ν.map (fun z => (a : profiniteIntValue) * z) = ν := by
    have h := unitMulPreserving a
    have hpre : (fun z => (a : profiniteIntValue) * z) ⁻¹' S = S := by
      ext z
      change valuations ((a : profiniteIntValue) * z) ∈ A ↔ valuations z ∈ A
      rw [valuationsUnitMul]
    change Measure.map _ (haarValue.restrict S) = haarValue.restrict S
    calc
      _ = Measure.map _ (haarValue.restrict ((fun z => (a : profiniteIntValue) * z) ⁻¹' S)) :=
        congrArg (fun T => Measure.map _ (haarValue.restrict T)) hpre.symm
      _ = _ := by rw [← Measure.restrict_map h.measurable (measurableValuations hA), h.map_eq]
  let : θ.IsMulLeftInvariant := ⟨fun a => by
    have ha := unitMulPreserving a
    have hm : Measurable (a * ·) := (continuous_const.mul continuous_id).measurable
    change θ.map (a * ·) = θ
    rw [Measure.map_map hm measurableUnitPart]
    have heq : (a * ·) ∘ τ =ᵐ[ν] τ ∘ (fun z => (a : profiniteIntValue) * z) :=
      (ae_restrict_of_ae (unitPartUnitMul a)).mono fun z hz => hz.symm
    rw [Measure.map_congr heq, ← Measure.map_map measurableUnitPart ha.measurable, hν]⟩
  have h := Measure.haarMeasure_unique θ
    (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts profiniteIntValueˣ)
  change θ = θ univ • unitHaar at h
  refine h.trans ?_
  change (ν.map τ) univ • unitHaar = _
  rw [Measure.map_apply measurableUnitPart MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]

theorem jointUnitValuationLaw : jointUnitValuationLawStatement := by
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply (measurableValuations.prodMk measurableUnitPart) (hA.prod hB),
    Measure.prod_prod, Measure.map_apply measurableValuations hA]
  have h := congrArg (fun μ : Measure profiniteIntValueˣ => μ B) (restrictedUnitLaw A hA)
  rw [Measure.map_apply measurableUnitPart hB, Measure.restrict_apply (measurableUnitPart hB),
    Measure.smul_apply, smul_eq_mul] at h
  rw [← h]
  congr 1
  ext z
  exact and_comm

private theorem positionMeasureNeZero {C : ℝ} (hC : 0 < C) :
    (volume : Measure ℝ).restrict (Ioo 0 C) ≠ 0 := by
  intro e
  have hz := congrArg (fun μ : Measure ℝ => μ univ) e
  simp [Real.volume_Ioo, hC.not_ge] at hz

private theorem removePosition {S : Type} [MeasurableSpace S] [StandardBorelSpace S]
    (C : ℝ) (hC : 0 < C) (f : profiniteIntValue × ℝ → S) (hf : Measurable f)
    (h : ∀ l : ℝ, 0 < l → ∀ᵐ x ∂haarValue.prod (volume.restrict (Ioo 0 C)),
      l * x.2 ∈ Ioo 0 C → f x = f (x.1, l * x.2)) :
    ∃ t : ℝ, ∀ᵐ x ∂haarValue.prod (volume.restrict (Ioo 0 C)), f x = f (x.1, t) := by
  let I := Ioo (0 : ℝ) C
  let ρ := (volume : Measure ℝ).restrict I
  let μ := haarValue.prod ρ
  let : NeZero ρ := ⟨positionMeasureNeZero hC⟩
  let P (l : ℝ) (x : profiniteIntValue × ℝ) :=
    0 < l → l * x.2 ∈ I → f x = f (x.1, l * x.2)
  have hP : MeasurableSet {y : ℝ × (profiniteIntValue × ℝ) | P y.1 y.2} := by
    apply (measurableSet_Ioi.preimage measurable_fst).imp
    apply (measurableSet_Ioo.preimage (show Measurable (fun y : ℝ × (profiniteIntValue × ℝ) =>
      y.1 * y.2.2) by fun_prop)).imp
    exact measurableSet_eq_fun (hf.comp measurable_snd) (hf.comp (by fun_prop))
  have hs : ∀ᵐ x ∂μ, ∀ᵐ l ∂(volume : Measure ℝ), P l x :=
    (Measure.ae_ae_comm hP).1 (ae_of_all _ fun l => by
      by_cases hl : 0 < l
      · exact (h l hl).mono (fun _ hx _ => hx)
      · exact ae_of_all _ fun _ hh => (hl hh).elim)
  have hxI : ∀ᵐ x ∂μ, x.2 ∈ I :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  have ht : ∀ᵐ x ∂μ, ∀ᵐ t ∂ρ, f x = f (x.1, t) := by
    filter_upwards [hs, hxI] with x hx hxmem
    have hpos : 0 < x.2 := hxmem.1
    have hd := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (inv_ne_zero hpos.ne')).ae hx
    have hd' : ∀ᵐ t ∂ρ, P (x.2⁻¹ * t) x := ae_restrict_of_ae hd
    filter_upwards [hd', ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t hPt htI
    have htpos : 0 < t := htI.1
    have he : (x.2⁻¹ * t) * x.2 = t := by
      rw [mul_rotate, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    have hscaled : (x.2⁻¹ * t) * x.2 ∈ I := by rw [he]; exact htI
    exact (hPt (mul_pos (inv_pos.mpr hpos) htpos) hscaled).trans
      (congrArg (fun v => f (x.1, v)) he)
  have hQ : MeasurableSet {y : (profiniteIntValue × ℝ) × ℝ |
      f y.1 = f (y.1.1, y.2)} :=
    measurableSet_eq_fun (hf.comp measurable_fst) (hf.comp (by fun_prop))
  exact ((Measure.ae_ae_comm hQ).1 ht).exists

private def fromValuations (v : Nat.Primes → ℕ) : profiniteIntValue :=
  fun p => (p.val : PrimeIntegers p) ^ v p

private theorem measurableFromValuations : Measurable fromValuations :=
  Measurable.of_eval fun p =>
    (measurable_of_countable (fun k : ℕ => (p.val : PrimeIntegers p) ^ k)).comp
      (measurable_pi_apply p)

private theorem reconstruct {z : profiniteIntValue} (hz : ∀ p, z p ≠ 0) :
    (τ z : profiniteIntValue) * fromValuations (valuations z) = z := by
  funext p
  change (τ z : profiniteIntValue) p * (p.val : PrimeIntegers p) ^ (z p).valuation = z p
  rw [unitPart_apply _ _ (hz p)]
  exact (PadicInt.unitCoeff_spec (hz p)).symm

private theorem removeUnits {S : Type} [MeasurableSpace S] [StandardBorelSpace S]
    (f : profiniteIntValue → S) (hf : Measurable f)
    (h : ∀ a : profiniteIntValueˣ, ∀ᵐ z ∂haarValue, f z = f ((a : profiniteIntValue) * z)) :
    ∃ g : (Nat.Primes → ℕ) → S, Measurable g ∧ ∀ᵐ z ∂haarValue, f z = g (valuations z) := by
  have hP : MeasurableSet {x : profiniteIntValueˣ × profiniteIntValue |
      f x.2 = f ((x.1 : profiniteIntValue) * x.2)} :=
    measurableSet_eq_fun (hf.comp measurable_snd)
      (hf.comp ((Units.continuous_val.measurable.comp measurable_fst).mul measurable_snd))
  have hs : ∀ᵐ (z : profiniteIntValue) ∂haarValue, ∀ᵐ (a : profiniteIntValueˣ) ∂unitHaar, f z = f ((a : profiniteIntValue) * z) :=
    (Measure.ae_ae_comm hP).1 (ae_of_all unitHaar h)
  have ht : ∀ᵐ (z : profiniteIntValue) ∂haarValue, ∀ᵐ (b : profiniteIntValueˣ) ∂unitHaar,
      f z = f ((b : profiniteIntValue) * fromValuations (valuations z)) := by
    filter_upwards [hs, ResidueQuotient.coordinatesNonzero] with z hz hnz
    have hp : MeasurePreserving (fun b => b * (τ z)⁻¹) unitHaar unitHaar := by
      simpa only [mul_comm] using measurePreserving_mul_left unitHaar (τ z)⁻¹
    filter_upwards [hp.quasiMeasurePreserving.ae hz] with b hb
    refine hb.trans (congrArg f ?_)
    calc
      (↑(b * (τ z)⁻¹) : profiniteIntValue) * z =
          (↑(b * (τ z)⁻¹) : profiniteIntValue) *
            ((τ z : profiniteIntValue) * fromValuations (valuations z)) :=
        congrArg ((↑(b * (τ z)⁻¹) : profiniteIntValue) * ·) (reconstruct hnz).symm
      _ = _ := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel_right]
  have hQ : MeasurableSet {x : profiniteIntValue × profiniteIntValueˣ |
      f x.1 = f ((x.2 : profiniteIntValue) * fromValuations (valuations x.1))} :=
    measurableSet_eq_fun (hf.comp measurable_fst) (hf.comp
      ((Units.continuous_val.measurable.comp measurable_snd).mul
        (measurableFromValuations.comp (measurableValuations.comp measurable_fst))))
  obtain ⟨b, hb⟩ := ((Measure.ae_ae_comm hQ).1 ht).exists
  exact ⟨fun v => f ((b : profiniteIntValue) * fromValuations v),
    hf.comp (measurable_const.mul measurableFromValuations), hb⟩

private theorem factorsThroughValuationsMeasurable {S : Type}
    [MeasurableSpace S] [StandardBorelSpace S] (C : ℝ) (hC : 0 < C)
    (f : profiniteIntValue × ℝ → S) (hf : Measurable f) :
    let I := Ioo (0 : ℝ) C
    let μ := haarValue.prod (volume.restrict I)
    (∀ l : ℝ, 0 < l → ∀ᵐ x ∂μ, l * x.2 ∈ I → f x = f (x.1, l * x.2)) →
    (∀ a : profiniteIntValueˣ, ∀ᵐ x ∂μ, f x = f ((a : profiniteIntValue) * x.1, x.2)) →
    ∃ g : (Nat.Primes → ℕ) → S, Measurable g ∧ ∀ᵐ x ∂μ, f x = g (valuations x.1) := by
  intro I μ hd hu
  let ρ := (volume : Measure ℝ).restrict (Ioo 0 C)
  let : NeZero ρ := ⟨positionMeasureNeZero hC⟩
  obtain ⟨t, ht⟩ := removePosition C hC f hf hd
  let f₀ (z : profiniteIntValue) := f (z, t)
  have hf₀ : Measurable f₀ := hf.comp (measurable_id.prodMk measurable_const)
  have hunit (a : profiniteIntValueˣ) :
      ∀ᵐ z ∂haarValue, f₀ z = f₀ ((a : profiniteIntValue) * z) := by
    have hp := (unitMulPreserving a).prod (MeasurePreserving.id ρ)
    have he : ∀ᵐ x ∂μ, f₀ x.1 = f₀ ((a : profiniteIntValue) * x.1) := by
      filter_upwards [ht, hu a, hp.quasiMeasurePreserving.ae ht] with x hx hy hz
      exact hx.symm.trans (hy.trans hz)
    exact (Measure.ae_ae_of_ae_prod he).mono (fun _ hx => hx.exists.choose_spec)
  obtain ⟨g, hg, he⟩ := removeUnits f₀ hf₀ hunit
  refine ⟨g, hg, ?_⟩
  have hfiber : ∀ᵐ x ∂μ, f₀ x.1 = g (valuations x.1) :=
    Measure.quasiMeasurePreserving_fst.ae he
  filter_upwards [ht, hfiber] with x hx hy
  exact hx.trans hy

theorem factorsThroughValuations : factorsThroughValuationsStatement := by
  intro S _ _ C hC f I μ hf hd hu
  let f' := hf.mk f
  have hm : Measurable f' := hf.measurable_mk
  have he : f =ᵐ[μ] f' := hf.ae_eq_mk
  have hd' (l : ℝ) (hl : 0 < l) :
      ∀ᵐ x ∂μ, l * x.2 ∈ I → f' x = f' (x.1, l * x.2) := by
    let D : Set (profiniteIntValue × ℝ) := {x | l * x.2 ∈ I}
    have hD : MeasurableSet D :=
      measurableSet_Ioo.preimage (measurable_const.mul measurable_snd)
    have hμ : μ = (haarValue.prod volume).restrict (univ ×ˢ I) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hp : QuasiMeasurePreserving
        (fun x : profiniteIntValue × ℝ => (x.1, l * x.2)) (μ.restrict D) μ := by
      have hfull : QuasiMeasurePreserving
          (fun x : profiniteIntValue × ℝ => (x.1, l * x.2))
          (haarValue.prod volume) (haarValue.prod volume) :=
        (MeasurePreserving.id haarValue).quasiMeasurePreserving.prodMap
          (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hl.ne')
      rw [hμ, Measure.restrict_restrict hD]
      exact hfull.restrict (fun x hx => ⟨mem_univ _, hx.1⟩)
    have htarget := (ae_restrict_iff' hD).mp (hp.ae he)
    filter_upwards [he, hd l hl, htarget] with x hx hy hz hxD
    exact hx.symm.trans ((hy hxD).trans (hz hxD))
  have hu' (a : profiniteIntValueˣ) :
      ∀ᵐ x ∂μ, f' x = f' ((a : profiniteIntValue) * x.1, x.2) := by
    have hp := (unitMulPreserving a).prod (MeasurePreserving.id (volume.restrict I))
    filter_upwards [he, hu a, hp.quasiMeasurePreserving.ae he] with x hx hy hz
    exact hx.symm.trans (hy.trans hz)
  obtain ⟨g, hg, hfg⟩ := factorsThroughValuationsMeasurable C hC f' hm hd' hu'
  refine ⟨g, hg, ?_⟩
  filter_upwards [he, hfg] with x hx hy
  exact hx.trans hy

end
end ArithmeticShiftLaws.UnitValuations
