import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.CodeBound
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.Coherence

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace ShiftLimits

noncomputable section

abbrev phaseResidualLaw := @CoherenceSpec.phaseResidualLaw
abbrev conditionalRotationError := @CoherenceSpec.conditionalRotationError

open private labelConditionalLaw_apply measure_label_partition from MathGenome.Internal.ShiftLimits.ShiftLimits.Words.CodeBound
open private letterEntropy_map letterEntropy_pair_le letterEntropy_comp_le symbolMeasurePreserving
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

private theorem rotateLaw_inv_rotateLaw (v : Circle) (ν : ProbabilityMeasure Circle) :
    rotateLaw v⁻¹ (rotateLaw v ν) = ν := by
  apply Subtype.ext
  change Measure.map (fun z : Circle => v⁻¹ * z)
      (Measure.map (fun z : Circle => v * z) (ν : Measure Circle)) = ν
  have hv : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
  have hi : Measurable (fun z : Circle => v⁻¹ * z) := measurable_const.mul measurable_id
  rw [Measure.map_map hi hv]
  simp only [Function.comp_def, inv_mul_cancel_left, Measure.map_id']

private theorem rotatedConditionalMixture {Ω L : Type*} [MeasurableSpace Ω]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]
    (P : ProbabilityMeasure Ω) {Z : Ω → Circle} (hZ : Measurable Z)
    {B : Ω → L} (hB : Measurable B) (c : L → Circle)
    {s : Set Circle} (hs : MeasurableSet s) :
    (∑ b, (P : Measure Ω) (B ⁻¹' {b}) *
        (rotateLaw (c b)⁻¹ (labelConditionalLaw P Z hZ B b) : Measure Circle) s) =
      (P.map (fun x => Z x * (c (B x))⁻¹) : Measure Circle) s := by
  let R : Ω → Circle := fun x => Z x * (c (B x))⁻¹
  have hR : Measurable R := hZ.mul (((measurable_of_finite c).comp hB).inv)
  rw [ProbabilityMeasure.map_apply' _ hR.aemeasurable hs,
    ← measure_label_partition (P : Measure Ω) hB (hR hs)]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : (P : Measure Ω) (B ⁻¹' {b}) = 0
  · rw [hb, zero_mul, measure_inter_null_of_null_left _ hb]
  let v := (c b)⁻¹
  have hv : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
  change _ * Measure.map (fun z : Circle => v * z)
      (labelConditionalLaw P Z hZ B b : Measure Circle) s = _
  rw [Measure.map_apply hv hs, labelConditionalLaw_apply P hZ B b hb (hv hs), mul_comm,
    cond_mul_eq_inter (hB (measurableSet_singleton b))]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, R]
  exact and_congr_right fun hx => by rw [hx, mul_comm v]

theorem conditionalLawCoherenceDiagonal :
    CoherenceSpec.conditionalLawCoherenceDiagonalStatement := by
  intro L _ _ _ α hα Γ hΓ c
  let Z : Path (Circle × L) → Circle := fun x => (x 0).1
  let B : Path (Circle × L) → L := fun x => (x 0).2
  have hZ : Measurable Z := measurable_fst.comp (measurable_pi_apply 0)
  have hB : Measurable B := measurable_snd.comp (measurable_pi_apply 0)
  let Q := Γ.map B
  let K := labelConditionalLaw Γ Z hZ B
  let Λ : L → ProbabilityMeasure Circle := fun b => rotateLaw (c b)⁻¹ (K b)
  have hΛ : AEMeasurable Λ (Q : Measure L) := (measurable_of_finite Λ).aemeasurable
  have hw (b : L) : (Q : Measure L) {b} = (Γ : Measure (Path (Circle × L))) (B ⁻¹' {b}) :=
    ProbabilityMeasure.map_apply' _ hB.aemeasurable (measurableSet_singleton b)
  obtain ⟨hmix, hgap⟩ := arcEntropy_finiteMixture_gap α hα Q Λ hΛ
  have hρ : barycentre Q Λ hΛ = phaseResidualLaw Γ c := by
    apply Subtype.ext
    apply Measure.ext
    intro s hs
    change (ArcSpec.barycentre Q Λ hΛ : Measure Circle) s = _
    rw [hmix, Measure.finsetSum_apply _ _ s]
    simp only [Measure.smul_apply, smul_eq_mul, hw]
    exact rotatedConditionalMixture Γ hZ hB c hs
  change (2 / Real.log 2) *
      (∑ b, (Q : Measure L).real {b} * arcDistance α (Λ b) (barycentre Q Λ hΛ) ^ 2) ≤
    arcEntropy α (barycentre Q Λ hΛ) - ∑ b, (Q : Measure L).real {b} * arcEntropy α (Λ b)
    at hgap
  rw [hρ] at hgap
  have hd (b : L) : arcDistance α (Λ b) (phaseResidualLaw Γ c) =
      arcDistance α (K b) (rotateLaw (c b) (phaseResidualLaw Γ c)) := by
    simpa only [Λ, rotateLaw_inv_rotateLaw] using
      arcDistance_rotate α hα (c b)⁻¹ (K b) (rotateLaw (c b) (phaseResidualLaw Γ c))
  have he (b : L) : arcEntropy α (Λ b) = arcEntropy α (K b) :=
    arc_entropy_rotate α hα (c b)⁻¹ (K b)
  simp only [measureReal_def, hw, hd, he] at hgap
  change (2 / Real.log 2) * conditionalRotationError α Γ c ≤
    arcEntropy α (phaseResidualLaw Γ c) - arcEntropyRate α (firstProcessMarginal Γ) +
      entropyRate (secondProcessMarginal Γ)
  have hgap' : (2 / Real.log 2) * conditionalRotationError α Γ c ≤
      arcEntropy α (phaseResidualLaw Γ c) - meanConditionalArcEntropy α Γ Z hZ B := hgap
  have hcode := stationaryCodeBound α hα Γ hΓ
  change arcEntropyRate α (firstProcessMarginal Γ) ≤ entropyRate (secondProcessMarginal Γ) +
    meanConditionalArcEntropy α Γ Z hZ B at hcode
  linarith

private theorem entropyRate_prod_le {L M : Type*}
    [MeasurableSpace L] [MeasurableSingletonClass L] [Finite L]
    [MeasurableSpace M] [MeasurableSingletonClass M] [Finite M]
    (P : ProcessLaw (L × M)) (hP : Stationary P) :
    entropyRate P ≤ entropyRate (firstProcessMarginal P) +
      entropyRate (secondProcessMarginal P) := by
  have h₁ := stationary_symbolCoding hP (measurable_fst : Measurable (Prod.fst : L × M → L))
  have h₂ := stationary_symbolCoding hP (measurable_snd : Measurable (Prod.snd : L × M → M))
  refine le_of_tendsto_of_tendsto' (entropyRateTendsto P hP)
    ((entropyRateTendsto (firstProcessMarginal P) h₁).add
      (entropyRateTendsto (secondProcessMarginal P) h₂)) fun n => ?_
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hfst := letterEntropy_map (symbolMeasurePreserving P
    (measurable_fst : Measurable (Prod.fst : L × M → L))) (measurable_word n)
  have hsnd := letterEntropy_map (symbolMeasurePreserving P
    (measurable_snd : Measurable (Prod.snd : L × M → M))) (measurable_word n)
  change letterEntropyBits (P : Measure (Path (L × M))) (word n) ≤
    letterEntropyBits (P.map (symbolCoding Prod.fst) : Measure (Path L)) (word n) +
      letterEntropyBits (P.map (symbolCoding Prod.snd) : Measure (Path M)) (word n)
  rw [← hfst, ← hsnd]
  let A : Path (L × M) → Fin n → L := fun x i => (x (i : ℕ)).1
  let B : Path (L × M) → Fin n → M := fun x i => (x (i : ℕ)).2
  have hA : Measurable A := measurable_pi_iff.mpr fun i =>
    measurable_fst.comp (measurable_pi_apply (↑(i : ℕ) : ℤ))
  have hB : Measurable B := measurable_pi_iff.mpr fun i =>
    measurable_snd.comp (measurable_pi_apply (↑(i : ℕ) : ℤ))
  let e : (Fin n → L) × (Fin n → M) → (Fin n → L × M) :=
    fun p i => (p.1 i, p.2 i)
  have hz : e ∘ (fun x => (A x, B x)) = word n := rfl
  calc
    _ = letterEntropyBits (P : Measure (Path (L × M))) (e ∘ (fun x => (A x, B x))) :=
      congrArg _ hz.symm
    _ ≤ letterEntropyBits (P : Measure (Path (L × M))) (fun x => (A x, B x)) :=
      letterEntropy_comp_le (P : Measure (Path (L × M))) (hA.prodMk hB) e
    _ ≤ _ := letterEntropy_pair_le (P : Measure (Path (L × M))) hA hB

theorem conditionalLawCoherence : CoherenceSpec.conditionalLawCoherenceStatement := by
  intro L M _ _ _ _ _ _ α hα Γ hΓ c d
  have hB : Stationary (secondProcessMarginal Γ) :=
    stationary_symbolCoding hΓ measurable_snd
  have hr := entropyRate_prod_le (secondProcessMarginal Γ) hB
  have hj := conditionalLawCoherenceDiagonal α hα Γ hΓ (c ∘ Prod.fst)
  have hk := conditionalLawCoherenceDiagonal α hα Γ hΓ (d ∘ Prod.snd)
  constructor
  · linarith only [hj, hr]
  · linarith only [hk, hr]

end

end ShiftLimits
