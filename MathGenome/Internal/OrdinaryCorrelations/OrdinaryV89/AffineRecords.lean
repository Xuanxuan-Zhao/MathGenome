import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidues

open MeasureTheory
open scoped BigOperators ComplexConjugate NNReal

namespace OrdinaryV89.AffineRecords

noncomputable section

namespace Definitions
abbrev Factors := OrdinaryV89.AffineRecords.Factors
abbrev Phases := OrdinaryV89.AffineRecords.Phases
abbrev Readings := OrdinaryV89.AffineRecords.Readings
abbrev Record := OrdinaryV89.AffineRecords.Record
abbrev positiveTime := @OrdinaryV89.AffineRecords.positiveTime
abbrev PositiveRecord := OrdinaryV89.AffineRecords.PositiveRecord
abbrev compactify := OrdinaryV89.AffineRecords.compactify
abbrev time := @OrdinaryV89.AffineRecords.time
abbrev scaleTime := OrdinaryV89.AffineRecords.scaleTime
abbrev phase := @OrdinaryV89.AffineRecords.phase
abbrev circleLaw := OrdinaryV89.AffineRecords.circleLaw
abbrev phaseLaw := OrdinaryV89.AffineRecords.phaseLaw
abbrev sample := @OrdinaryV89.AffineRecords.sample
abbrev finiteLaw := @OrdinaryV89.AffineRecords.finiteLaw
abbrev shiftBy := @OrdinaryV89.AffineRecords.shiftBy
abbrev shift := @OrdinaryV89.AffineRecords.shift
abbrev dilate := @OrdinaryV89.AffineRecords.dilate
abbrev reverseDilation := @OrdinaryV89.AffineRecords.reverseDilation
abbrev shiftedReading := @OrdinaryV89.AffineRecords.shiftedReading
abbrev centralReading := @OrdinaryV89.AffineRecords.centralReading
abbrev positiveRepresentative := OrdinaryV89.AffineRecords.positiveRepresentative
abbrev residueWeight := OrdinaryV89.AffineRecords.residueWeight
abbrev shiftedObservable := @OrdinaryV89.AffineRecords.shiftedObservable
abbrev shiftedAverage := @OrdinaryV89.AffineRecords.shiftedAverage

end Definitions

theorem positiveTime_measurable : AffineRecordsSpec.positiveTimeMeasurableStatement := by
  intro k
  have hm : Measurable (fun y : Record k => (y.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)

theorem sample_mem_positiveTime : AffineRecordsSpec.samplePositiveTimeStatement := by
  intro k v N n ζ hN hn
  have h : 0 < (n : ℝ) / (4 * N) := div_pos (Nat.cast_pos.mpr hn) (by positivity)
  change 0 < ((Real.toNNReal ((n : ℝ) / (4 * N)) : ℝ) /
      (1 + Real.toNNReal ((n : ℝ) / (4 * N)))) ∧ _ < 1
  rw [Real.coe_toNNReal _ h.le]
  exact ⟨div_pos h (by positivity), (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem time_sample : AffineRecordsSpec.sampleTimeStatement := by
  intro k v N n ζ hN
  let x : ℝ := (n : ℝ) / (4 * N)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  change ((Real.toNNReal x : ℝ) / (1 + Real.toNNReal x)) /
    (1 - (Real.toNNReal x : ℝ) / (1 + Real.toNNReal x)) = x
  rw [Real.coe_toNNReal _ hx]
  have hp : 0 < 1 + x := by positivity
  have he : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp; ring
  rw [he]
  field_simp

theorem measurable_sample : AffineRecordsSpec.measurableSampleStatement := by
  intro k v N
  apply measurable_from_prod_countable_right
  intro n
  simp only [sample]
  apply Measurable.prodMk measurable_const
  apply Measurable.prodMk measurable_const
  apply Measurable.prodMk measurable_id
  refine measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun a =>
    measurable_pi_iff.mpr fun b => ?_
  apply Measurable.subtype_mk
  change Measurable fun ζ : Phases k =>
    (ζ j : ℂ) * conj (v.seq j a) * zeroExtend (v.seq j) ((a : ℕ) * (n : ℤ) + b)
  exact ((Circle.measurable_coe.comp (measurable_pi_apply j)).mul_const _).mul_const _

instance : IsProbabilityMeasure circleLaw := by
  constructor
  exact Measure.haarMeasure_self

instance (k : ℕ) : IsProbabilityMeasure (phaseLaw k) := by
  unfold phaseLaw
  infer_instance

theorem finiteLaw_probability : AffineRecordsSpec.finiteLawProbabilityStatement := by
  intro k v N t _ hcut
  have hmem : 1 ∈ prefixIndices (4 * t * N) :=
    (mem_prefixIndices _ _).mpr ⟨Nat.one_pos, by exact_mod_cast hcut⟩
  let : IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (↑(prefixIndices (4 * t * N)) : Set ℕ)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn
      (prefixIndices _).finite_toSet ⟨1, hmem⟩
  unfold finiteLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sample v N).aemeasurable).2
    inferInstance

theorem residueWeight_natCast : AffineRecordsSpec.residueWeightNatStatement := by
  intro ψ d hd n hn
  have iterate (r : ℕ) (hr : 0 < r) (l : ℕ) : ψ (r + (d : ℕ) * l) = ψ r := by
    induction l with
    | zero => simp
    | succ l ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, hd _ (by omega), ih]
  have hdiv := Nat.mod_add_div n (d : ℕ)
  unfold residueWeight positiveRepresentative
  simp only [map_natCast, ZMod.val_natCast]
  split_ifs with hr
  · rw [hr, zero_add] at hdiv
    have hq : 0 < n / (d : ℕ) := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at hdiv
      omega
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [hl, Nat.mul_succ, add_comm] at hdiv
    rw [← hdiv]
    exact (iterate d d.property l).symm
  · conv_rhs => rw [← hdiv]
    exact (iterate (n % (d : ℕ)) (Nat.pos_of_ne_zero hr) (n / (d : ℕ))).symm

theorem shiftedObservable_sample : AffineRecordsSpec.shiftedObservableSampleStatement := by
  intro k v ψ d h N n ζ
  unfold shiftedObservable
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  change conj (ζ j : ℂ) * ((ζ j : ℂ) * conj (v.seq j 1) *
    zeroExtend (v.seq j) (1 * (n : ℤ) + h j)) = _
  rw [(v.completelyMultiplicative j).1, map_one, mul_one, one_mul, ← mul_assoc,
    mul_comm (conj (ζ j : ℂ)), Complex.mul_conj', Circle.norm_coe]
  simp

theorem finiteLaw_ae_positiveTime {k : ℕ} (v : Factors k) {N t : ℝ} (hN : 0 < N) :
    ∀ᵐ y ∂finiteLaw v N t, y ∈ positiveTime := by
  unfold finiteLaw
  refine (ae_map_iff (p := fun y : Record k => y ∈ positiveTime)
    (measurable_sample v N).aemeasurable positiveTime_measurable).2 ?_
  let P : Set ℕ := ↑(prefixIndices (4 * t * N))
  have hin : ∀ᵐ x ∂(ProbabilityTheory.uniformOn P).prod (phaseLaw k), x.1 ∈ P := by
    rw [ae_iff]
    have hset : {x : ℕ × Phases k | x.1 ∉ P} = Pᶜ ×ˢ Set.univ := by
      ext x
      simp
    rw [hset]
    rw [Measure.prod_prod, (ProbabilityTheory.uniformOn_eq_zero_iff
      (prefixIndices _).finite_toSet).mpr (Set.inter_compl_self P), zero_mul]
  exact hin.mono (fun x hx =>
    sample_mem_positiveTime v N x.1 x.2 hN ((mem_prefixIndices _ _).mp hx).1)

theorem continuous_residueWeight (ψ : ArithmeticSequence) (d : ℕ+) :
    Continuous (residueWeight ψ d) := by
  let : NeZero (d : ℕ) := ⟨d.property.ne'⟩
  exact (continuous_of_discreteTopology (f := ψ ∘ positiveRepresentative d)).comp
    (ProfiniteInt.continuous_residue d)

theorem continuous_shiftedObservable {k : ℕ} (ψ : ArithmeticSequence) (d : ℕ+)
    (h : Fin k → ℤ) : Continuous (shiftedObservable ψ d h) := by
  unfold shiftedObservable
  refine ((continuous_residueWeight ψ d).comp continuous_snd.fst).mul ?_
  apply continuous_finsetProd
  intro j _
  have hp : Continuous (fun y : Record k => (y.2.2.1 j : ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd.snd.fst)
  have hx : Continuous (shiftedReading j (h j) : Record k → ℂ) :=
    continuous_subtype_val.comp ((continuous_apply (h j)).comp
      ((continuous_apply (1 : ℕ+)).comp ((continuous_apply j).comp continuous_snd.snd.snd)))
  exact (Complex.continuous_conj.comp hp).mul hx

theorem shiftedAverage_eq_prefixAverage {k : ℕ} (v : Factors k)
    (ψ : ArithmeticSequence) (d : ℕ+) (h : Fin k → ℤ) (N : ℝ)
    (hd : ∀ n : ℕ, 0 < n → ψ (n + d) = ψ n) :
    shiftedAverage v ψ d h N =
      prefixAverage N (fun n => ψ n * ∏ j, zeroExtend (v.seq j) ((n : ℤ) + h j)) := by
  unfold shiftedAverage prefixAverage
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  simp only [residueWeight_natCast ψ d hd n ((mem_prefixIndices N n).mp hn).1]

end
end OrdinaryV89.AffineRecords
