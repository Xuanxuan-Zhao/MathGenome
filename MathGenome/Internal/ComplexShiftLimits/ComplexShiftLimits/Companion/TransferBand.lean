import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.TransferBand
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.JointPrediction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.LargePrimeRows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.LargePrimeBlocks
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.SmallPrimeRows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.MarkedRowDescent
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.Companion.TransferBand

open OrdinaryV89 (K ProfiniteInt CubeTuple)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineRecords (Factors)
open OrdinaryV89.AffineSmallRowsSpec (blockSlots baseDensity)
open OrdinaryV89.AffineCubeCounts (cubesAtBase)
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position conjugateAt)
open TwoScaleDataSpec
open MarkedRowDescentSpec (markedMean)

open private slots_apply extend_bounded
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineSmallRows
open private blockMoment_bounds
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeBlocks
open private smallPrimeBounds
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRowDescent
open private rowNorm projected_properties row_integrable marked_bound marked_measurable
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.MarkedRowDescent

noncomputable section

variable {k : ℕ} {v : Factors k} {A : Model v} {d₀ : ℕ+} {B : ℕ}
  {Aux : Type} [MeasurableSpace Aux] {P J : ℕ+} {ν : Measure Aux}

private def markedBlock (e : K ≃ᵐ Circle) (D : VectorPrediction A d₀ B P J ν)
    (hk : 0 < k) (r : Nat.Primes) (b : Fin J.val) (x : Sample k Aux) : ℂ :=
  markedMean e A ⟨0, hk⟩ P ⟨r.val, r.property.pos⟩ (b.val * P.val) x.1
    (zeroExtendWord (firstBlock D hk x b))

/-- Regroup a marked cube sum by its empty vertex, retaining the base
letter even when another vertex has the same position. -/
private theorem markedBlock_eq (e : K ≃ᵐ Circle) (D : VectorPrediction A d₀ B P J ν)
    (hk : 0 < k) (r : Nat.Primes) (b : Fin J.val) (x : Sample k Aux) :
    let _ : NeZero r.val := ⟨r.property.ne_zero⟩
    letI := Classical.propDecidable
    markedBlock e D hk r b x = ((r.val : ℂ) / (P.val : ℂ)) *
      ∑ j : Fin P.val, if ProfiniteInt.Divides r.val
        (A.prefixModel.z x.1 + ((blockSlots P J (b, j)).val : ProfiniteInt)) then
        replacedDensity e D hk x (blockSlots P J (b, j)) else 0 := by
  classical
  dsimp only
  let _ : NeZero r.val := ⟨r.property.ne_zero⟩
  let a := b.val * P.val
  let valid (i : ℤ) := ProfiniteInt.Divides r.val
    (A.prefixModel.z x.1 + (a : ProfiniteInt) + (i : ProfiniteInt))
  let Z (i : ℤ) := ArrayProjectionSpec.shiftedProjectedReading e A ⟨0, hk⟩ ((a : ℤ) + i) x.1
  let f := firstBlock D hk x b
  let terms (c : CubeTuple k) : ℂ :=
    ∏ ω ∈ (Finset.univ : Finset (CubeVertex k)).erase ∅,
      conjugateAt ω (zeroExtendWord f (position c.1 c.2 ω))
  let summand (c : CubeTuple k) : ℂ :=
    if valid c.1 then (r.val : ℂ) * (Z c.1 * terms c) else 0
  let C := OrdinaryV89.cubes k P.val
  have hbase (c : CubeTuple k) (hc : c ∈ C) :
      0 ≤ c.1 ∧ c.1 < (P.val : ℤ) := by
    obtain ⟨i, h⟩ := c
    simpa [position] using (OrdinaryV89.mem_cubes.mp hc) (∅ : CubeVertex k)
  let site (c : CubeTuple k) : Fin P.val :=
    if h : 0 ≤ c.1 ∧ c.1 < (P.val : ℤ) then
      ⟨c.1.toNat, by omega⟩ else ⟨0, P.property⟩
  have hfiber (j : Fin P.val) :
      C.filter (fun c => site c = j) = cubesAtBase k P.val (j.val : ℤ) := by
    ext c
    simp only [cubesAtBase, Finset.mem_filter]
    change c ∈ C ∧ site c = j ↔ c ∈ C ∧ c.1 = (j.val : ℤ)
    rw [and_congr_right_iff]
    intro hc
    simp only [site, dite_eq_left (hbase c hc), Fin.ext_iff]
    have := (hbase c hc).1
    omega
  have hmark : markedBlock e D hk r b x = (∑ c ∈ C, summand c) / (C.card : ℂ) := by
    unfold markedBlock markedMean
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    change (if valid c.1 then _ else _) = summand c
    by_cases hc : valid c.1
    · simp only [summand, ite_eq_left hc]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : CubeVertex k))]
      simp only [ite_true]
      congr 1
      apply Finset.prod_congr rfl
      intro ω hω
      rw [ite_eq_right (Finset.ne_of_mem_erase hω)]
    · simp [summand, hc]
  have hslot (j : Fin P.val) : (blockSlots P J (b, j)).val = a + j.val :=
    congrArg Fin.val (slots_apply P J b j)
  have hterm (j : Fin P.val) :
      ((r.val : ℂ) / (P.val : ℂ)) *
        (if ProfiniteInt.Divides r.val
          (A.prefixModel.z x.1 + ((blockSlots P J (b, j)).val : ProfiniteInt)) then
          replacedDensity e D hk x (blockSlots P J (b, j)) else 0) =
        (∑ c ∈ cubesAtBase k P.val (j.val : ℤ), summand c) / (C.card : ℂ) := by
    have hz : A.prefixModel.z x.1 + ((blockSlots P J (b, j)).val : ProfiniteInt) =
        A.prefixModel.z x.1 + (a : ProfiniteInt) + ((j.val : ℤ) : ProfiniteInt) := by
      rw [hslot]
      push_cast
      rw [add_assoc]
    rw [hz]
    change _ * (if valid (j.val : ℤ) then _ else _) = _
    have hsum : (∑ c ∈ cubesAtBase k P.val (j.val : ℤ), summand c) =
        (if valid (j.val : ℤ) then (r.val : ℂ) * Z j.val else 0) *
          ∑ c ∈ cubesAtBase k P.val (j.val : ℤ), terms c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      have hi := (Finset.mem_filter.mp hc).2
      simp only [summand, hi]
      split <;> ring
    rw [hsum]
    by_cases hj : valid (j.val : ℤ)
    · simp only [ite_eq_left hj]
      unfold replacedDensity
      rw [Equiv.symm_apply_apply]
      unfold baseDensity
      have hZ : ArrayProjectionSpec.shiftedProjectedReading e A ⟨0, hk⟩
          ((blockSlots P J (b, j)).val : ℤ) x.1 = Z j.val := by
        rw [hslot]
        simp [Z]
      rw [hZ]
      change (r.val : ℂ) / (P.val : ℂ) *
        ((P.val : ℂ) / (C.card : ℂ) * Z j.val *
          ∑ c ∈ cubesAtBase k P.val (j.val : ℤ), terms c) = _
      have hp : (P.val : ℂ) ≠ 0 := by exact_mod_cast P.property.ne'
      simp only [div_eq_mul_inv]
      calc
        _ = ((P.val : ℂ)⁻¹ * (P.val : ℂ)) *
            ((r.val : ℂ) * Z j.val *
              (∑ c ∈ cubesAtBase k P.val (j.val : ℤ), terms c) * (C.card : ℂ)⁻¹) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hp, one_mul]
    · simp [hj]
  rw [hmark, Finset.mul_sum]
  simp_rw [hterm, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  rw [← Finset.sum_fiberwise C site summand]
  simp only [hfiber]

private theorem row_eq_blockMean (e : K ≃ᵐ Circle) (D : VectorPrediction A d₀ B P J ν)
    (hk : 0 < k) (r : Nat.Primes) (x : Sample k Aux) :
    rowMean ℂ P J r (A.prefixModel.z x.1) (replacedDensity e D hk x) =
      (1 / (J.val : ℂ)) * ∑ b : Fin J.val, markedBlock e D hk r b x := by
  classical
  unfold rowMean OrdinaryV89.AffinePredictionSpec.rowMean
    OrdinaryV89.CodingRowsSpec.rowAverage OrdinaryV89.CodingRowsSpec.rowIndices
  rw [Finset.sum_filter, ← (blockSlots P J).sum_comp, Fintype.sum_prod_type]
  simp_rw [markedBlock_eq e D hk r, ← Finset.mul_sum, ← mul_assoc]
  have hp : (P.val : ℂ) ≠ 0 := by exact_mod_cast P.property.ne'
  have hj : (J.val : ℂ) ≠ 0 := by exact_mod_cast J.property.ne'
  have hcoeff : (r.val : ℂ) / ((P * J).val : ℂ) =
      (1 / (J.val : ℂ)) * ((r.val : ℂ) / (P.val : ℂ)) := by
    change (r.val : ℂ) / ((P.val * J.val : ℕ) : ℂ) = _
    push_cast
    field_simp
  rw [hcoeff]

private theorem blockLetters_measurable (D : VectorPrediction A d₀ B P J ν)
    (hk : 0 < k) (b : Fin J.val) (i : ℤ) :
    AEMeasurable (fun x => zeroExtendWord (firstBlock D hk x b) i) (law A P ν) := by
  unfold zeroExtendWord OrdinaryV89.AffinePredictionSpec.zeroExtendWord
  split
  · split
    · exact (show NullMeasurable _ (law A P ν) from
        OrdinaryV89.AffinePrediction.word_measurable D _ _).aemeasurable
    · exact aemeasurable_const
  · exact aemeasurable_const

private theorem markedBlock_integrable (e : K ≃ᵐ Circle) (D : VectorPrediction A d₀ B P J ν)
    (hk : 2 ≤ k) (hB : AdmissibleB B) (r : Nat.Primes) (hr : r ∈ smallPrimes B P)
    (b : Fin J.val) : Integrable (markedBlock e D (by omega) r b) (law A P ν) := by
  let _ := D.context.auxiliary_probability
  let j : Fin k := ⟨0, by omega⟩
  let r' : ℕ+ := ⟨r.val, r.property.pos⟩
  let a := b.val * P.val
  let G := fun x => zeroExtendWord (firstBlock D (by omega) x b)
  obtain ⟨C, _, bound⟩ := marked_bound k hk
  have hf := OrdinaryV89.AffinePrediction.law_fst D.context
  have hrow : Integrable (rowNorm e A j P r' a) (Measure.map Prod.fst (law A P ν)) :=
    hf.map_eq.symm ▸ row_integrable e A j hk P r' a
  refine ((hrow.comp_measurable hf.measurable).const_mul C).mono'
    (marked_measurable e A j ν P r' a (blockLetters_measurable D (by omega) b)).aestronglyMeasurable ?_
  filter_upwards [hf.quasiMeasurePreserving.ae (projected_properties e A j (cutoff P)).2]
    with x hx
  exact bound e A j P r' (smallPrimeBounds hB hr).1 a x.1 (G x) (fun i _ _ => hx _)
    (fun i _ _ => extend_bounded (fun _ => D.decode_bounded _ _ _ _) i)

private theorem integral_average_bound {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Finset ι) (F : ι → Ω → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ i ∈ I, Integrable (F i) μ) (h : ∀ i ∈ I, ‖∫ x, F i x ∂μ‖ ≤ L) :
    ‖∫ x, (1 / (I.card : ℂ)) * ∑ i ∈ I, F i x ∂μ‖ ≤ L := by
  rw [integral_const_mul, integral_finsetSum I hF, norm_mul, norm_div, norm_one,
    Complex.norm_natCast]
  calc
    _ ≤ (1 / (I.card : ℝ)) * ∑ _i ∈ I, L :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum h)) (by positivity)
    _ ≤ L := by
      by_cases hI : I.card = 0
      · simpa [hI] using hL
      · simp [hI]

private theorem smallRows_bound (e : K ≃ᵐ Circle) (D : VectorPrediction A d₀ B P J ν)
    (hk : 2 ≤ k) (hB : AdmissibleB B) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ r ∈ smallPrimes B P, ∀ b : Fin J.val,
      (∫ x, ‖markedBlock e D (by omega) r b x‖ ∂law A P ν) ≤ L) :
    ‖∫ x, primeMean ℂ (smallPrimes B P) (fun r =>
        rowMean ℂ P J r (A.prefixModel.z x.1) (replacedDensity e D (by omega) x))
        ∂law A P ν‖ ≤ L := by
  simp_rw [row_eq_blockMean e D (by omega), primeMean, OrdinaryV89.AffinePredictionSpec.primeMean]
  apply integral_average_bound _ _ L hL
  · intro r hr
    exact (integrable_finsetSum Finset.univ fun b _ =>
      markedBlock_integrable e D hk hB r hr b).const_mul _
  · intro r hr
    simpa only [Finset.card_univ, Fintype.card_fin] using
      integral_average_bound Finset.univ (markedBlock e D (by omega) r) L hL
        (fun b _ => markedBlock_integrable e D hk hB r hr b)
        (fun b _ => (norm_integral_le_integral_norm _).trans (h r hr b))

private theorem liminf_le_of_row_approximation {T : ℕ → ℝ} {S : ℕ → ℂ} {L : ℝ}
    (hT : ∀ n, 0 ≤ T n) (hS : ∀ n, ‖S n‖ ≤ L)
    (herr : Tendsto (fun n => (T n : ℂ) - S n) atTop (𝓝 0)) :
    liminf T atTop ≤ L := by
  apply liminf_le_of_le (isBoundedUnder_of ⟨0, hT⟩)
  intro a ha
  have hnorm : Tendsto (fun n => ‖(T n : ℂ) - S n‖) atTop (𝓝 0) := by simpa using herr.norm
  apply le_of_tendsto_of_tendsto (f := fun _ : ℕ => a)
    (g := fun n => L + ‖(T n : ℂ) - S n‖) tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := L)).add hnorm)
  filter_upwards [ha] with n hn
  calc
    a ≤ T n := hn
    _ = ‖(T n : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (hT n)]
    _ = ‖S n + ((T n : ℂ) - S n)‖ := by rw [add_sub_cancel]
    _ ≤ ‖S n‖ + ‖(T n : ℂ) - S n‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_left (hS n) _

set_option maxHeartbeats 1000000 in
theorem transferBand : TransferBandSpec.transferBandStatement := by
  intro k hk
  obtain ⟨C₁, C₂, hC₁, hC₂, hmarked⟩ := MarkedRowDescent.expectedMarkedBound k hk
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro h d₀ hInj hZero
  obtain ⟨C, _, hC, hlarge⟩ := LargePrimeBlocks.largePrimeBlocks hk h d₀ hInj hZero
  refine ⟨C, hC, ?_⟩
  intro v e A d γ hshifts hperiod hγ hγ₀
  have hγpos := norm_pos_iff.mpr hγ₀
  refine ⟨by positivity, ?_⟩
  intro B hB m hm hmB
  obtain ⟨P, J, W, M, success⟩ := JointPrediction.jointPrediction e A d.period B hB
  let Aux := fun n => (W n).Aux
  let _ : ∀ n, MeasurableSpace (Aux n) := fun n => (W n).auxiliarySpace
  let ν : ∀ n, Measure (Aux n) := fun n => (W n).auxiliaryLaw
  let D : ∀ n, VectorPrediction A d.period B (P n) (J n) (ν n) := fun n => (W n).vector
  have hlow := LargePrimeRows.lowerCorrelation e A d B Aux P J ν D M γ hγ success
  have hmoment := ((hlarge A d hshifts hperiod).2 D γ hγ₀ success.2.1 hlow).2
  let X := A.prefixModel.toPrefixData.expectation
    ⟨(B : ℝ), Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 64) hB.1)⟩
    (fun y => CubeWindowsSpec.blockGowersValue k m
      (fun i => ArrayProjectionSpec.shiftedReading e A ⟨0, by omega⟩ i y))
  let L := C₁ * (4 * X + C₂ * (m : ℝ) / (B : ℝ)) ^ ((2 ^ k : ℝ)⁻¹)
  have hL : 0 ≤ L := mul_nonneg hC₁.le (Real.rpow_nonneg (by
    have hX : 0 ≤ X := integral_nonneg fun _ =>
      Real.rpow_nonneg
        (LocalUniformity.Box.intervalCube_nonneg (OrdinaryV89.blockInterval m) _
          (by omega : 0 < k)).2 _
    positivity) _)
  refine hmoment.trans (liminf_le_of_row_approximation
    (fun n => (blockMoment_bounds (D n) (by omega) (2 ^ k)).1) ?_
    (SmallPrimeRows.smallPrimeRows hk e D M success))
  intro n
  let _ : IsProbabilityMeasure (ν n) := (D n).context.auxiliary_probability
  apply smallRows_bound e (D n) hk hB L hL
  intro r hr b
  exact hmarked e A (ν n) B (P n) (J n) r b hB hr m hm hmB
    (fun x => zeroExtendWord (firstBlock (D n) (by omega) x b))
    (blockLetters_measurable (D n) (by omega) b)
    (ae_of_all _ fun x i _ _ => extend_bounded (fun _ => (D n).decode_bounded _ _ _ _) i)

end

end ComplexShiftLimits.Companion.TransferBand
