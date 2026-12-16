import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CentredBand
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CentredDense
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CentredMark
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CentredDescent
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CentredDecoder
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ShiftLimits.Mixing.CentredBand

open OrdinaryV89 AffinePredictionSpec
open AffineFieldsSpec (shiftAt)
open AffineSmallRowsSpec (baseDensity blockSlots)
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (conjugateAt position)
open VaryingRecordsSpec (Model)
open CentredSpec (centrePrediction)

open private markedDensity_block markedDensity_integrable from MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CentredMark
open private extend_bounded from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineSmallRows
open private blockMoment_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeBlocks
open private prime_card_lower scale_tendsto
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePhaseAverage

noncomputable section

variable {k : ℕ} {hk : 2 ≤ k} {A : Model k hk}
  {B : ℕ} {P J : ℕ+} {Aux : Type} [MeasurableSpace Aux] {ν : Measure Aux}

variable (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A 1 B P J ν)

private abbrev blockWord (x : Sample k Aux) (b : Fin J.val) :=
  firstBlock (centrePrediction μ hμ D) (by omega) x b

private abbrev blockMarked (r : Nat.Primes) (b : Fin J.val) (x : Sample k Aux) :=
  CentredDescentSpec.markedMean A μ P ⟨r.val, r.property.pos⟩ (b.val * P.val) x.1
    (zeroExtendWord (blockWord μ hμ D x b)) false

private abbrev inRow (r : Nat.Primes) (b : Fin J.val) (j : Fin P.val) (x : Sample k Aux) : Prop :=
  letI : NeZero r.val := ⟨r.property.ne_zero⟩
  ProfiniteInt.Divides r.val (A.prefixModel.z x.1 + ((b.val * P.val + j.val : ℕ) : ProfiniteInt))

/-- Group the marked corners by their base position within the block. -/
private theorem block_identity (r : Nat.Primes) (b : Fin J.val) (x : Sample k Aux) :
    letI := Classical.propDecidable
    blockMarked μ hμ D r b x =
      (r.val : ℂ) / P.val * ∑ j : Fin P.val,
        if inRow (A := A) r b j x then
          baseDensity k P (blockWord μ hμ D x b) j
            (CentredSpec.projectedReading A μ ⟨0, by omega⟩
              (shiftAt A ((b.val * P.val + j.val : ℕ) : ℤ) x.1))
        else 0 := by
  classical
  let : NeZero r.val := ⟨r.property.ne_zero⟩
  let a := b.val * P.val
  let mark (i : ℤ) := CentredSpec.projectedReading A μ ⟨0, by omega⟩
    (shiftAt A ((a : ℤ) + i) x.1)
  let valid (i : ℤ) : Prop := ProfiniteInt.Divides r.val
    (A.prefixModel.z x.1 + (a : ProfiniteInt) + (i : ProfiniteInt))
  let tail (c : CubeTuple k) := ∏ ω ∈ (Finset.univ : Finset (CubeVertex k)).erase ∅,
    conjugateAt ω (zeroExtendWord (blockWord μ hμ D x b) (position c.1 c.2 ω))
  let term (c : CubeTuple k) : ℂ := if valid c.1 then (r.val : ℂ) * (mark c.1 * tail c) else 0
  have hbase (c : CubeTuple k) (hc : c ∈ cubes k P.val) :
      0 ≤ c.1 ∧ c.1 < (P.val : ℤ) := by
    obtain ⟨i, h⟩ := c
    simpa [position] using (mem_cubes.mp hc) (∅ : CubeVertex k)
  let site (c : CubeTuple k) : Fin P.val :=
    if h : 0 ≤ c.1 ∧ c.1 < (P.val : ℤ) then ⟨c.1.toNat, by omega⟩ else ⟨0, P.property⟩
  have hfiber (j : Fin P.val) :
      (cubes k P.val).filter (fun c => site c = j) =
        AffineCubeCounts.cubesAtBase k P.val (j.val : ℤ) := by
    ext c
    simp only [AffineCubeCounts.cubesAtBase, Finset.mem_filter, and_congr_right_iff]
    intro hc
    simp only [site, dite_eq_left (hbase c hc), Fin.ext_iff]
    have := (hbase c hc).1
    omega
  have hsplit := Finset.sum_fiberwise (cubes k P.val) site term
  simp only [hfiber] at hsplit
  have hweighted (j : Fin P.val) :
      (∑ c ∈ AffineCubeCounts.cubesAtBase k P.val (j.val : ℤ), term c) /
        ((cubes k P.val).card : ℂ) =
      (r.val : ℂ) / P.val *
        (if inRow (A := A) r b j x then
          baseDensity k P (blockWord μ hμ D x b) j
            (CentredSpec.projectedReading A μ ⟨0, by omega⟩
              (shiftAt A ((b.val * P.val + j.val : ℕ) : ℤ) x.1))
        else 0) := by
    have hv : inRow (A := A) r b j x = valid (j.val : ℤ) := by
      have hz : ((a + j.val : ℕ) : ProfiniteInt) =
          (a : ProfiniteInt) + ((j.val : ℤ) : ProfiniteInt) := by push_cast; rfl
      change ProfiniteInt.Divides r.val (_ + ((a + j.val : ℕ) : ProfiniteInt)) = _
      rw [hz, ← add_assoc]
    have ht (c) (hc : c ∈ AffineCubeCounts.cubesAtBase k P.val (j.val : ℤ)) :
        term c = if valid (j.val : ℤ) then (r.val : ℂ) * (mark j.val * tail c) else 0 := by
      dsimp only [term]
      rw [(Finset.mem_filter.mp hc).2]
    rw [Finset.sum_congr rfl ht, hv]
    by_cases hj : valid (j.val : ℤ)
    · simp only [hj, ite_true, baseDensity, ← Finset.mul_sum]
      have ha : ((a : ℤ) + j.val) = ((a + j.val : ℕ) : ℤ) := by push_cast; rfl
      rw [← ha]
      change (_ * (mark j.val * _) : ℂ) / _ = _ * (_ * mark j.val * _)
      have hp : (P.val : ℂ) ≠ 0 := by exact_mod_cast P.property.ne'
      simp only [div_eq_mul_inv]
      calc
        _ = (r.val : ℂ) * (((P.val : ℂ)⁻¹ * P.val) *
            (((cubes k P.val).card : ℂ)⁻¹ * (mark j.val * ∑ c ∈
              AffineCubeCounts.cubesAtBase k P.val (j.val : ℤ), tail c))) := by
                rw [inv_mul_cancel₀ hp, one_mul]
                ring
        _ = _ := by ring
    · simp [hj]
  change blockMarked μ hμ D r b x = _
  calc
    _ = (∑ c ∈ cubes k P.val, term c) / ((cubes k P.val).card : ℂ) := by
      unfold blockMarked CentredDescentSpec.markedMean
      dsimp only
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      change (if valid c.1 then (r.val : ℂ) * _ else 0) = term c
      have hprod :
          (∏ ω : CubeVertex k, if ω = ∅ then
              CentredProjectionSpec.removePhase false ⟨0, by omega⟩
                (shiftAt A ((a : ℤ) + c.1) x.1) (mark c.1)
            else conjugateAt ω (zeroExtendWord (blockWord μ hμ D x b)
              (position c.1 c.2 ω))) = mark c.1 * tail c := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : CubeVertex k))]
        simp only [ite_true, CentredProjectionSpec.removePhase, Bool.false_eq_true, ite_false]
        congr 1
        apply Finset.prod_congr rfl
        intro ω hω
        rw [ite_eq_right (Finset.ne_of_mem_erase hω)]
      rw [hprod]
    _ = _ := by rw [← hsplit, Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hweighted j

private theorem marked_average (x : Sample k Aux) :
    CentredMarkSpec.markedMean μ hμ D x =
      primeMean ℂ (smallPrimes B P) (fun r =>
        (1 / (J.val : ℂ)) * ∑ b : Fin J.val, blockMarked μ hμ D r b x) := by
  classical
  rw [CentredMark.block_formula μ hμ D x]
  unfold primeMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro b _
  rw [block_identity, Finset.sum_filter]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (if inRow (A := A) r b j x then _ else 0) = _
  split_ifs <;> ring

private theorem block_integrable (r : Nat.Primes) (b : Fin J.val) :
    Integrable (blockMarked μ hμ D r b) (law A P ν) := by
  classical
  let : NeZero r.val := ⟨r.property.ne_zero⟩
  change Integrable (fun x => blockMarked μ hμ D r b x) _
  simp_rw [block_identity]
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro j _
  simp_rw [← markedDensity_block μ hμ D]
  have he : MeasurableSet {x : Sample k Aux | inRow (A := A) r b j x} := by
    change MeasurableSet ((fun x : Sample k Aux => ProfiniteInt.residue r.val
      (A.prefixModel.z x.1 + ((b.val * P.val + j.val : ℕ) : ProfiniteInt))) ⁻¹' {0})
    exact ((ProfiniteInt.continuous_residue r.val).measurable.comp
      ((A.prefixModel.measurable_z.comp measurable_fst).add_const _))
      (measurableSet_singleton _)
  exact (markedDensity_integrable μ hμ D (blockSlots P J (b, j))).indicator he

private theorem block_measurable (b : Fin J.val) (i : ℤ) :
    AEMeasurable (fun x => zeroExtendWord (blockWord μ hμ D x b) i) (law A P ν) := by
  unfold zeroExtendWord
  split
  · split
    · exact (show NullMeasurable _ (law A P ν) from
        AffinePrediction.word_measurable (centrePrediction μ hμ D) _ _).aemeasurable
    · exact aemeasurable_const
  · exact aemeasurable_const

private theorem marked_average_bound (L : ℝ) (hV : (smallPrimes B P).Nonempty)
    (h : ∀ r ∈ smallPrimes B P, ∀ b : Fin J.val,
      (∫ x, ‖blockMarked μ hμ D r b x‖ ∂law A P ν) ≤ L) :
    ‖∫ x, CentredMarkSpec.markedMean μ hμ D x ∂law A P ν‖ ≤ L := by
  classical
  let V := smallPrimes B P
  simp_rw [marked_average, primeMean]
  have hb (r) (b : Fin J.val) := block_integrable μ hμ D r b
  have hr (r) : Integrable (fun x => (1 / (J.val : ℂ)) *
        ∑ b, blockMarked μ hμ D r b x) (law A P ν) :=
    (integrable_finsetSum Finset.univ fun b _ => hb r b).const_mul _
  rw [integral_const_mul, integral_finsetSum V (fun r _ => hr r)]
  calc
    _ ≤ (1 / (V.card : ℝ)) * ∑ r ∈ V, L := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
        (by positivity)
      intro r hr
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun b _ => hb r b),
        norm_mul, norm_div, norm_one, Complex.norm_natCast]
      calc
        _ ≤ (1 / (J.val : ℝ)) * ∑ _b : Fin J.val, L := by
          apply mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
            (by positivity)
          exact fun b _ => (norm_integral_le_integral_norm _).trans (h r hr b)
        _ = L := by simp [PNat.ne_zero J]
    _ = L := by simp [show V.card ≠ 0 from hV.card_ne_zero]

private theorem eventually_smallPrimes_nonempty {B : ℕ} (hB : AdmissibleB B)
    (P : ℕ → ℕ+) (hP : Tendsto (fun n => (P n).val) atTop atTop) :
    ∀ᶠ n in atTop, (smallPrimes B (P n)).Nonempty := by
  obtain ⟨c, hc, hcount⟩ := prime_card_lower (B := B) (by have := hB.1; omega) false
  filter_upwards [hP.eventually hcount, tendsto_atTop.mp (scale_tendsto P hP) 1] with n hn hscale
  have hcard := hn (P n) rfl
  change c * ((P n).val / Real.log (P n).val) ≤ ((smallPrimes B (P n)).card : ℝ) at hcard
  apply Finset.card_pos.mp
  exact_mod_cast (mul_pos hc (zero_lt_one.trans_le hscale)).trans_le hcard

theorem band : CentredBandSpec.bandStatement := by
  intro k hk
  obtain ⟨C₁, C₂, hC₁, hC₂, hupper⟩ := CentredDescent.expected_marked_bound k hk
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro A μ hμ h hh h₀ hγ
  obtain ⟨C, hC, hlower⟩ := CentredDense.dense (hk := hk) h hh h₀
  let c := (‖CentredSpec.correlation A μ h‖ / (2 * C)) ^ (2 ^ k : ℕ)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro B hB m hm hmB
  obtain ⟨P, J, D, hD, _⟩ := CentredDecoder.simultaneousCentredPrediction A μ hμ B hB
  -- Both bounds refer to the block moment of this decoder.
  have hlow := (hlower A μ hμ _ rfl hγ B P J D hD).2
  let L := C₁ * (4 * CentredSpec.shortNormMean A μ B hB m + C₂ * (m : ℝ) / (B : ℝ)) ^
    ((2 ^ k : ℝ)⁻¹)
  let T (n : ℕ) := CentredSpec.blockMoment μ hμ (D n).vector (2 ^ k)
  let S (n : ℕ) := ∫ x, CentredMarkSpec.markedMean μ hμ (D n).vector x
    ∂law A (P n) (D n).auxiliaryLaw
  have hS : ∀ᶠ n in atTop, ‖S n‖ ≤ L := by
    filter_upwards [eventually_smallPrimes_nonempty hB P hD.2.1] with n hV
    let W := (D n).vector
    let ν := (D n).auxiliaryLaw
    let : IsProbabilityMeasure ν := W.context.auxiliary_probability
    refine marked_average_bound μ hμ W L hV fun r hr b => ?_
    exact hupper A μ hμ ν B (P n) r (b.val * (P n).val) hB hr m hm hmB
      (fun x => zeroExtendWord (blockWord μ hμ W x b))
      (block_measurable μ hμ W b)
      (ae_of_all _ fun x i _ _ => extend_bounded
        (fun _ => (centrePrediction μ hμ W).decode_bounded _ _ _ _) i) false
  have he : Tendsto (fun n => ‖(T n : ℂ) - S n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (CentredMark.centred_mark A μ hμ B P J D hD).norm
  have hlim : liminf T atTop ≤ L := by
    apply liminf_le_of_le (isBoundedUnder_of ⟨0, fun n =>
      (blockMoment_bounds (centrePrediction μ hμ (D n).vector) (by omega) (2 ^ k)).1⟩)
    intro a ha
    apply le_of_tendsto_of_tendsto (f := fun _ : ℕ => a)
      (g := fun n => L + ‖(T n : ℂ) - S n‖) tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := L)).add he)
    filter_upwards [ha, hS] with n hn hnS
    calc
      a ≤ T n := hn
      _ ≤ ‖(T n : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
      _ = ‖S n + ((T n : ℂ) - S n)‖ := by rw [add_sub_cancel]
      _ ≤ L + ‖(T n : ℂ) - S n‖ := (norm_add_le _ _).trans (add_le_add_left hnS _)
  exact hlow.trans hlim

end
end ShiftLimits.Mixing.CentredBand
