import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineBand
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePublic
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeBlocks
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineSmallRows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRowDescent
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePublic
open Filter MeasureTheory
open scoped BigOperators Topology

namespace OrdinaryV89.AffineBand

open AffineBandSpec AffineFieldsSpec AffineLargeBlocksSpec AffineModelSpec
open AffinePredictionSpec AffineRecords AffineRowDescentSpec AffineSmallRowsSpec
open LocalUniformity (CubeVertex finiteAverage)
open LocalUniformity.CubeSpec (position conjugateAt)

open private slots_apply extend_bounded from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineSmallRows
open private marked_measurable projected_properties row_integrable smallPrimeBounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRowDescent
open private blockMean blockMoment_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeBlocks

noncomputable section

variable {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}

/-- Group cubes by their base in a single block, keeping the divisibility weight
at that base even when other vertices meet it. -/
private theorem block_row_identity (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k)
    (x : Sample k Aux) (r : Nat.Primes) (b : Fin J.val) :
    let _ : NeZero r.val := ⟨r.property.ne_zero⟩
    letI := Classical.propDecidable
    (∑ j : Fin P.val, if ProfiniteInt.Divides r.val
        (A.prefixModel.z x.1 + ((blockIndex P J b j).val : ProfiniteInt))
      then replacedDensity D hk x (blockSlots P J (b, j)) else 0) =
      (P.val : ℂ) / (r.val : ℂ) *
        markedMean A ⟨0, hk⟩ P ⟨r.val, r.property.pos⟩ (b.val * P.val) x.1
          (zeroExtendWord (firstBlock D hk x b)) := by
  classical
  let _ : NeZero r.val := ⟨r.property.ne_zero⟩
  let a := b.val * P.val
  let valid (t : ℤ) := ProfiniteInt.Divides r.val
    (A.prefixModel.z x.1 + (a : ProfiniteInt) + (t : ProfiniteInt))
  let g (c : CubeTuple k) := if valid c.1 then
    ∏ ω : CubeVertex k, if ω = ∅ then
      shiftedProjectedReading A ⟨0, hk⟩ ((a : ℤ) + c.1) x.1
    else conjugateAt ω (zeroExtendWord (firstBlock D hk x b) (position c.1 c.2 ω))
    else 0
  have hbase (c : CubeTuple k) (hc : c ∈ cubes k P.val) :
      0 ≤ c.1 ∧ c.1 < (P.val : ℤ) := by
    obtain ⟨i, h⟩ := c
    simpa [position] using (mem_cubes.mp hc) (∅ : CubeVertex k)
  let site (c : CubeTuple k) : Fin P.val :=
    if h : 0 ≤ c.1 ∧ c.1 < (P.val : ℤ) then
      ⟨c.1.toNat, by omega⟩ else ⟨0, P.property⟩
  have hfilter (j : Fin P.val) :
      (cubes k P.val).filter (fun c => site c = j) =
        AffineCubeCounts.cubesAtBase k P.val (j.val : ℤ) := by
    ext c
    simp only [AffineCubeCounts.cubesAtBase, Finset.mem_filter, and_congr_right_iff]
    intro hc
    simp only [site, dite_eq_left (hbase c hc), Fin.ext_iff]
    have := (hbase c hc).1
    omega
  have hsum := Finset.sum_fiberwise (cubes k P.val) site g
  simp only [hfilter] at hsum
  have hterm (j : Fin P.val) :
      (if ProfiniteInt.Divides r.val
        (A.prefixModel.z x.1 + ((blockIndex P J b j).val : ProfiniteInt))
      then replacedDensity D hk x (blockSlots P J (b, j)) else 0) =
        ((P.val : ℂ) / ((cubes k P.val).card : ℂ)) *
          ∑ c ∈ AffineCubeCounts.cubesAtBase k P.val (j.val : ℤ), g c := by
    have hz : A.prefixModel.z x.1 + ((blockIndex P J b j).val : ProfiniteInt) =
        A.prefixModel.z x.1 + (a : ProfiniteInt) + ((j.val : ℤ) : ProfiniteInt) := by
      change _ + ((a + j.val : ℕ) : ProfiniteInt) = _
      push_cast
      rw [add_assoc]
    rw [hz]
    change (if valid (j.val : ℤ) then _ else _) = _
    by_cases hj : valid (j.val : ℤ)
    · rw [ite_eq_left hj]
      unfold replacedDensity
      rw [Equiv.symm_apply_apply, slots_apply]
      unfold baseDensity
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro c hc
      have hc' := (Finset.mem_filter.mp hc).2
      simp only [g, hc', ite_eq_left hj]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : CubeVertex k))]
      congr 1
      apply Finset.prod_congr rfl
      intro ω hω
      rw [ite_eq_right (Finset.ne_of_mem_erase hω)]
    · rw [ite_eq_right hj]
      symm
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c hc => ?_)
      have hc' := (Finset.mem_filter.mp hc).2
      simp [g, hc', hj]
  simp_rw [hterm]
  rw [← Finset.mul_sum, hsum]
  have hmarked :
      markedMean A ⟨0, hk⟩ P ⟨r.val, r.property.pos⟩ a x.1
        (zeroExtendWord (firstBlock D hk x b)) =
      (r.val : ℂ) * (∑ c ∈ cubes k P.val, g c) / ((cubes k P.val).card : ℂ) := by
    unfold markedMean
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : valid c.1 <;> simp [g, hc, valid]
  change _ = _ * markedMean A ⟨0, hk⟩ P ⟨r.val, r.property.pos⟩ a x.1 _
  rw [hmarked]
  have hr : (r.val : ℂ) ≠ 0 := by exact_mod_cast r.property.ne_zero
  field_simp

private theorem row_blocks_identity (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k)
    (x : Sample k Aux) (r : Nat.Primes) :
    rowMean ℂ P J r (A.prefixModel.z x.1) (replacedDensity D hk x) =
      (1 / (J.val : ℂ)) * ∑ b : Fin J.val,
        markedMean A ⟨0, hk⟩ P ⟨r.val, r.property.pos⟩ (b.val * P.val) x.1
          (zeroExtendWord (firstBlock D hk x b)) := by
  classical
  unfold rowMean CodingRowsSpec.rowAverage CodingRowsSpec.rowIndices
  rw [Finset.sum_filter, ← (blockSlots P J).sum_comp, Fintype.sum_prod_type]
  let H (b : Fin J.val) := markedMean A ⟨0, hk⟩ P ⟨r.val, r.property.pos⟩
    (b.val * P.val) x.1 (zeroExtendWord (firstBlock D hk x b))
  trans ((r.val : ℂ) / ((P * J).val : ℂ)) *
    ∑ b : Fin J.val, ((P.val : ℂ) / (r.val : ℂ)) * H b
  · congr 1
    apply Finset.sum_congr rfl
    intro b _
    have he (j : Fin P.val) : (blockSlots P J (b, j)).val = (blockIndex P J b j).val :=
      congrArg Fin.val (slots_apply P J b j)
    have h := block_row_identity D hk x r b
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) h
    rw [he]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  have hr : (r.val : ℂ) ≠ 0 := by exact_mod_cast r.property.ne_zero
  have hp : (P.val : ℂ) ≠ 0 := by exact_mod_cast P.property.ne'
  have hj : (J.val : ℂ) ≠ 0 := by exact_mod_cast J.property.ne'
  change ((r.val : ℂ) / ((P.val * J.val : ℕ) : ℂ)) * ((P.val : ℂ) / (r.val : ℂ)) = _
  push_cast
  field_simp

private theorem block_extension_measurable (D : VectorPrediction A d₀ B P J ν)
    (hk : 0 < k) (b : Fin J.val) (i : ℤ) :
    AEMeasurable (fun x => zeroExtendWord (firstBlock D hk x b) i) (law A P ν) := by
  unfold zeroExtendWord
  split
  · split
    · exact (show NullMeasurable _ (law A P ν) from
        AffinePrediction.word_measurable D _ _).aemeasurable
    · exact aemeasurable_const
  · exact aemeasurable_const

private theorem marked_block_integrable (D : VectorPrediction A d₀ B P J ν)
    (hk : 2 ≤ k) (hB : AdmissibleB B) (r : Nat.Primes) (hr : r ∈ smallPrimes B P)
    (b : Fin J.val) :
    Integrable (fun x => markedMean A ⟨0, by omega⟩ P ⟨r.val, r.property.pos⟩
      (b.val * P.val) x.1 (zeroExtendWord (firstBlock D (by omega) x b))) (law A P ν) := by
  let _ := D.context.auxiliary_probability
  let r' : ℕ+ := ⟨r.val, r.property.pos⟩
  let j : Fin k := ⟨0, by omega⟩
  let a := b.val * P.val
  let G := fun x => zeroExtendWord (firstBlock D (by omega) x b)
  obtain ⟨C, hC, hbound⟩ := AffineRowDescent.markedBound k hk
  have hf := AffinePrediction.law_fst D.context
  have hrow := row_integrable A j (by omega) P r' a
  have hrowmap : Integrable (rowNorm A j P r' a) (Measure.map Prod.fst (law A P ν)) :=
    hf.map_eq.symm ▸ hrow
  have hi := (hrowmap.comp_measurable hf.measurable).const_mul C
  refine hi.mono' (marked_measurable A j ν P r' a
    (block_extension_measurable D (by omega) b)).aestronglyMeasurable ?_
  filter_upwards [hf.quasiMeasurePreserving.ae (projected_properties A j (cutoff P)).2]
    with x hx
  exact hbound A j P r' (smallPrimeBounds hB hr).1 a x.1 (fun i _ _ => hx _)
    (G x) (fun i _ _ => extend_bounded (fun _ => D.decode_bounded _ _ _ _) i)

private theorem small_rows_norm_le (D : VectorPrediction A d₀ B P J ν)
    (hk : 2 ≤ k) (hB : AdmissibleB B) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ r ∈ smallPrimes B P, ∀ b : Fin J.val,
      (∫ x, ‖markedMean A ⟨0, by omega⟩ P ⟨r.val, r.property.pos⟩
        (b.val * P.val) x.1 (zeroExtendWord (firstBlock D (by omega) x b))‖
        ∂law A P ν) ≤ L) :
    ‖∫ x, smallRowMean (B := B) (A.prefixModel.z x.1) (replacedDensity D (by omega) x)
        ∂law A P ν‖ ≤ L := by
  classical
  let V := smallPrimes B P
  let H := fun (r : Nat.Primes) (b : Fin J.val) (x : Sample k Aux) =>
    markedMean A ⟨0, by omega⟩ P ⟨r.val, r.property.pos⟩
      (b.val * P.val) x.1 (zeroExtendWord (firstBlock D (by omega) x b))
  change ‖∫ x, primeMean ℂ V (fun r => rowMean ℂ P J r (A.prefixModel.z x.1)
    (replacedDensity D (by omega) x)) ∂law A P ν‖ ≤ L
  simp_rw [row_blocks_identity D (by omega), primeMean]
  have Hb (r) (hr : r ∈ V) (b) : Integrable (H r b) (law A P ν) :=
    marked_block_integrable D hk hB r hr b
  have Hr (r) (hr : r ∈ V) :
      Integrable (fun x => (1 / (J.val : ℂ)) * ∑ b, H r b x) (law A P ν) :=
    (integrable_finsetSum Finset.univ fun b _ => Hb r hr b).const_mul _
  rw [integral_const_mul, integral_finsetSum V (fun r hr => Hr r hr)]
  calc
    _ ≤ (1 / (V.card : ℝ)) * ∑ r ∈ V, L := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
        (by positivity)
      intro r hr
      change ‖∫ x, (1 / (J.val : ℂ)) * ∑ b, H r b x ∂law A P ν‖ ≤ L
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun b _ => Hb r hr b),
        norm_mul, norm_div, norm_one, Complex.norm_natCast]
      calc
        _ ≤ (1 / (J.val : ℝ)) * ∑ _b : Fin J.val, L := by
          apply mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
            (by positivity)
          exact fun b _ => (norm_integral_le_integral_norm _).trans (h r hr b)
        _ = L := by simp [PNat.ne_zero J]
    _ ≤ L := by
      by_cases hV : V.card = 0
      · simpa [hV] using hL
      · simp [hV]

private theorem cast_blockMoment (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k) :
    (blockMoment D hk (2 ^ k) : ℂ) = ∫ x, blockPowerMean D hk x ∂law A P ν := by
  change ((∫ x, blockMean D hk (2 ^ k) x ∂law A P ν : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal (f := blockMean D hk (2 ^ k))]
  congr 1
  funext x
  simp [blockMean, blockPowerMean, finiteAverage, Finset.expect_eq_sum_div_card]

private theorem shortNormMean_nonneg (A : Model v) (hk : 2 ≤ k)
    (B : ℕ) (hB : AdmissibleB B) (m : ℕ) :
    0 ≤ shortNormMean A hk B hB m := by
  unfold shortNormMean CodingModelSpec.PrefixData.expectation
  exact integral_nonneg fun y =>
    Real.rpow_nonneg
      (LocalUniformity.Box.intervalCube_nonneg (blockInterval m) _ (by omega : 0 < k)).2 _

private theorem lower_from_band {k : ℕ} {c C₁ C₂ X : ℝ} {m B : ℕ}
    (hc : 0 < c) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hX : 0 ≤ X) (hB : 0 < (B : ℝ))
    (hband : c ≤ C₁ * (4 * X + C₂ * (m : ℝ) / (B : ℝ)) ^ ((2 ^ k : ℝ)⁻¹))
    (hsize : 2 * C₂ * (m : ℝ) / ((c / C₁) ^ (2 ^ k : ℕ)) ≤ (B : ℝ)) :
    ((c / C₁) ^ (2 ^ k : ℕ)) / 8 ≤ X := by
  let Y := 4 * X + C₂ * (m : ℝ) / (B : ℝ)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hpower := pow_le_pow_left₀ (div_nonneg hc.le hC₁.le)
    ((div_le_iff₀ hC₁).2 (hband.trans_eq (mul_comm _ _))) (2 ^ k : ℕ)
  change (c / C₁) ^ (2 ^ k : ℕ) ≤ (Y ^ ((2 ^ k : ℝ)⁻¹)) ^ (2 ^ k : ℕ) at hpower
  have hroot : (Y ^ ((2 ^ k : ℝ)⁻¹)) ^ (2 ^ k : ℕ) = Y := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow hY (n := 2 ^ k) (by positivity)
  rw [hroot] at hpower
  have hδ : 0 < (c / C₁) ^ (2 ^ k : ℕ) := by positivity
  have herr : C₂ * (m : ℝ) / (B : ℝ) ≤ (c / C₁) ^ (2 ^ k : ℕ) / 2 := by
    apply (div_le_iff₀ hB).2
    have h := (div_le_iff₀ hδ).1 hsize
    linarith
  dsimp [Y] at hpower
  linarith

set_option maxHeartbeats 1500000 in
theorem band_conditional (prediction : AffinePublicSpec.simultaneousVectorPredictionStatement) :
    bandStatement := by
  intro k hk
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, hmarked⟩ := AffineRowDescent.expectedMarkedBound l
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro v A d γ hγ hγ₀
  obtain ⟨C, _, hC, hlarge⟩ :=
    AffineLargeBlocks.largeBlocks hk d.shifts d.period d.distinct d.first_zero
  let c := (‖γ‖ / (2 * C)) ^ (2 ^ (l + 2) : ℕ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hb (B : ℕ) (hB : AdmissibleB B) (m : ℕ) (hm : 0 < m) (hmB : 4 * m ≤ B) :
      c ≤ C₁ * (4 * shortNormMean A hk B hB m + C₂ * (m : ℝ) / (B : ℝ)) ^
        ((2 ^ (l + 2) : ℝ)⁻¹) := by
    obtain ⟨P, J, W, hP, hJ, hrate, herr⟩ := prediction A d.period B hB
    let Aux := fun n => (W n).Aux
    let _ : ∀ n, MeasurableSpace (Aux n) := fun n => (W n).auxiliarySpace
    let ν : ∀ n, Measure (Aux n) := fun n => (W n).auxiliaryLaw
    let D := fun n => (W n).vector
    let M := fun n => (D n).context.messageCount
    have hsupport (n) : ∀ᵐ x ∂law A (P n) (ν n),
        (conditionalMessageSupport (D n).context x).card ≤ (M n).val :=
      ae_of_all _ fun x => (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    -- Both prime estimates use the same word D.
    have hlow := (hlarge A d rfl rfl).2 B hB Aux P J ν D M γ hγ hγ₀ hP hJ
      hsupport hrate herr
    obtain ⟨hphase, hreplace⟩ :=
      AffineSmallRows.small_rows A d.period B hB hk Aux P J ν D M hP hJ hsupport hrate herr
    let S (n : ℕ) := ∫ x, smallRowMean (B := B) (A.prefixModel.z x.1)
      (replacedDensity (D n) (by omega) x) ∂law A (P n) (ν n)
    let T (n : ℕ) := blockMoment (D n) (by omega) (2 ^ (l + 2))
    let L := C₁ * (4 * shortNormMean A hk B hB m + C₂ * (m : ℝ) / (B : ℝ)) ^
      ((2 ^ (l + 2) : ℝ)⁻¹)
    have hBpos : 0 < (B : ℝ) := Nat.cast_pos.mpr (by have := hB.1; omega)
    have hL : 0 ≤ L := by
      dsimp [L]
      have := shortNormMean_nonneg A hk B hB m
      positivity
    have hS (n) : ‖S n‖ ≤ L := by
      let _ : IsProbabilityMeasure (ν n) := (D n).context.auxiliary_probability
      refine small_rows_norm_le (D n) hk hB L hL fun r hr b => ?_
      exact hmarked A (ν n) B (P n) (J n) r b hB hr m hm hmB
        (fun x => zeroExtendWord (firstBlock (D n) (by omega) x b))
        (block_extension_measurable (D n) (by omega) b)
        (ae_of_all _ fun x i _ _ => extend_bounded (fun _ => (D n).decode_bounded _ _ _ _) i)
    have ht : Tendsto (fun n => S n - (T n : ℂ)) atTop (𝓝 0) := by
      have hd := hphase.sub hreplace
      simp only [sub_zero] at hd
      convert hd using 1
      funext n
      rw [cast_blockMoment]
      dsimp [S, T]
      ring
    -- The row expectation stays in the closed disc of radius L, and the error vanishes.
    have hlim : liminf T atTop ≤ L := by
      apply liminf_le_of_le (isBoundedUnder_of ⟨0, fun n =>
        (blockMoment_bounds (D n) (by omega) (2 ^ (l + 2))).1⟩)
      intro a ha
      have hnorm := ht.norm
      simp only [norm_zero] at hnorm
      apply le_of_tendsto_of_tendsto (f := fun _ : ℕ => a)
        (g := fun n => L + ‖S n - (T n : ℂ)‖) tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := L)).add hnorm)
      filter_upwards [ha] with n hn
      have hT : T n ≤ ‖(T n : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
      calc
        a ≤ T n := hn
        _ ≤ ‖(T n : ℂ)‖ := hT
        _ = ‖S n + ((T n : ℂ) - S n)‖ := by congr 1; ring
        _ ≤ ‖S n‖ + ‖(T n : ℂ) - S n‖ := norm_add_le _ _
        _ ≤ L + ‖S n - (T n : ℂ)‖ := by rw [norm_sub_rev]; exact add_le_add_left (hS n) _
    exact hlow.2.trans hlim
  refine ⟨c, hc, hb, ?_⟩
  dsimp only
  intro B hB m hm hmB hsize
  exact lower_from_band hc hC₁ hC₂ (shortNormMean_nonneg A hk B hB m)
    (Nat.cast_pos.mpr (by have := hB.1; omega)) (hb B hB m hm hmB) hsize

end
end OrdinaryV89.AffineBand

theorem _root_.«OrdinaryV89».«AffineBand».«band» : _root_.«OrdinaryV89».«AffineBandSpec».«bandStatement» :=
  @_root_.«OrdinaryV89».«AffineBand».«band_conditional» (@_root_.«OrdinaryV89».«AffinePublic».«simultaneousVectorPrediction»)
