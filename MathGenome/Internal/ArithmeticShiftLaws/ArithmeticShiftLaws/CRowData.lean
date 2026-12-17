import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CRowData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.RowOperations

open Filter MeasureTheory OrdinaryV89
open scoped Topology

namespace ArithmeticShiftLaws.CRowData

noncomputable section

open CRowDataSpecs
open ComplexShiftLimits.Companion

abbrev longLength : longLengthType := fun P N => N * P

abbrev longLaw : longLawType := by
  intro Ω m A N D P
  exact A.M (CodingModelSpec.scaleCutoff P D.T)

abbrev longWord : longWordType := fun O P N => CodingObservableSpec.word O (N * P)

abbrev phase : phaseType := @CodingRowsSpec.phase
abbrev rowIndices : rowIndicesType := @CodingRowsSpec.rowIndices
abbrev phaseIndices : phaseIndicesType := @CodingRowsSpec.phaseIndices
abbrev rowAverage : rowAverageType := @CodingRowsSpec.rowAverage
abbrev phaseAverage : phaseAverageType := @CodingRowsSpec.phaseAverage
abbrev intervalAverage : intervalAverageType := @CodingRowsSpec.intervalAverage
abbrev primeWeight : primeWeightType := @CodingRowsSpec.primeWeight
abbrev starredLength : starredLengthType := CodingTestsSpec.starredLength
abbrev starredRowAverage : starredRowAverageType := @CodingTestsSpec.starredRowAverage
abbrev starredIntervalAverage : starredIntervalAverageType := @CodingTestsSpec.starredIntervalAverage

theorem rowIndicesAtPhase : rowIndicesAtPhaseStatement := CommonData.rowIndicesAtPhase
theorem rowAverageAtPhase : rowAverageAtPhaseStatement := CommonData.rowAverageAtPhase
theorem rowAverageEmpty : rowAverageEmptyStatement := CommonData.rowAverageEmpty

theorem primeIntersectionMean : primeIntersectionMeanStatement := by
  intro Ω m A c N P p q hpq
  let : NeZero N.val := ⟨N.ne_zero⟩
  let : NeZero P.val := ⟨P.ne_zero⟩
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  let : NeZero q.val := ⟨q.property.ne_zero⟩
  have hcop : p.val.Coprime q.val :=
    (Nat.coprime_primes p.property q.property).2 (fun h => hpq (Subtype.ext h))
  calc
    _ = ((N.val * P.val : ℕ) : ℝ) / ((p.val : ℝ) * q.val) :=
      RowOperations.rowIntersectionCountMean A c (N.val * P.val) p.val q.val hcop
    _ = _ := by rw [Nat.cast_mul]

theorem primeIntersectionBounds : primeIntersectionBoundsStatement := by
  intro Ω m A c N P p q a b hpq ha hp₁ hp₂ hq₁ hq₂
  let : NeZero N.val := ⟨N.ne_zero⟩
  let : NeZero P.val := ⟨P.ne_zero⟩
  exact RowOperations.primeRowIntersectionBounds A c N.val P.val p q a b hpq ha hp₁ hp₂ hq₁ hq₂

private theorem ratioTendstoZero (N P : ℕ → ℕ+) {d : ℝ} (hd : 0 < d)
    (hN : Tendsto (fun n => (N n).val) atTop atTop)
    (hP : ∀ᶠ n in atTop, d * Real.log ((N n).val : ℝ) ^ 5 ≤ Real.log ((P n).val : ℝ)) :
    Tendsto (fun n => ((N n).val : ℝ) / (P n).val) atTop (𝓝 0) := by
  have hNr : Tendsto (fun n => ((N n).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hlog := Real.tendsto_log_atTop.comp hNr
  have hlog4 : Tendsto (fun n => Real.log ((N n).val : ℝ) ^ 4) atTop atTop :=
    (tendsto_pow_atTop (show (4 : ℕ) ≠ 0 by decide)).comp hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hNr.const_div_atTop 1) (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hP, hlog4.eventually_ge_atTop (2 / d), hlog.eventually_ge_atTop 0]
    with n hscale hfour hnonneg
  have hNpos : (0 : ℝ) < (N n).val := Nat.cast_pos.mpr (N n).property
  have hPpos : (0 : ℝ) < (P n).val := Nat.cast_pos.mpr (P n).property
  have htwo : 2 ≤ d * Real.log ((N n).val : ℝ) ^ 4 := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp hfour
  have hsq : ((N n).val : ℝ) ^ 2 ≤ (P n).val := by
    apply (Real.log_le_log_iff (pow_pos hNpos _) hPpos).mp
    rw [Real.log_pow, Nat.cast_ofNat]
    refine le_trans ?_ hscale
    calc
      2 * Real.log ((N n).val : ℝ) ≤
          (d * Real.log ((N n).val : ℝ) ^ 4) * Real.log ((N n).val : ℝ) :=
        mul_le_mul_of_nonneg_right htwo hnonneg
      _ = d * Real.log ((N n).val : ℝ) ^ 5 := by ring
  exact (div_le_div_iff₀ hPpos hNpos).2 (by simpa only [one_mul, pow_two] using hsq)

theorem primeIntersectionTendstoZero : primeIntersectionTendstoZeroStatement := by
  intro Ω m A c N P p q a d ha hd hN hScale hSteps
  have hupper :
      Tendsto (fun n => (((N n).val : ℝ) / (P n).val) / a ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using (ratioTendstoZero N P hd hN hScale).div_const (a ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n => integral_nonneg fun x => Nat.cast_nonneg _) ?_
  filter_upwards [hSteps] with n ⟨hpq, hp, hq⟩
  rw [primeIntersectionMean A (c n) (N n) (P n) (p n) (q n) hpq]
  have hPpos : (0 : ℝ) < (P n).val := Nat.cast_pos.mpr (P n).property
  have hstep : 0 < a * ((P n).val : ℝ) := mul_pos ha hPpos
  have hprod := mul_le_mul hp hq hstep.le (hstep.le.trans hp)
  calc
    ((N n).val : ℝ) * (P n).val / (((p n).val : ℝ) * (q n).val) ≤
        ((N n).val : ℝ) * (P n).val / ((a * (P n).val) * (a * (P n).val)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hstep hstep) hprod
    _ = (((N n).val : ℝ) / (P n).val) / a ^ 2 := by
      field_simp

end

end ArithmeticShiftLaws.CRowData
