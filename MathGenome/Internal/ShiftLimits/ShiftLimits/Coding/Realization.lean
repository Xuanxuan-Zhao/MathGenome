import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Realization
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRealize
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ShiftLimits.AffineRealize

open OrdinaryV89 OrdinaryV89.AffineRecords OrdinaryV89.AffineModelSpec
open ShiftLimits.AffineRealizeSpec

theorem nonsingular : ShiftLimits.AffineRealizeSpec.nonsingularStatement := OrdinaryV89.AffineRealize.nonsingular

theorem ae_centralReading : ShiftLimits.AffineRealizeSpec.centralReadingStatement :=
  OrdinaryV89.AffineRealize.ae_centralReading

theorem shiftedReading_iterates : ShiftLimits.AffineRealizeSpec.shiftedReadingStatement :=
  OrdinaryV89.AffineRealize.shiftedReading_iterates

theorem correlation_eq : ShiftLimits.AffineRealizeSpec.correlationStatement := OrdinaryV89.AffineRealize.correlation_eq

private theorem centralReading_signedShift {k : ℕ} {v : Factors k} (A : Model v)
    (j : Fin k) (i : ℤ) (y : PositiveRecord k) :
    centralReading j (signedShift A i y).val = shiftedReading j i y.val := by
  by_cases hi : 0 ≤ i
  · simpa only [signedShift, ite_eq_left hi, Int.toNat_of_nonneg hi] using
      (shiftedReading_iterates A j i.toNat y).1.symm
  · have hn : (0 : ℤ) ≤ -i := by omega
    simpa only [signedShift, ite_eq_right hi, Int.toNat_of_nonneg hn, neg_neg] using
      (shiftedReading_iterates A j (-i).toNat y).2.symm

theorem correlation_eq_signedIterates : correlationIteratesStatement := by
  intro k v A d N φ γ hN hφ hreal hγ
  simpa only [correlation, shiftedObservable, A.residue_eq, centralReading_signedShift] using
    correlation_eq A d N φ γ hN hφ hreal hγ

open private scaleTime_inv from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineInverseReadings

private theorem reverse_dilate {k : ℕ} {v : Factors k} (A : Model v) (c : ℕ+) :
    ∀ᵐ x ∂A.prefixModel.toPrefixData.reference,
      reverseDilation v c (A.prefixModel.D c x).val = x.val := by
  filter_upwards [A.readings_ae] with x hx
  rw [A.dilate_eq]
  let : NeZero (c : ℕ) := ⟨c.property.ne'⟩
  apply Prod.ext
  · exact scaleTime_inv (c : ℝ) (Nat.cast_pos.mpr c.property) x.val.1
  apply Prod.ext
  · exact Function.leftInverse_invFun (ApDivision.image (c : ℕ)).2.1 x.val.2.1
  apply Prod.ext
  · funext j
    change phase v j c * ((phase v j c)⁻¹ * x.val.2.2.1 j) = x.val.2.2.1 j
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  · funext j a b
    exact hx.2 j a c b

theorem inverse_formula : inverseFormulaStatement := by
  intro k v A c
  let P := A.prefixModel
  let R := (P.dilationInverse c).R
  let ν := P.toPrefixData.reference
  have hR : (ν.comap Subtype.val).map R ≪ ν := (nonsingular A).2.2 c |>.2
  let g : PositiveRecord k → AffineInverseReadingsSpec.divisibilityLocus (k := k) c :=
    fun x => ⟨(P.D c x).val, by
      rw [A.dilate_eq]
      exact AffineInverseReadings.dilate_mem_divisibility v c x.val⟩
  have hg : Measurable g :=
    (measurable_subtype_coe.comp (P.measurable_D c)).subtype_mk
  have hd : Measurable (fun x : PositiveRecord k =>
      reverseDilation v c (P.D c x).val) :=
    (AffineInverseReadings.reverseDilation_regularity v c).2.comp hg
  have hleft : ∀ᵐ y : P.toPrefixData.phase c ∂ν.comap Subtype.val,
      reverseDilation v c (P.D c (R y)).val = (R y).val :=
    (ae_map_iff (P.dilationInverse c).measurable_R.aemeasurable
      (measurableSet_eq_fun hd measurable_subtype_coe)).mp
      (hR.ae_le (reverse_dilate A c))
  have hright := (ae_restrict_iff_subtype (CodingModel.measurable_phase P.toPrefixData c)).mp
    (P.dilationInverse c).right_inverse
  filter_upwards [hleft, hright] with y hy hz
  change reverseDilation v c (P.D c (R y)).val = (R y).val at hy
  have he : P.D c (R y) = y.val := hz y.property
  rw [he] at hy
  exact hy.symm

theorem realization : ShiftLimits.AffineRealizeSpec.realizationStatement := by
  intro k v N hN htop
  obtain ⟨φ, A, hφ, hreal, hjoint⟩ := OrdinaryV89.AffineRealize.realization v N hN htop
  exact ⟨φ, A, hφ, hreal, hjoint, inverse_formula A⟩

theorem rescaled_reading : rescaledReadingStatement := by
  intro k v j q m
  have hq : (0 : ℤ) < (q : ℕ) := by exact_mod_cast q.property
  by_cases hm : 0 < m
  · have hmNat : 0 < m.toNat := by omega
    rw [OrdinaryV89.zeroExtend_positive _ _ (mul_pos hq hm),
      OrdinaryV89.zeroExtend_positive _ _ hm, Int.toNat_mul hq.le hm.le,
      Int.toNat_natCast, (v.completelyMultiplicative j).2 (q : ℕ) m.toNat q.property hmNat,
      ← mul_assoc, mul_comm (conj (v.seq j q)), Complex.mul_conj', v.unit j q q.property]
    simp
  · rw [OrdinaryV89.zeroExtend_nonpositive _ _ (mul_nonpos_of_nonneg_of_nonpos hq.le
      (le_of_not_gt hm)), OrdinaryV89.zeroExtend_nonpositive _ _ (le_of_not_gt hm), mul_zero]

theorem reindexed_average : reindexedAverageStatement := by
  intro k v ψ h q N _
  classical
  unfold prefixAverage
  rw [show prefixIndices (N : ℝ) = Finset.Icc 1 N by
    simp [prefixIndices, LocalUniformity.initialSegment], Complex.ofReal_natCast]
  congr 1
  symm
  have hq := q.property
  apply Finset.sum_bij (fun n _ => (q : ℕ) * n)
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.succ_le_of_lt (Nat.mul_pos hq hn₁), Nat.mul_le_mul_left _ hn₂⟩, dvd_mul_right _ _⟩
  · intro n _ m _ heq
    exact Nat.eq_of_mul_eq_mul_left hq heq
  · intro a ha
    obtain ⟨ha, m, hm⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
    refine ⟨m, Finset.mem_Icc.mpr ⟨?_, Nat.le_of_mul_le_mul_left (hm ▸ ha₂) hq⟩, hm.symm⟩
    by_contra! hm₀
    have : m = 0 := by omega
    simp [this] at hm
    omega
  · intro n _
    have hdiv : (q : ℕ) * n / (q : ℕ) = n := Nat.mul_div_cancel_left n hq
    rw [hdiv]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [show (((q : ℕ) * n : ℕ) : ℤ) + (q : ℕ) * h j =
      (q : ℕ) * ((n : ℤ) + h j) by push_cast; ring, rescaled_reading]

end ShiftLimits.AffineRealize
