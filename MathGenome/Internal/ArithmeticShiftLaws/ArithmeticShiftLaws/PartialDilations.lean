import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PartialDilations
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueQuotient
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set
open scoped ENNReal

namespace ArithmeticShiftLaws.PartialDilations

open ResidueSpecs
open ResidueQuotientSpec (Divisible)

noncomputable section

abbrev ratio := PartialDilationsSpec.ratio
abbrev domain := @PartialDilationsSpec.domain
abbrev range := @PartialDilationsSpec.range
abbrev positiveDomain := @PartialDilationsSpec.positiveDomain
abbrev dilation := @PartialDilationsSpec.dilation
abbrev ambientMeasure := PartialDilationsSpec.ambientMeasure

private abbrev divisibleClass (d : ℕ) [NeZero d] : Set profiniteIntValue :=
  {z | dividesValue d z}

private def residueMap (c d : ℕ) [NeZero d] (z : profiniteIntValue) : profiniteIntValue := by
  classical
  exact if h : dividesValue d z then ResidueQuotient.rescale c d ⟨z, h⟩ else 0

private theorem dilation_eq (c d : ℕ) [NeZero d] :
    dilation c d = Prod.map (residueMap c d) (fun u => ratio c d * u) := rfl

private theorem measurableClass (d : ℕ) [NeZero d] :
    MeasurableSet (divisibleClass d) :=
  (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber d 0).1.measurableSet

private theorem residueMap_apply (c d : ℕ) [NeZero d] {z : profiniteIntValue}
    (hz : z ∈ divisibleClass d) :
    residueMap c d z = ResidueQuotient.rescale c d ⟨z, hz⟩ :=
  dite_eq_left hz

private theorem measurableResidueMap (c d : ℕ) [NeZero d] :
    Measurable (residueMap c d) := by
  classical
  exact (ResidueQuotient.rescaleContinuous c d).measurable.dite
    (g := fun _ => 0) measurable_const (measurableClass d)

private theorem residueMapsTo (c d : ℕ) [NeZero c] [NeZero d] :
    MapsTo (residueMap c d) (divisibleClass d) (divisibleClass c) := by
  obtain ⟨e, he, _⟩ := ResidueQuotient.rescaleInverse c d
  intro z hz
  have h : residueMap c d z = (e ⟨z, hz⟩).val :=
    (residueMap_apply c d hz).trans (he _).symm
  exact h.symm ▸ (e ⟨z, hz⟩).property

private theorem residueLeftInverse (c d : ℕ) [NeZero c] [NeZero d] :
    LeftInvOn (residueMap d c) (residueMap c d) (divisibleClass d) := by
  obtain ⟨e, he, he'⟩ := ResidueQuotient.rescaleInverse c d
  intro z hz
  have h : residueMap c d z = (e ⟨z, hz⟩).val :=
    (residueMap_apply c d hz).trans (he _).symm
  change residueMap d c (residueMap c d z) = z
  rw [h]
  exact (residueMap_apply d c (e ⟨z, hz⟩).property).trans
    ((he' _).symm.trans (congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)))

private theorem residuePushforward (c d : ℕ) [NeZero c] [NeZero d] :
    Measure.map (residueMap c d) (haarValue.restrict (divisibleClass d)) =
      ((d : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞)) • haarValue.restrict (divisibleClass c) := by
  rw [← map_comap_subtype_coe (measurableClass d) haarValue,
    Measure.map_map (measurableResidueMap c d) measurable_subtype_coe]
  have hcomp : residueMap c d ∘ (Subtype.val : Divisible d → profiniteIntValue) =
      ResidueQuotientSpec.rescale c d := by
    funext z
    exact residueMap_apply c d z.property
  exact (congrArg (fun f => Measure.map f
    (haarValue.comap (Subtype.val : Divisible d → profiniteIntValue))) hcomp).trans
    (ResidueQuotient.rescalePushforward c d)

private theorem ratio_pos (c d : ℕ) [NeZero c] [NeZero d] : 0 < ratio c d := by
  exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne c)))
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)))

private theorem ratio_swap (c d : ℕ) : ratio d c = (ratio c d)⁻¹ := by
  exact (inv_div (c : ℝ) (d : ℝ)).symm

private theorem inverse_mul (c d : ℕ) [NeZero c] [NeZero d] (u : ℝ) :
    ratio d c * (ratio c d * u) = u := by
  rw [← mul_assoc, ratio_swap c d, inv_mul_cancel₀ (ratio_pos c d).ne', one_mul]

private theorem realPushforward (c d : ℕ) [NeZero c] [NeZero d]
    {A B : Set ℝ} (hB : MeasurableSet B) (hAB : ∀ u, u ∈ A ↔ ratio c d * u ∈ B) :
    Measure.map (fun u => ratio c d * u) (volume.restrict A) =
      ENNReal.ofReal (ratio c d)⁻¹ • volume.restrict B := by
  have hpre : A = (fun u => ratio c d * u) ⁻¹' B := Set.ext hAB
  rw [hpre, ← Measure.restrict_map (measurable_const_mul _) hB,
    Real.map_volume_mul_left (ratio_pos c d).ne',
    abs_of_pos (inv_pos.mpr (ratio_pos c d)), Measure.restrict_smul]

private theorem jacobian_cancel (c d : ℕ) [NeZero c] [NeZero d] :
    ((d : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞)) * ENNReal.ofReal (ratio c d)⁻¹ = 1 := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h : ((d : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞)) = ENNReal.ofReal (ratio c d) := by
    change _ = ENNReal.ofReal ((c : ℝ) / (d : ℝ))
    rw [ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [div_eq_mul_inv, mul_comm]
  rw [h, ← ENNReal.ofReal_mul (ratio_pos c d).le, mul_inv_cancel₀ (ratio_pos c d).ne',
    ENNReal.ofReal_one]

private theorem restrictedDilation (c d : ℕ) [NeZero c] [NeZero d]
    {A B : Set ℝ} (hB : MeasurableSet B) (hAB : ∀ u, u ∈ A ↔ ratio c d * u ∈ B) :
    let S := divisibleClass d ×ˢ A
    let T := divisibleClass c ×ˢ B
    BijOn (dilation c d) S T ∧ InvOn (dilation d c) (dilation c d) S T ∧
      MeasurePreserving (dilation c d) (ambientMeasure.restrict S)
        (ambientMeasure.restrict T) := by
  dsimp only
  have hleft (a b : ℕ) [NeZero a] [NeZero b] (U : Set ℝ) :
      LeftInvOn (dilation b a) (dilation a b) (divisibleClass b ×ˢ U) := by
    rintro ⟨z, u⟩ ⟨hz, _⟩
    exact Prod.ext (residueLeftInverse a b hz) (inverse_mul a b u)
  have hinv : InvOn (dilation d c) (dilation c d) (divisibleClass d ×ˢ A)
      (divisibleClass c ×ˢ B) := ⟨hleft c d A, hleft d c B⟩
  refine ⟨hinv.bijOn ?_ ?_, hinv, ⟨?_, ?_⟩⟩
  · rintro ⟨z, u⟩ ⟨hz, hu⟩
    exact ⟨residueMapsTo c d hz, (hAB u).mp hu⟩
  · rintro ⟨z, u⟩ ⟨hz, hu⟩
    refine ⟨residueMapsTo d c hz, (hAB _).mpr ?_⟩
    change ratio c d * (ratio d c * u) ∈ B
    rwa [inverse_mul d c]
  · rw [dilation_eq]
    exact (measurableResidueMap c d).prodMap (measurable_const_mul _)
  · simp only [dilation_eq, ambientMeasure, PartialDilationsSpec.ambientMeasure,
      ← Measure.prod_restrict]
    rw [← Measure.map_prod_map _ _ (measurableResidueMap c d) (measurable_const_mul _),
      residuePushforward, realPushforward c d hB hAB, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, jacobian_cancel, one_smul]

theorem finiteDilation : PartialDilationsSpec.finiteDilationStatement := by
  intro c d hc hd C _
  have hB : MeasurableSet {u : ℝ | 0 < u ∧ u < C ∧ u < ratio c d * C} :=
    measurableSet_Ioi.inter (measurableSet_Iio.inter measurableSet_Iio)
  apply restrictedDilation c d hB
  intro u
  change (0 < u ∧ u < C ∧ ratio c d * u < C) ↔
    (0 < ratio c d * u ∧ ratio c d * u < C ∧ ratio c d * u < ratio c d * C)
  rw [mul_pos_iff_of_pos_left (ratio_pos c d),
    mul_lt_mul_iff_right₀ (ratio_pos c d), and_comm (a := u < C)]

theorem positiveDilation : PartialDilationsSpec.positiveDilationStatement := by
  intro c d hc hd
  apply restrictedDilation c d (B := Ioi 0) measurableSet_Ioi
  intro u
  exact (mul_pos_iff_of_pos_left (ratio_pos c d)).symm

theorem exhaustion : PartialDilationsSpec.exhaustionStatement := by
  intro c d hc hd
  have hr := ratio_pos c d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n h x hx
    have hmn : ((m + 1 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ h
    exact ⟨hx.1, hx.2.1, hx.2.2.1.trans_le hmn, hx.2.2.2.trans_le hmn⟩
  · intro m n h x hx
    have hmn : ((m + 1 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ h
    exact ⟨hx.1, hx.2.1, hx.2.2.1.trans_le hmn,
      hx.2.2.2.trans_le (mul_le_mul_of_nonneg_left hmn hr.le)⟩
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨hn.1, hn.2.1⟩
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (max x.2 (ratio c d * x.2))
      have hn' : max x.2 (ratio c d * x.2) < ((n + 1 : ℕ) : ℝ) :=
        hn.trans_le (by exact_mod_cast Nat.le_succ n)
      exact ⟨n, hx.1, hx.2, (le_max_left _ _).trans_lt hn', (le_max_right _ _).trans_lt hn'⟩
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨hn.1, hn.2.1⟩
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (max x.2 (x.2 / ratio c d))
      have hn' : max x.2 (x.2 / ratio c d) < ((n + 1 : ℕ) : ℝ) :=
        hn.trans_le (by exact_mod_cast Nat.le_succ n)
      refine ⟨n, hx.1, hx.2, (le_max_left _ _).trans_lt hn', ?_⟩
      simpa only [mul_comm (ratio c d)] using (div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hn')

end
end ArithmeticShiftLaws.PartialDilations
