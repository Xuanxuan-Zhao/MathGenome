import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SharpInverse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SharpHeight
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SharpExamples

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits

open AffineDataSpec ResidueSpec SharpExamplesSpec SharpInverseSpec ShiftSpec

private theorem sharpHeightOptimal : sharpHeightOptimalStatement := by
  intro m hm
  obtain ⟨ε₀, hε₀, hnonzero⟩ := sharpIntegralNonzero m hm
  let ε := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  have hI : 0 < ‖sharpIntegral m ε‖ :=
    norm_pos_iff.mpr (hnonzero ε hε (half_lt_self hε₀))
  have hlimit := sharpCorrelationLimit m hm ε
  refine ⟨ε, hε, ‖sharpIntegral m ε‖ / 2, half_pos hI, ?_, hlimit, ?_, ?_⟩
  · intro N j
    refine ⟨fun a b => ?_, fun n => ?_⟩
    · exact congrArg (fun z : Circle => (z : ℂ))
        ((ShiftSpec.twist (sharpFrequency m ε N j)).map_mul a.pos b.pos)
    · exact Circle.norm_coe _
  · exact hlimit.norm.eventually (eventually_ge_nhds (half_lt_self hI))
  · exact sharpNoLowerHeight m hm ε hε

theorem sharpInverse : sharpInverseStatement :=
  ⟨sharpHeight, sharpHeightOptimal⟩

theorem uniformElliott : uniformElliottStatement := by
  intro k hk h hd δ hδ
  obtain ⟨A, hA, hheight⟩ := sharpHeight (translationForms hk h hd) 1 δ hδ
  let S : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊A⌋₊).filter Nat.Prime, 1 / (p : ℝ)
  have hinverse (N : Positive) (row : AffineRow k 1)
      (hcorr : δ ≤ ‖affineCorrelation (translationForms hk h hd) row N‖) :
      ∃ (χ : ModelCharacter) (t : ℝ), (χ.character.conductor : ℝ) ≤ A ∧
        |t| ≤ A * (N.val : ℝ) ^ (k - 1) ∧
        affineDistanceZero N.val (row.functions ⟨0, hk⟩) χ t ≤ A + S := by
    obtain ⟨χ, t, hfactor, _⟩ := hheight N row hcorr
    let j : Fin k := ⟨0, hk⟩
    obtain ⟨hcond, hdist, hfreq⟩ := hfactor j
    have hsubset : (χ j).character.conductor.primeFactors ⊆
        (Finset.Icc 1 ⌊A⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨hprime, hdiv, hne⟩ := Nat.mem_primeFactors.mp hp
      have hle : p ≤ (χ j).character.conductor :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdiv
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hprime.one_lt.le, Nat.le_floor ((Nat.cast_le.mpr hle).trans hcond)⟩, hprime⟩
    have hsum : (∑ p ∈ (χ j).character.conductor.primeFactors, 1 / (p : ℝ)) ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
    have hcost := affineDistanceZeroCost N.val (row.functions j) (χ j) (t j) (row.bounded j)
    have hchange := (le_abs_self _).trans hcost
    exact ⟨χ j, t j, hcond, hfreq, by linarith⟩
  refine ⟨A, hA, fun N row _ => hinverse N row, ?_⟩
  intro B hAB hSB N row _ htest
  apply lt_of_not_ge
  intro hcorr
  obtain ⟨χ, t, hcond, hfreq, hdist⟩ := hinverse N row hcorr
  have hheightB := hfreq.trans (mul_le_mul_of_nonneg_right hAB.le (by positivity))
  have hB := htest χ t (hcond.trans hAB.le) hheightB
  exact (not_le_of_gt hSB) (hB.trans (Real.sqrt_le_sqrt hdist))

theorem uniformElliottReal : uniformElliottRealStatement := by
  intro k hk h hd δ hδ
  obtain ⟨A, hA, _, helliott⟩ := uniformElliott hk h hd δ hδ
  let S : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊A⌋₊).filter Nat.Prime, 1 / (p : ℝ)
  let B₀ := max 2 (max A (Real.sqrt (A + S)) + 1)
  refine ⟨B₀, le_max_left _ _, ?_⟩
  intro B x hB hx row hw htest
  have hb₂ : 2 ≤ B := (le_max_left _ _).trans hB
  have hx₂ : 2 ≤ x := hb₂.trans hx
  have hxpos : 0 < x := by linarith
  have hAB : A < B := calc
    A ≤ max A (Real.sqrt (A + S)) := le_max_left _ _
    _ < max A (Real.sqrt (A + S)) + 1 := lt_add_one _
    _ ≤ B₀ := le_max_right _ _
    _ ≤ B := hB
  have hSB : Real.sqrt (A + S) < B := calc
    _ ≤ max A (Real.sqrt (A + S)) := le_max_right _ _
    _ < max A (Real.sqrt (A + S)) + 1 := lt_add_one _
    _ ≤ B₀ := le_max_right _ _
    _ ≤ B := hB
  let N : Positive := ⟨⌊x⌋₊, Nat.floor_pos.mpr (by linarith)⟩
  have hNx : (N.val : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hcorr := helliott B hAB hSB N row hw (by
    intro χ t hcond hfreq
    have hq : (χ.level.val : ℝ) ≤ B := by
      have hlevel : χ.character.conductor = χ.level.val := χ.primitive
      rw [← hlevel]
      exact hcond
    exact htest χ.level χ.character t hq (hfreq.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hNx _) (by linarith))))
  unfold AffineDataSpec.affineCorrelation at hcorr
  rw [norm_div, Complex.norm_natCast, div_lt_iff₀ (by exact_mod_cast N.pos)] at hcorr
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos, div_lt_iff₀ hxpos]
  exact hcorr.trans_le (mul_le_mul_of_nonneg_left hNx hδ.le)

end ComplexShiftLimits
