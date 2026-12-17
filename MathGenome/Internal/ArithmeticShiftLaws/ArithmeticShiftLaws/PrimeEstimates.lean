import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.ComplexShiftLimits

open scoped BigOperators
open LocalUniformity (primesUpTo mem_primesUpTo)
open ArithmeticShiftLaws.PrimeEstimatesSpec

namespace ArithmeticShiftLaws.PrimeEstimates

private theorem two_le_of_three_le {x : ℝ} (hx : 3 ≤ x) : 2 ≤ x :=
  (by norm_num : (2 : ℝ) ≤ 3).trans hx

private theorem log_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log x :=
  Real.log_pos ((by norm_num : (1 : ℝ) < 3).trans_le hx)

theorem primeCounting : primeCountingStatement := by
  obtain ⟨C, hC, h⟩ := LocalUniformity.Ordinary.piBound
  exact ⟨C, hC, fun x hx => h x (two_le_of_three_le hx)⟩

private theorem card_primesUpTo (x : ℝ) :
    (primesUpTo x).card = Nat.primeCounting ⌊x⌋₊ := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, hprime⟩ => ⟨hp.2, hprime⟩,
    fun ⟨hp, hprime⟩ => ⟨⟨hprime.one_lt.le, hp⟩, hprime⟩⟩

theorem chebyshev : chebyshevStatement := by
  obtain ⟨C, hC, h⟩ := primeCounting
  refine ⟨C, hC, fun x hx => ?_⟩
  have hlog := log_pos_of_three_le hx
  calc
    (∑ p ∈ primesUpTo x, Real.log (p : ℝ))
        ≤ ∑ _p ∈ primesUpTo x, Real.log x := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hprime, hpx⟩ := (mem_primesUpTo x p).mp hp
          exact Real.log_le_log (by exact_mod_cast hprime.pos) hpx
    _ = (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul, card_primesUpTo]
    _ ≤ (C * (x / Real.log x)) * Real.log x :=
          mul_le_mul_of_nonneg_right (h x hx) hlog.le
    _ = C * x := by rw [mul_assoc, div_mul_cancel₀ _ hlog.ne']

theorem weightedMertens : weightedMertensStatement := ComplexShiftLimits.weightedMertens

theorem reciprocalMertens : reciprocalMertensStatement := ComplexShiftLimits.reciprocalMertens

theorem primeProduct : primeProductStatement := by
  obtain ⟨c, C, hc, hC, h⟩ := LocalUniformity.Ordinary.primeProduct
  refine ⟨C⁻¹, c⁻¹, inv_pos.mpr hC, inv_pos.mpr hc, fun x hx => ?_⟩
  have hlog := log_pos_of_three_le hx
  obtain ⟨hlo, hhi⟩ := h x (two_le_of_three_le hx)
  have hprod := (div_pos hc hlog).trans_le hlo
  dsimp only
  rw [Finset.prod_inv_distrib]
  constructor
  · have h := (inv_le_inv₀ (div_pos hC hlog) hprod).2 hhi
    rw [inv_div, div_eq_mul_inv, mul_comm (Real.log x) C⁻¹] at h
    simpa only [one_div] using h
  · have h := (inv_le_inv₀ hprod (div_pos hc hlog)).2 hlo
    rw [inv_div, div_eq_mul_inv, mul_comm (Real.log x) c⁻¹] at h
    simpa only [one_div] using h

private theorem sum_primeInterval (f : ℕ → ℝ) {x y : ℝ} (hxy : x ≤ y) :
    (∑ p ∈ primesUpTo y \ primesUpTo x, f p) =
      (∑ p ∈ primesUpTo y, f p) - (∑ p ∈ primesUpTo x, f p) := by
  apply Finset.sum_sdiff_eq_sub
  intro p hp
  obtain ⟨hprime, hpx⟩ := (mem_primesUpTo x p).mp hp
  exact (mem_primesUpTo y p).mpr ⟨hprime, hpx.trans hxy⟩

theorem weightedInterval : weightedIntervalStatement := by
  obtain ⟨C, hC, h⟩ := weightedMertens
  refine ⟨C + C, add_nonneg hC hC, fun x y hx hxy => ?_⟩
  have hxpos : 0 < x := (by norm_num : (0 : ℝ) < 3).trans_le hx
  have hypos := hxpos.trans_le hxy
  rw [sum_primeInterval _ hxy, Real.log_div hypos.ne' hxpos.ne']
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (h y (hx.trans hxy)) (h x hx))

theorem reciprocalInterval : reciprocalIntervalStatement := by
  obtain ⟨B, C, hC, h⟩ := reciprocalMertens
  refine ⟨C + C, add_nonneg hC hC, fun x y hx hxy => ?_⟩
  have hy := hx.trans hxy
  have hxlog := log_pos_of_three_le hx
  have hylog := log_pos_of_three_le hy
  have hlogs : Real.log x ≤ Real.log y :=
    Real.log_le_log ((by norm_num : (0 : ℝ) < 3).trans_le hx) hxy
  rw [sum_primeInterval _ hxy, Real.log_div hylog.ne' hxlog.ne', sub_sub_sub_comm,
    ← sub_sub_sub_cancel_right _ _ B]
  calc
    _ ≤ C / Real.log y + C / Real.log x :=
      (abs_sub _ _).trans (add_le_add (h y hy) (h x hx))
    _ ≤ C / Real.log x + C / Real.log x :=
      add_le_add (div_le_div_of_nonneg_left hC hxlog hlogs) le_rfl
    _ = (C + C) / Real.log x := (add_div _ _ _).symm

end ArithmeticShiftLaws.PrimeEstimates
