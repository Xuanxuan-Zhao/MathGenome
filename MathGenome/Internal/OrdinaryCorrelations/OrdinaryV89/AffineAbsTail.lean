import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineAbsTail
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

open scoped BigOperators

namespace OrdinaryV89

namespace AffineAbsTail

noncomputable abbrev absoluteDivisorTail := OrdinaryV89.absoluteDivisorTail

end AffineAbsTail

private theorem card_prefix_multiples (y : ℝ) (d : ℕ) :
    ((prefixIndices y).filter (fun u => d ∣ u)).card = Nat.floor (y / (d : ℝ)) := by
  have hprefix : prefixIndices y = Finset.Ioc 0 (Nat.floor y) := by
    ext u
    simp [prefixIndices, LocalUniformity.initialSegment, Finset.mem_Icc, Finset.mem_Ioc,
      Nat.succ_le_iff]
  rw [hprefix, Nat.Ioc_filter_dvd_card_eq_div, Nat.floor_div_natCast]

theorem sum_absoluteDivisorTail : AffineAbsTailSpec.sumAbsoluteDivisorTailStatement := by
  intro w hw D _hD y hy
  let f (d : ℕ) : ℝ := if D < d then ‖w d‖ * (Nat.floor (y / (d : ℝ)) : ℝ) else 0
  let g (d : ℕ) : ℝ := if D < d then ‖w d‖ / (d : ℝ) else 0
  change (∑ u ∈ prefixIndices y, absoluteDivisorTail w D u) = ∑' d, f d
      ∧ (∑' d, f d) ≤ y * ∑' d, g d
  have hsupport (d : ℕ) (hd : d ∉ prefixIndices y) : f d = 0 := by
    by_cases hcut : D < d
    · have hdpos : 0 < d := (Nat.zero_le D).trans_lt hcut
      have hlt : Nat.floor y < d := by
        by_contra! hle
        exact hd (Finset.mem_Icc.mpr ⟨hdpos, hle⟩)
      simp [f, hcut, Nat.floor_div_natCast, Nat.div_eq_of_lt hlt]
    · simp [f, hcut]
  have hdivisors (u : ℕ) (hu : u ∈ prefixIndices y) :
      absoluteDivisorTail w D u =
        ∑ d ∈ prefixIndices y, if D < d then (if d ∣ u then ‖w d‖ else 0) else 0 := by
    have hu' := (mem_prefixIndices y u).mp hu
    have hfilter : u.divisors.filter (fun d => D < d) =
        (prefixIndices y).filter (fun d => D < d ∧ d ∣ u) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdu, _⟩, hdD⟩
        exact ⟨(mem_prefixIndices y d).mpr ⟨(Nat.zero_le D).trans_lt hdD,
          (Nat.cast_le.mpr (Nat.le_of_dvd hu'.1 hdu)).trans hu'.2⟩, hdD, hdu⟩
      · rintro ⟨_, hdD, hdu⟩
        exact ⟨⟨hdu, Nat.ne_of_gt hu'.1⟩, hdD⟩
    rw [absoluteDivisorTail, hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hcut : D < d <;> simp [hcut]
  rw [tsum_eq_sum hsupport]
  constructor
  · calc
      (∑ u ∈ prefixIndices y, absoluteDivisorTail w D u) =
          ∑ u ∈ prefixIndices y, ∑ d ∈ prefixIndices y,
            if D < d then (if d ∣ u then ‖w d‖ else 0) else 0 :=
        Finset.sum_congr rfl hdivisors
      _ = ∑ d ∈ prefixIndices y, ∑ u ∈ prefixIndices y,
            if D < d then (if d ∣ u then ‖w d‖ else 0) else 0 := Finset.sum_comm
      _ = ∑ d ∈ prefixIndices y, f d := by
        apply Finset.sum_congr rfl
        intro d _
        by_cases hcut : D < d
        · simp only [f, ite_eq_left hcut]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_prefix_multiples, mul_comm]
        · simp [f, hcut]
  · have hg : Summable g := by
      refine Summable.of_nonneg_of_le (g := g) ?_ ?_ hw
      · intro d
        unfold g
        split <;> positivity
      · intro d
        by_cases hcut : D < d <;> simp [g, hcut, div_nonneg]
    have hle (d : ℕ) : f d ≤ y * g d := by
      by_cases hcut : D < d
      · simp only [f, g, ite_eq_left hcut]
        calc
          _ ≤ ‖w d‖ * (y / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (norm_nonneg _)
          _ = y * (‖w d‖ / (d : ℝ)) := by rw [← mul_div_assoc, mul_comm, mul_div_assoc]
      · simp [f, g, hcut]
    rw [← tsum_mul_left]
    calc
      ∑ d ∈ prefixIndices y, f d ≤ ∑ d ∈ prefixIndices y, y * g d :=
        Finset.sum_le_sum fun d _ => hle d
      _ ≤ ∑' d, y * g d :=
        (hg.mul_left y).sum_le_tsum _ (fun d _ => by
          apply mul_nonneg hy
          unfold g
          split <;> positivity)

end OrdinaryV89
