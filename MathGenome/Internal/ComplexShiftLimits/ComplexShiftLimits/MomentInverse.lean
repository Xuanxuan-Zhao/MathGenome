import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MomentInverse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MixedInverse
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits

open Companion.ArrayDataSpec Companion.AnalyticDataSpec MixedInverseSpec
open ShiftLimits.MomentsSpec
open private delta_le_four_mul from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MixedInverse

/-- A surviving moment supplies primitive twists for every contributing signed
power, with both height bounds on the cutoffs giving the observed law. -/
theorem momentInverse : MomentInverseSpec.momentInverseStatement := by
  classical
  intro f N X hlim H a hmoment
  let S := H.filter fun h => a h ≠ 0
  have hmonomial (x : ℤ → Circle) : circleMonomial S a x = circleMonomial H a x := by
    unfold circleMonomial
    apply Finset.prod_filter_of_ne
    intro h _ hh ha
    exact hh (by simp [ha])
  let e : Fin S.card ≃ S := S.equivFin.symm
  let shifts (i : Fin S.card) : ℤ := e i
  let phases (i : Fin S.card) : ShiftSpec.Phase := f ^ a (shifts i)
  let ψ : PeriodicWeight 1 := fun _ => ⟨1, by change ‖(1 : ℂ)‖ ≤ 1; simp⟩
  have havg (M : ℕ+) :
      mixedCorrelation M ψ shifts phases =
        ShiftLimits.ShiftEndpointSpec.signedMean (M : ℕ)
          (fun n => circleMonomial H a (fun h => f.circleExtend (n + h))) := by
    unfold mixedCorrelation ShiftLimits.ShiftEndpointSpec.signedMean ShiftLimits.Phase.mean
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    change (1 : ℂ) * _ = circleMonomial H a (fun h => f.circleExtend ((n : ℤ) + h))
    rw [one_mul, ← hmonomial]
    unfold circleMonomial
    rw [← Finset.prod_coe_sort S]
    simp only [phases, ShiftLimits.Phase.circleExtend, ShiftLimits.Phase.zpow_eval,
      Circle.coe_zpow, shifts]
    exact e.prod_comp (fun h : S => (f.circleExtend ((n : ℤ) + h) : ℂ) ^ a h)
  have hconv : Tendsto (fun j => mixedCorrelation (N j) ψ shifts phases) atTop
      (𝓝 (processMoment X H a)) := by
    simp_rw [havg]
    exact ShiftLimits.PhaseAverage.tendsto_pathMoment
      (fun _ => f.circleExtend) N X H a hlim
  let δ := ‖processMoment X H a‖ / 2
  have hnorm : 0 < ‖processMoment X H a‖ := norm_pos_iff.mpr hmoment
  have hδ : 0 < δ := half_pos hnorm
  have hlarge : ∀ᶠ j in atTop, δ ≤ ‖mixedCorrelation (N j) ψ shifts phases‖ :=
    ((tendsto_order.1 hconv.norm).1 δ (half_lt_self hnorm)).mono fun _ hj => hj.le
  by_cases hS : S.Nonempty
  · obtain ⟨A, hA, hinv⟩ := mixedInverse S.card shifts 1 δ
      (Finset.card_pos.mpr hS) (Subtype.val_injective.comp e.injective) hδ
    have hbase : ∀ᶠ j in atTop, A ≤ ((N j : ℕ) : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hlim.1).eventually_ge_atTop A
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hbase.and hlarge)
    let s := max 2 S.card
    let B : ℕ := (Finset.range J).sup fun j => (N j : ℕ)
    let C := max A (max ((s : ℝ) + 1) (4 * (B : ℝ)))
    have hAC : A ≤ C := le_max_left _ _
    have hsC : (s : ℝ) + 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hBC : 4 * (B : ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hC : 0 < C := hA.trans_le hAC
    refine ⟨C, hC, ?_⟩
    intro j h hh ha
    by_cases hj : J ≤ j
    · let i := e.symm ⟨h, Finset.mem_filter.mpr ⟨hh, ha⟩⟩
      obtain ⟨χ, t, hχ, ht, hd⟩ := hinv (N j) ψ phases (hJ j hj).2 i
      have hi : shifts i = h := congrArg Subtype.val (e.apply_symm_apply _)
      have hN : (1 : ℝ) ≤ ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).pos
      have hNpos : (0 : ℝ) < ((N j : ℕ) : ℝ) := zero_lt_one.trans_le hN
      refine ⟨χ, t, hχ.trans hAC, ?_,
        ht.trans (mul_le_mul_of_nonneg_right hAC (by positivity)), ?_⟩
      · calc
          |t| ≤ A * ((N j : ℕ) : ℝ) ^ s := ht
          _ ≤ ((N j : ℕ) : ℝ) * ((N j : ℕ) : ℝ) ^ s :=
            mul_le_mul_of_nonneg_right (hJ j hj).1 (by positivity)
          _ = ((N j : ℕ) : ℝ) ^ ((s : ℝ) + 1) := by
            rw [Real.rpow_add hNpos, Real.rpow_natCast, Real.rpow_one, mul_comm]
          _ ≤ ((N j : ℕ) : ℝ) ^ C := Real.rpow_le_rpow_of_exponent_le hN hsC
      · simpa only [phases, hi] using hd.trans hAC
    · let χ : ResidueSpec.ModelCharacter := LocalUniformity.ModelSpec.zeroPair.xi
      have hNjB : ((N j : ℕ) : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun i => (N i : ℕ))
          (Finset.mem_range.mpr (lt_of_not_ge hj))
      refine ⟨χ, 0, ?_, by rw [abs_zero]; positivity,
        by rw [abs_zero]; positivity, ?_⟩
      · rw [show χ.character.conductor = 1 from χ.primitive, Nat.cast_one]
        exact (le_add_of_nonneg_left (Nat.cast_nonneg s)).trans hsC
      · exact (delta_le_four_mul _ _ _).trans
          ((mul_le_mul_of_nonneg_left hNjB (by norm_num)).trans hBC)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro _ h hh ha
    exact (hS ⟨h, Finset.mem_filter.mpr ⟨hh, ha⟩⟩).elim

end ComplexShiftLimits
