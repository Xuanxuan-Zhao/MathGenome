import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Counterexample
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Nonmultiplicative
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RandomCorrelation
import Batteries.Tactic.OpenPrivate

namespace ShiftLimits.Classical.Counterexample

open OrdinaryV89
open OrdinaryV89.PredictionSpec (squaredLossDifference)
open CounterexampleSpec
open private ae_all_correlations balanced_of_signs from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Nonmultiplicative

theorem randomPrimeCorrelations : randomPrimeCorrelationsStatement :=
  ⟨RandomCorrelation.extension, RandomCorrelation.finitePrimeLaw,
    RandomCorrelation.secondMomentIdentity, RandomCorrelation.secondMomentBound,
    fun _ => RandomCorrelation.summable_fourth_power_moments, ae_all_correlations⟩

theorem counterexample : CounterexampleSpec.counterexampleStatement := by
  obtain ⟨g, u, hg, hgs, hgc, h₂, h₃, h₇, htranslate, hus, huc, hU, hC, hne, hmul,
    hone, ⟨F, hA, hC₁, hf, hpoint⟩, hP⟩ := Nonmultiplicative.counterexample
  have hfour : g 4 = 1 := by
    change g (2 * 2) = 1
    rw [hg.2 2 2 (by decide) (by decide), h₂, one_mul]
  have hproduct : u 2 * u 3 = 1 := by
    rw [htranslate 2 (by decide), htranslate 3 (by decide)]
    change g 3 * g 4 = 1
    rw [h₃, hfour, one_mul]
  have hsix : u 6 = -1 := (htranslate 6 (by decide)).trans h₇
  let G : C(Fin 1 → ↥K, ℂ) :=
    ⟨fun z => (z 0 : ℂ), continuous_subtype_val.comp (continuous_apply 0)⟩
  refine ⟨g, u, hg, hgs, hgc, h₂, h₃, h₇, htranslate, hus, huc, balanced_of_signs hus huc,
    hU, hC, hproduct, hsix, hne, hmul, hone,
    ⟨F, hA, hC₁, hf, hpoint, G, fun _ => rfl, ?_⟩, hP⟩
  intro N hN
  have hterm (n : ℕ) (hn : n ∈ LocalUniformity.initialSegment N) :
      ‖u n - G (F.point (n : ℤ))‖ ^ 2 - ‖u n‖ ^ 2 = -1 := by
    have hpos : 0 < n := (Finset.mem_Icc.mp hn).1
    change ‖u n - (F.point (n : ℤ) 0 : ℂ)‖ ^ 2 - ‖u n‖ ^ 2 = -1
    rw [hpoint n hpos]
    rcases hus n hpos with h | h <;> simp [h]
  unfold squaredLossDifference
  rw [Finset.sum_congr rfl hterm]
  simp [LocalUniformity.initialSegment, Nat.card_Icc, Nat.cast_ne_zero.mpr hN.ne']

end ShiftLimits.Classical.Counterexample
