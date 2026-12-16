import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Patterns
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SignPatterns

open OrdinaryV89 OrdinaryV89.SignPatternsSpec
open scoped BigOperators

namespace ShiftLimits.Classical.Patterns

open _root_.Classical

theorem liouvilleFrequency : Spec.liouvilleFrequency := by
  intro k h hh σ
  simpa [liouvilleFrequencyStatement, shifted, shiftForm, AffineForm.eval,
    ClassicalFactor.sequence] using OrdinaryV89.SignPatterns.liouvilleFrequency h hh σ

theorem moebiusFrequency : Spec.moebiusFrequency := by
  intro k h hh A σ
  simpa [moebiusFrequencyStatement, shifted, shiftForm, AffineForm.eval,
    ClassicalFactor.sequence, shiftEuler, Spec.primeSquareFactor]
    using OrdinaryV89.SignPatterns.moebiusFrequency h hh A σ

private theorem primeSquareFactor_mem_Icc {k : ℕ} (h : Fin k → ℤ)
    (I : Finset (Fin k)) (p : ℕ) :
    Spec.primeSquareFactor h I p ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hp : p.Prime
  · let _ : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hcard : (I.image (fun i => (h i : ZMod (p ^ 2)))).card ≤ p ^ 2 := by
      simpa only [ZMod.card] using
        (Finset.card_le_univ (s := I.image (fun i => (h i : ZMod (p ^ 2)))))
    have hp2 : 0 < (p : ℝ) ^ 2 := pow_pos (by exact_mod_cast hp.pos) _
    rw [Spec.primeSquareFactor, ite_eq_left hp]
    exact ⟨sub_nonneg.mpr ((div_le_one hp2).mpr (by exact_mod_cast hcard)),
      sub_le_self _ (by positivity)⟩
  · simp [Spec.primeSquareFactor, hp]

theorem shiftEulerProduct : Spec.shiftEulerProduct := by
  intro k h I
  let f := Spec.primeSquareFactor h I
  have lower p : 0 ≤ f p := (primeSquareFactor_mem_Icc h I p).1
  have upper p : f p ≤ 1 := (primeSquareFactor_mem_Icc h I p).2
  have hanti := Finset.prod_anti_set_of_le_one₀ lower upper
  have hbounded : BddBelow (Set.range fun s : Finset ℕ => ∏ p ∈ s, f p) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact Finset.prod_nonneg fun p _ => lower p
  have hm : Multipliable f :=
    ⟨_, tendsto_atTop_isGLB hanti (isGLB_csInf (Set.range_nonempty _) hbounded)⟩
  refine ⟨hm.hasProd, ?_, ?_⟩
  · rintro rfl
    simp [Spec.primeSquareFactor]
  · intro hz
    exact (hasProd_zero_of_exists_eq_zero hz).tprod_eq

theorem adjacentFourDisjoint : Spec.adjacentFourDisjoint := by
  intro n
  omega

theorem translatedFourCoincide : Spec.translatedFourCoincide := by
  intro n
  omega

end ShiftLimits.Classical.Patterns
