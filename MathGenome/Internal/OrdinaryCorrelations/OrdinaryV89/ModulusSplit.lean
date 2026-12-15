import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModulusSplit
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TransferData
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pieces

open Filter LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.ModulusSplit

open ModulusSplitSpec TerminalDataSpec SpScaleSpec Classical

noncomputable section

abbrev coefficient : coefficientType := @ModulusSplitSpec.coefficient
abbrev characterCoefficient : characterCoefficientType := @ModulusSplitSpec.characterCoefficient

theorem coefficient_bounds : coefficientBoundsStatement :=
  Pieces.coefficient_bounds

theorem coprime_deletion : coprimeDeletionStatement := by
  intro ι F t X Y h P ν hdata
  exact Pieces.coprime_deletion F t X Y h P ν
    (TransferData.terminalData_to_companion F t X Y h P ν hdata)

theorem modulus_tail : modulusTailStatement := by
  intro ι F t X Y h P ν hdata
  exact Pieces.modulus_tail F t X Y h P ν
    (TransferData.terminalData_to_companion F t X Y h P ν hdata)

private theorem coprimeWeight_nonneg (t : TerminalParameters) (X P : ℝ) (ν : ℕ → ℝ)
    (hν : IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) ν) (Q n : ℕ) :
    0 ≤ coprimeW t X P ν Q n := by
  have hband (j : Fin 2) : 0 ≤ bandMark t X j n := by
    unfold bandMark bandWeight harmonicMass
    positivity
  have hdraw : 0 ≤ coprimeW₀ t P ν Q n := by
    unfold coprimeW₀ weightedAverage
    apply Finset.sum_nonneg
    intro ps hps
    have hmass : 0 ≤ ∏ j : Fin t.sStar, ν (ps j) :=
      Finset.prod_nonneg fun j _ => hν.1 _ (Fintype.mem_piFinset.mp hps j)
    exact smul_nonneg hmass (by dsimp only; split <;> positivity)
  exact mul_nonneg (mul_nonneg hdraw (hband 1)) (hband 0)

theorem total_deletion : totalDeletionStatement := by
  intro ι F t X Y h P ν hdata ε hε
  obtain ⟨K₁, hK₁, hdelete⟩ := coprime_deletion F t X Y h P ν hdata ε hε
  obtain ⟨K₂, _, htail⟩ := modulus_tail F t X Y h P ν hdata ε hε
  have hprob := hdata.2.2.2.2.2.2.2.2.1
  have hL := (Real.tendsto_log_atTop.comp hdata.2.1.1).eventually_ge_atTop 0
  refine ⟨max K₁ K₂, hK₁.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hdelete, htail, hprob, hL] with i hdelete htail hprob hL
  intro Q N hQ S hS
  let w := W t (X i) (P i) (ν i)
  let w' := coprimeW t (X i) (P i) (ν i) Q
  let small (n : ℕ) := (modulusPart Q n : ℝ) ≤ L (X i)
  have hterm (n : ℕ) :
      |w n - (if small n then w' n else 0)| ≤
        |w n - w' n| + (if L (X i) < (modulusPart Q n : ℝ) then w' n else 0) := by
    by_cases hn : (modulusPart Q n : ℝ) ≤ L (X i)
    · simp [small, hn, not_lt_of_ge hn]
    · have habs := abs_add_le (w n - w' n) (w' n)
      rw [sub_add_cancel, abs_of_nonneg (coprimeWeight_nonneg t (X i) (P i) (ν i) hprob.2.2 Q n)]
        at habs
      simpa [small, hn, lt_of_not_ge hn] using habs
  have hsum := Finset.sum_le_sum (fun n (_ : n ∈ S) => hterm n)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  refine hsum.trans ((add_le_add (hdelete Q N hQ S hS) (htail Q N hQ S hS)).trans ?_)
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg N))
      (Real.rpow_nonneg hL _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg N))
      (Real.rpow_nonneg hL _))

theorem piece_expansion : pieceExpansionStatement := by
  intro t X Y h P ν r a Q _ Ω c x ht
  exact Pieces.piece_expansion t X Y h P ν r a Q Ω c x
    (TransferData.admissible_to_companion t ht)

end

end OrdinaryV89.ModulusSplit
