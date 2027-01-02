import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ExactColumns
import Mathlib.Order.Monotone.Basic

namespace PC2D1.FND05.C03_09
open Oracle

private theorem representative (d : SetDegree) : ∃ X, degree X = d :=
  Quot.inductionOn d fun X => ⟨X, rfl⟩

theorem exactPairsAndFailureOfMeets : Expected.exactPairsAndFailureOfMeets := by
  intro o hle
  have exactPair : ∀ a : ℕ → SetDegree, Monotone a →
      ∃ b c : SetDegree, ∀ d, d ≤ b ∧ d ≤ c ↔ ∃ n, d ≤ a n := by
    intro a ha
    choose A hA using fun n => representative (a n)
    have inc : ∀ n, turingLE (A n) (A (n+1)) := by
      intro n
      apply (hle _ _).mp
      rw [hA, hA]
      exact ha (Nat.le_succ n)
    obtain ⟨B,C,hB,hC,_,common⟩ := exactColumns A inc
    refine ⟨degree B, degree C, fun d => ?_⟩
    obtain ⟨D,rfl⟩ := representative d
    rw [hle, hle]
    constructor
    · rintro ⟨⟨e,he⟩,⟨j,hj⟩⟩
      refine ⟨FND04.PairData.pairT e j, ?_⟩
      rw [← hA, hle]
      exact common e j (characteristic D) he hj
    · rintro ⟨n,hn⟩
      rw [← hA, hle] at hn
      exact ⟨hn.trans (hB n).1, hn.trans (hC n).1⟩
  refine ⟨exactPair, ?_⟩
  · let a := fun n => degree (iterJump ∅ n)
    have inc : Monotone a := monotone_nat_of_le_succ fun n =>
      (hle _ _).mpr (C03_02.belowJump (iterJump ∅ n))
    obtain ⟨b,c,h⟩ := exactPair a inc
    refine ⟨b,c,?_⟩
    rintro ⟨m,mb,mc,greatest⟩
    obtain ⟨n,hn⟩ := (h m).mp ⟨mb,mc⟩
    have next := (h (a (n+1))).mpr ⟨n+1, le_rfl⟩
    exact C03_02.jumpNotBelow (iterJump ∅ n)
      ((hle _ _).mp ((greatest _ next.1 next.2).trans hn))

/-- Specialization to the quotient order on Turing degrees. -/
theorem degreeExactPairsAndFailureOfMeets :
    (∀ a : ℕ → SetDegree, Monotone a →
      ∃ b c : SetDegree, ∀ d, d ≤ b ∧ d ≤ c ↔ ∃ n, d ≤ a n) ∧
    (∃ b c : SetDegree, ¬ ∃ m, m ≤ b ∧ m ≤ c ∧
      ∀ d, d ≤ b → d ≤ c → d ≤ m) :=
  exactPairsAndFailureOfMeets SetDegree.degree_le

end PC2D1.FND05.C03_09
