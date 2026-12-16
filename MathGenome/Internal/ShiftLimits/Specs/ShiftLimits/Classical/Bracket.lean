import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApTopBracket

/-! Appendix A, “Repeated variables in the top bracket”.
The distinguished slot is `none`, with the other slots indexed by `A`.
A block assignment specifies the ordered partition by its fibers. -/

namespace Specs.ShiftLimits.Classical.Bracket

open OrdinaryV89.ApTopBracket
open scoped BigOperators _root_.Classical

universe uA uB uR uK

def CoefficientFormula : Prop :=
  ∀ {A : Type uA} {B : Type uB} {R : Type uR} {K : Type uK}
    [Fintype A] [Fintype B] [Fintype R] [Field K] [CharZero K]
    (β : B → MultiDegree R) (firstBlock : B),
    (∀ b, 0 < degree (β b)) →
    (∑ b, degree (β b)) = Fintype.card (Option A) →
    ∀ slope : Option A → R → K,
      partitionCoefficient β firstBlock slope =
        ((∏ b, multiFactorial (β b) : ℕ) : K)⁻¹ *
          ∑ r ∈ Finset.univ.filter (fun r => 0 < β firstBlock r),
            (β firstBlock r : K) * (multiFactorial (removeOne (totalDegree β) r) : K) *
              slope none r *
                slotCoefficient (removeOne (totalDegree β) r) (fun i => slope (some i))

def SymmetricMultilinearity : Prop :=
  ∀ {A : Type uA} {B : Type uB} {R : Type uR} {K : Type uK}
    [Fintype A] [Fintype B] [Fintype R] [Field K] [CharZero K]
    (β : B → MultiDegree R) (firstBlock : B),
    (∀ b, 0 < degree (β b)) →
    (∑ b, degree (β b)) = Fintype.card (Option A) →
    ∃ m : MultilinearMap K (fun _ : Option A => R → K) K,
      (∀ slope, m slope = partitionCoefficient β firstBlock slope) ∧
      ∀ (π : Equiv.Perm A) slope, m (slope ∘ Equiv.optionCongr π) = m slope

/-- The first block has index (1,1) and the second has index (1,0). -/
def exampleDegrees (block coordinate : Fin 2) : ℕ :=
  if block = 0 ∨ coordinate = 0 then 1 else 0

/-- Slots one, two and three are represented by `none`, `some 0`, and `some 1`.
Variables one and two are represented by `0` and `1`. -/
def RepeatedVariableExample : Prop :=
  ∀ {K : Type uK} [Field K] [CharZero K] (slope : Option (Fin 2) → Fin 2 → K),
    partitionCoefficient exampleDegrees 0 slope =
      slope none 0 * (slope (some 0) 0 * slope (some 1) 1 +
        slope (some 0) 1 * slope (some 1) 0) +
      2 * slope none 1 * slope (some 0) 0 * slope (some 1) 0

end Specs.ShiftLimits.Classical.Bracket
