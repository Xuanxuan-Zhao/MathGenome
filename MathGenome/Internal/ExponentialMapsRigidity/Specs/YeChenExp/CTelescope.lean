import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTransport
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHeightDef

open Function Set
open scoped BigOperators ENNReal

namespace Specs.YeChenExp.CTelescope

/-- Appendix C.1, equation (3.4). The loss only uses heights below the
upper endpoint, where the marked points are nonzero. -/
def greenWeightedArea_sum_le_type : Prop :=
  ∀ p : ℝ, 1 < p → p < 2 → ∃ C : ℝ, 0 < C ∧
    ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m a b : ℕ},
      CPuzzleDef.PuzzleBoundary c Γ → CPuzzleDef.PuzzleAdmissible c Γ x q m →
      a ≤ b → b ≤ q → ∀ E : ℕ → Set ℂ,
      (∀ i ∈ Finset.Icc a b, MeasurableSet (E i) ∧ E i ⊆ CPuzzleDef.lagPiece c Γ x q m i) →
      (∀ i ∈ Finset.Icc a b, ∀ j ∈ Finset.Icc a b, i < j →
        Disjoint ((Exp.f c)^[j - i] '' E j) (E i)) →
      (∑ i ∈ Finset.Icc a b,
        CWeightedDef.greenWeightedArea (CPuzzleDef.lagPiece c Γ x q m i)
          (CPuzzleDef.lagPoint c x q i) p (E i)) ≤
        CMass.greenWeightedMass p + ENNReal.ofReal
          (C * ∑ i ∈ Finset.Ico a b, min ((CHeightDef.lagHeight c Γ x q m i).toReal ^ p) 1)

end Specs.YeChenExp.CTelescope
