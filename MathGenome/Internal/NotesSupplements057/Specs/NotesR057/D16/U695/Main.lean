import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U695.Distance

/-! R057-D16-695. The finite-exponent translation example. -/
open MeasureTheory ExpandedFA.PartV.SchurLp
open scoped ENNReal
namespace NotesR057.D16.U695

def MainSpec : Prop :=
  ∀ (K : Type) [RCLike K] (p : ℝ≥0∞) (hp : 1 ≤ p), p ≠ ∞ →
    letI : Fact (1 ≤ p) := ⟨hp⟩
    let E := Lp K p (volume : Measure ℝ)
    (∃ T : E →L[K] E, ‖T‖ ≤ 1 ∧
      (∀ f : E, (∀ᵐ x ∂volume, Integrable (fun y => box K (x,y) * f y) volume) ∧
        (T f : ℝ → K) =ᵐ[volume] kernelValue volume (box K) f) ∧
      ¬ IsCompactOperator T) ∧
    ∀ T : E →L[K] E,
      (∀ f : E, (T f : ℝ → K) =ᵐ[volume] kernelValue volume (box K) f) →
      ¬ IsCompactOperator T ∧
      ∃ (u : ℕ → E) (h : ∀ j, MemLp (triangle K j) p volume),
        (∀ j, (u j : ℝ → K) =ᵐ[volume] input K j ∧ ‖u j‖ = 1 ∧
          T (u j) = (h j).toLp _) ∧
        ∀ j m, j ≠ m →
          dist (T (u j)) (T (u m)) = (2 : ℝ) ^ (1 / p.toReal) * ‖(h 0).toLp _‖ ∧
          0 < (2 : ℝ) ^ (1 / p.toReal) * ‖(h 0).toLp _‖

end NotesR057.D16.U695
