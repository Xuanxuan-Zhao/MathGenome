import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U695.Triangle

open MeasureTheory
open scoped ENNReal
namespace NotesR057.D16.U695

/-- Exact positive separation of the translated box convolution images.
The translate with index zero is the unshifted triangle. -/
def DistanceSpec : Prop :=
  ∀ (K : Type) [RCLike K] (p : ℝ≥0∞) (hp : 1 ≤ p), p ≠ ∞ →
    letI : Fact (1 ≤ p) := ⟨hp⟩
    ∃ h : ∀ j, MemLp (triangle K j) p volume,
      ∀ j m : ℕ, j ≠ m →
        dist ((h j).toLp _) ((h m).toLp _) =
          (2 : ℝ) ^ (1 / p.toReal) * ‖(h 0).toLp _‖ ∧
        0 < (2 : ℝ) ^ (1 / p.toReal) * ‖(h 0).toLp _‖

end NotesR057.D16.U695
