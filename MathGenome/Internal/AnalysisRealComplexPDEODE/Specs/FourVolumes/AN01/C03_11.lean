import MathGenome.SingleVariableAnalysis.Continuity

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01

def intervalsAndMonotoneInverses : Prop :=
  ∀ (I : Set ℝ) (f : I → ℝ), RealInterval I → Continuous f →
    RealInterval (Set.range f) ∧
      (StrictMono f ∨ StrictAnti f →
        ∃ g : Set.range f → I, Continuous g ∧
          (∀ x : I, g ⟨f x, x, rfl⟩ = x) ∧
          (∀ y : Set.range f, f (g y) = y.val))

end Specs.FourVolumes.AN01
