import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Differential.InverseFunction

namespace Specs.FourVolumeAnalysis.AN02

/-- AN02-D01-01. The same open neighborhoods work for every regularity
order, including smoothness. The ambient representative is arbitrary off U. -/
def banach_inverse_function : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (U : Set X) (F : X → Y) (a : X), IsOpen U → a ∈ U →
    ContDiffOn ℝ 1 F U → Function.Bijective (fderiv ℝ F a) →
    ∃ e : OpenPartialHomeomorph X Y,
      (e : X → Y) = F ∧ a ∈ e.source ∧ e.source ⊆ U ∧ F a ∈ e.target ∧
      (∀ x ∈ e.source, e.symm (F x) = x) ∧
      (∀ y ∈ e.target, F (e.symm y) = y) ∧
      ContDiffOn ℝ 1 e.symm e.target ∧
      (∀ x ∈ e.source, (fderiv ℝ F x).IsInvertible) ∧
      (∀ y ∈ e.target, fderiv ℝ e.symm y = (fderiv ℝ F (e.symm y)).inverse) ∧
      (∀ k : WithTop ℕ∞, ContDiffOn ℝ k F U → ContDiffOn ℝ k e.symm e.target)

end Specs.FourVolumeAnalysis.AN02
