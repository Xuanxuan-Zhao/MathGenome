import Mathlib.Analysis.InnerProductSpace.Basic

namespace Specs.FourVolumeAnalysis.AN09

/-- AN09-D03-03. Contractions in this section have Lipschitz constant at most one. -/
def onePointExtension : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (D : Set H) (F : D → H),
    (∀ x y : D, ‖F x - F y‖ ≤ ‖(x : H) - (y : H)‖) →
    ∀ q : H, ∃ G : ↥(D ∪ {q}) → H,
      (∀ x y : ↥(D ∪ {q}), ‖G x - G y‖ ≤ ‖(x : H) - (y : H)‖) ∧
      ∀ x : D, G ⟨x.val, Or.inl x.property⟩ = F x

end Specs.FourVolumeAnalysis.AN09
