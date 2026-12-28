import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Geometry.KirszbraunValentine

namespace FourVolumeAnalysis.AN09

/-- AN09-D03-03. Restrict a Kirszbraun–Valentine extension to one additional point. -/
theorem onePointExtension {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (D : Set H) (F : D → H)
    (hF : ∀ x y : D, ‖F x - F y‖ ≤ ‖(x : H) - (y : H)‖) (q : H) :
    ∃ G : ↥(D ∪ {q}) → H,
      (∀ x y : ↥(D ∪ {q}), ‖G x - G y‖ ≤ ‖(x : H) - (y : H)‖) ∧
      ∀ x : D, G ⟨x.val, Or.inl x.property⟩ = F x := by
  obtain ⟨g, hg, hext⟩ :=
    ExpandedFA.Geometry.KirszbraunValentine.extend_contraction_real D F hF
  exact ⟨fun x => g x.val, fun x y => hg x.val y.val, fun x => hext x⟩

end FourVolumeAnalysis.AN09
