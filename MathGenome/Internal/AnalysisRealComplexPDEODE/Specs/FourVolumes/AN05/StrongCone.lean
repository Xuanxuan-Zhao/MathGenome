import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Currents
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FormCalculus

noncomputable section
namespace FourVolumes.AN05.StrongCone

/-- A single finite family works for all constant forms in this dimension and degree. -/
def spanningFamily : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → m ≤ n →
  ∃ (r : ℕ) (a : Fin r → Fin m → Cn n) (C : ℝ), 0 < C ∧
    (∀ k, StronglyPositive m ((C : ℂ) • wedgePower (beta n) m - elementaryProduct (a k))) ∧
    (∀ f : CoordForm n ℂ, HasBidegree m m f →
      f ∈ Submodule.span ℂ (Set.range fun k => elementaryProduct (a k))) ∧
    (∀ f : CoordForm n ℂ, HasBidegree m m f → FormCalculus.barForm f = f →
      f ∈ Submodule.span ℝ (Set.range fun k => elementaryProduct (a k)))

end FourVolumes.AN05.StrongCone
