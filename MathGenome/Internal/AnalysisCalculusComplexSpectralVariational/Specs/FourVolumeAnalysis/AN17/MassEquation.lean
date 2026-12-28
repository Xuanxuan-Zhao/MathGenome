import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MassEnergy

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev
open scoped RealInnerProductSpace
open FourVolumeAnalysis.AN17.MassEnergy.Spec
namespace FourVolumeAnalysis.AN17.MassEquation.Spec

/-- The single real component is paired using the Euclidean inner product on ℝ¹. -/
def WeakEquation : Prop :=
  ∀ {d : ℕ} [NeZero d] (p : ℝ) (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ)))
    (m : ℝ), 0 < m → ∀ u : Space d, MassValue u = m →
    (EnergyValue p hp u : EReal) = InfimumValue p hp m →
    let V := value (⊤ : Opens (Domain d)) 1 Exponent.two
    let G := gradient (⊤ : Opens (Domain d)) 1 Exponent.two
    let ω := ((∫ x, ‖V u x‖ ^ p) - ‖G u‖ ^ 2) / m
    0 < ω ∧ ∀ h : Space d,
      (∫ x, ⟪G u x, G h x⟫) + ω * (∫ x, ⟪V u x, V h x⟫) =
        ∫ x, ‖V u x‖ ^ (p - 2) * ⟪V u x, V h x⟫

end FourVolumeAnalysis.AN17.MassEquation.Spec
