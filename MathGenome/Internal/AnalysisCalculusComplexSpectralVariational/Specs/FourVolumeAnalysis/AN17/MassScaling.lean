import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MassEnergy

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev
open FourVolumeAnalysis.AN17.MassEnergy.Spec

namespace FourVolumeAnalysis.AN17.MassScaling.Spec

def Scaling : Prop :=
  ∀ {d : ℕ} [NeZero d] (r : ℝ), 0 < r → ∀ y : Domain d,
    ∃ T : Space d ≃ Space d, ∀ u : Space d,
      (∀ᵐ x ∂volume, value ⊤ 1 Exponent.two (T u) x =
        r ^ ((d : ℝ) / 2) • value ⊤ 1 Exponent.two u (r • (x - y))) ∧
      (∀ᵐ x ∂volume, gradient ⊤ 1 Exponent.two (T u) x =
        (r ^ ((d : ℝ) / 2) * r) • gradient ⊤ 1 Exponent.two u (r • (x - y))) ∧
      MassValue (T u) = MassValue u ∧
      ‖gradient ⊤ 1 Exponent.two (T u)‖ ^ 2 =
        r ^ 2 * ‖gradient ⊤ 1 Exponent.two u‖ ^ 2 ∧
      ∀ p : ℝ, (∫ x : Domain d, ‖value ⊤ 1 Exponent.two (T u) x‖ ^ p) =
        r ^ ((d : ℝ) * (p - 2) / 2) * ∫ x : Domain d, ‖value ⊤ 1 Exponent.two u x‖ ^ p

def Translation : Prop :=
  ∀ {d : ℕ} [NeZero d] (y : Domain d),
    ∃ T : Space d ≃ Space d, ∀ u : Space d,
      (∀ᵐ x ∂volume, value ⊤ 1 Exponent.two (T u) x = value ⊤ 1 Exponent.two u (x - y)) ∧
      (∀ᵐ x ∂volume, gradient ⊤ 1 Exponent.two (T u) x = gradient ⊤ 1 Exponent.two u (x - y)) ∧
      MassValue (T u) = MassValue u ∧
      ‖gradient ⊤ 1 Exponent.two (T u)‖ ^ 2 = ‖gradient ⊤ 1 Exponent.two u‖ ^ 2 ∧
      (∀ p : ℝ, (∫ x : Domain d, ‖value ⊤ 1 Exponent.two (T u) x‖ ^ p) =
        ∫ x : Domain d, ‖value ⊤ 1 Exponent.two u x‖ ^ p) ∧
      ∀ p hp, EnergyValue p hp (T u) = EnergyValue p hp u

end FourVolumeAnalysis.AN17.MassScaling.Spec
