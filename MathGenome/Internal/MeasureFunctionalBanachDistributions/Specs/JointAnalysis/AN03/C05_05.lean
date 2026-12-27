import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Averages
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch13.RegularShrinking

noncomputable section
universe u
namespace Specs.JointAnalysis.AN03.C05_05
open _root_.D11.Ch03 _root_.D11.Ch13.RegularShrinking
open Specs.D11.Ch03.LebesgueMeasures

/-- The shared statements use the same completed measure and Lebesgue point
as AN03.Averages. Arbitrary filters include sequences at infinity. -/
def regular_shrinking : Prop := Specs.D11.Ch13.RegularShrinking.regular_shrinking.{u}

def cubes_shrinking : Prop := Specs.D11.Ch13.RegularShrinking.cubes_shrinking.{u}

def cube_families_shrinking : Prop :=
  Specs.D11.Ch13.RegularShrinking.cube_families_shrinking.{u}

/-- The same fraction works for every orientation and choice of faces,
even if the reference point is on the boundary. -/
def cube_fraction : Prop :=
  ∀ {d : ℕ} [NeZero d] (e : Point d ≃ᵢ Point d) (s : ℝ), 0 < s →
    ∀ (Q : Set (Point d)), openCube e s ⊆ Q → Q ⊆ closedCube e s →
    ∀ x ∈ closedCube e s,
      0 < ((4 * Real.sqrt d) ^ d)⁻¹ ∧
      Q ⊆ Metric.ball x (2 * Real.sqrt d * s) ∧
      ENNReal.ofReal (((4 * Real.sqrt d) ^ d)⁻¹) *
        lebesgue_value d (Metric.ball x (2 * Real.sqrt d * s)) ≤ lebesgue_value d Q

end Specs.JointAnalysis.AN03.C05_05
