import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles

open MeasureTheory

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

/-- A selected block of large packets is controlled by the maximal function of the
full upper-tree synthesis, at every point of the same spatial interval. -/
noncomputable def UpperTreeBlockMaximal : Prop := by
  classical
  exact
    ∀ (φ : SchwartzMap ℝ ℂ), AdmissibleProfile φ → ∃ C : ℝ, 0 < C ∧
      ∀ (T : Finset Tile) (Q : Tile), IsUpperTree T Q →
      ∀ (b : Tile → ℂ) (J : DyadicInterval) (N : ℝ → ℝ) (x y : ℝ),
        x ∈ J.carrier → y ∈ J.carrier →
        ‖∑ P ∈ T.filter (fun P => 4 * J.length ≤ P.length ∧
            N x ∈ P.frequency.right.carrier), b P * packet φ P x‖ₑ ≤
          ENNReal.ofReal C *
            intervalMaximal (fun z => ∑ P ∈ T, b P * packet φ P z) y

end Specs.FourierAN06.TimeFrequency
