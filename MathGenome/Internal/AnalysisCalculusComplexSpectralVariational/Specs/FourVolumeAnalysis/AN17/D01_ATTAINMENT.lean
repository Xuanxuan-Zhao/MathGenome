import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_RELAXATION

open MeasureTheory VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.AttainmentSpecs

/-- Corollary 6.10. Every affine datum has a Sobolev representative.
For each class the relaxed minimum is the original greatest lower bound. -/
def attainment : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {p : Exponent} {α C : ℝ}
    {f : Gradient m n → ℝ}, CellSpecs.growth f p.real α C →
    let Q := unitCube n
    let μ := domainMeasure Q
    let D := gradient Q m p
    let F := fun u : W1p Q m p => ∫ x, f (D u x) ∂μ
    let R := fun u : W1p Q m p => ∫ x, CellSpecs.value f (D u x) ∂μ
    ∀ A : Gradient m n,
    (∀ c : State m, ∃ b : W1p Q m p,
      value Q m p b =ᵐ[μ] (fun x => AffineComparison.linearPart A x + c) ∧
      D b =ᵐ[μ] (fun _ => A)) ∧
    ∀ b : W1p Q m p, D b =ᵐ[μ] (fun _ => A) →
      let K := affineClass Q m p b
      ∃ u ∈ K, (∀ v ∈ K, R u ≤ R v) ∧ IsGLB (F '' K) (R u)

end FourVolumeAnalysis.AN17.AttainmentSpecs
