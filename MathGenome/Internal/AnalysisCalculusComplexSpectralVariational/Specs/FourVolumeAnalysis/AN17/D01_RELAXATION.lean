import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CellValue
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_AFFINE_COMPARISON

open Filter MeasureTheory VariationalNotes.Sobolev
open scoped Topology
namespace FourVolumeAnalysis.AN17.RelaxationSpecs

/-- Theorem 6.9. The class is given by a translate of the zero-trace space.
Extended reals allow arbitrary minorants and genuine sequential liminfs. -/
def relaxation : Prop :=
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
      let seq := fun (v : ℕ → W1p Q m p) u => (∀ j, v j ∈ K) ∧ WeaklyConverges v u
      let lsc := fun G : W1p Q m p → EReal =>
        ∀ u ∈ K, ∀ v, seq v u → G u ≤ liminf (fun j => G (v j)) atTop
      (∀ u ∈ K, Integrable (fun x => f (D u x)) μ ∧
        Integrable (fun x => CellSpecs.value f (D u x)) μ ∧ R u ≤ F u) ∧
      lsc (fun u => (R u : EReal)) ∧
      (∀ G, lsc G → (∀ u ∈ K, G u ≤ F u) → ∀ u ∈ K, G u ≤ R u) ∧
      ∀ u ∈ K, IsGLB {t : EReal | ∃ v, seq v u ∧
          liminf (fun j => (F (v j) : EReal)) atTop = t} (R u : EReal) ∧
        ∃ v, seq v u ∧ Tendsto (fun j => F (v j)) atTop (𝓝 (R u))

end FourVolumeAnalysis.AN17.RelaxationSpecs
