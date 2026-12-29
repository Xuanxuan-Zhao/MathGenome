import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_08

noncomputable section
open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace FourVolumes.EQ02.D03_04.Spec
open D02_08

/-- The interval may include its finite endpoint or omit it. -/
def matching : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {I : Set ℝ} {l : Filter ℝ},
  SolutionInterval I → (l = atTop ∨ l = atBot) → I ∈ l →
  ∀ A R X : ℝ → Matrix (Fin n) (Fin n) 𝕂,
    LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) I →
    LocallyIntegrableOn (fun t => Matrix.of.symm (R t)) I →
    Fundamental I A X →
    IntegrableOn (fun t => Matrix.of.symm ((X t)⁻¹ * R t * X t)) I →
    ∃ Y, Fundamental I (fun t => A t + R t) Y ∧
      Tendsto (fun t => (X t)⁻¹ * Y t) l (𝓝 1)

def counterexample : Prop :=
  let X := fun t : ℝ => !![Real.exp t, 0; 0, Real.exp (-t)]
  let R := fun t : ℝ => !![0, 0; Real.exp (-t), 0]
  let B := fun t => (X t)⁻¹ * R t * X t
  Fundamental (Ici 0) (fun _ => !![(1 : ℝ), 0; 0, -1]) X ∧
  IntegrableOn (fun t => Matrix.of.symm (R t)) (Ici 0) ∧
  (∀ t, B t = !![0, 0; Real.exp t, 0]) ∧ ¬ IntegrableOn (fun t => Matrix.of.symm (B t)) (Ici 0)

end FourVolumes.EQ02.D03_04.Spec
