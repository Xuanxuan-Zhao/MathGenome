import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_01

open Set MeasureTheory
namespace FourVolumes.EQ02.D02_10.Spec
universe u

def invariance : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f g : ℝ → E → E},
    (∀ᵐ t ∂volume, ∀ x, (t, x) ∈ U → f t x = g t x) →
    ∀ (I : Set ℝ) (x : ℝ → E), IntegralSolution U f I x ↔ IntegralSolution U g I x

def diagonal : Prop :=
  let d : ℝ → ℝ → ℝ := fun t x => if t = x then 1 else 0
  (∀ x, ∀ᵐ t ∂volume, d t x = 0) ∧
  (∀ t, ¬ ContinuousAt (d t) t) ∧
  IntegralSolution univ d univ id ∧
  ¬ IntegralSolution univ (fun _ _ : ℝ => (0 : ℝ)) univ id

/-- Even the fixed-state equality may be checked locally. -/
def recovery : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f g : ℝ → E → E},
    LocallyOnCylinders univ U (fun J B =>
      (∀ᵐ t ∂volume.restrict J, ContinuousOn (f t) B) ∧
      (∀ᵐ t ∂volume.restrict J, ContinuousOn (g t) B) ∧
      (∀ x ∈ B, ∀ᵐ t ∂volume.restrict J, f t x = g t x)) →
    ∀ᵐ t ∂volume, ∀ x, (t, x) ∈ U → f t x = g t x

end FourVolumes.EQ02.D02_10.Spec
