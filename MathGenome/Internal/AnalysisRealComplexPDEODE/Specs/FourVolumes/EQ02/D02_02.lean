import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Caratheodory
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter MeasureTheory
open scoped Topology
namespace FourVolumes.EQ02.D02_02.Spec
universe u

/-- Sequential continuity for the uniform metric, writing the L¹ distance
as the integral of the norm of the difference of representatives. -/
def substitution {E : Type u} [NormedAddCommGroup E]
    (J : Set ℝ) (U : Set (ℝ × E)) (f : ℝ → E → E) : Prop :=
  ∀ x : ℝ → E, ContinuousOn x J → GraphIn U J x →
    IntegrableOn (fun t => f t (x t)) J volume ∧
    ∀ y : ℕ → ℝ → E, (∀ n, ContinuousOn (y n) J) → (∀ n, GraphIn U J (y n)) →
      TendstoUniformlyOn y x atTop J →
      Tendsto (fun n => ∫ t in J, ‖f t (y n t) - f t (x t)‖) atTop (𝓝 0)

def cylinder : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set ℝ} {B : Set E} {f : ℝ → E → E},
    MeasurableSet J → CaratheodoryOn J B f → substitution J (J ×ˢ B) f

/-- Relative time neighborhoods also cover the endpoint convention. -/
def compactGraph : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T J : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E},
    IsCompact J → J ⊆ T →
    LocallyOnCylinders T U (fun I B => CaratheodoryOn I B f) → substitution J U f

end FourVolumes.EQ02.D02_02.Spec
