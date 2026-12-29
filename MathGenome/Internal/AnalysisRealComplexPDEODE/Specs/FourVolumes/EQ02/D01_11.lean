import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.NagumoIteration
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set Filter
noncomputable section
namespace FourVolumes.EQ02.Iteration
universe u

/-- Unrestricted Picard recursion at (0,0), evaluated on forward segments. -/
def paths (f : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun t => ∫ r in (0 : ℝ)..t, f r (paths f n r)

def cubeField (_t x : ℝ) : ℝ :=
  (max x 0) ^ (1/3 : ℝ) - (max (-x) 0) ^ (1/3 : ℝ)

def branch (t : ℝ) := (2*t/3) ^ (3/2 : ℝ)

def cycleField (t x : ℝ) := 2*t - 4/t * min (max x 0) (t^2)

def parabola (t : ℝ) := t^2 / 3

def iterationSpec : Prop :=
  (Continuous (Function.uncurry cubeField) ∧
   (∀ t x, cubeField t x ^ 3 = x) ∧
   (∀ n t, paths cubeField n t = 0) ∧
   TendstoUniformlyOn (paths cubeField) (fun _ => 0) atTop (Ici 0) ∧
   ClassicalIVP univ cubeField (Ici 0) (fun _ => 0) 0 0 ∧
   ClassicalIVP univ cubeField (Ici 0) branch 0 0 ∧
   ∀ t, 0 < t → 0 < branch t) ∧
  (ContinuousOn (Function.uncurry cycleField) (Ici 0 ×ˢ univ) ∧
   (∀ x, cycleField 0 x = 0) ∧
   ClassicalIVP univ cycleField (Ici 0) parabola 0 0 ∧
   (∀ I x, ClassicalIVP univ cycleField I x 0 0 → ∀ t ∈ I, 0 ≤ t → x t = parabola t) ∧
   (∀ n : ℕ, ∀ t ≥ 0, paths cycleField (2*n+1) t = t^2 ∧
     paths cycleField (2*n+2) t = -(t^2)) ∧
   ∀ t > 0, ¬ ∃ l, Tendsto (fun n => paths cycleField n t) atTop (nhds l)) ∧
  NagumoIterationSpec.{u}

end FourVolumes.EQ02.Iteration
