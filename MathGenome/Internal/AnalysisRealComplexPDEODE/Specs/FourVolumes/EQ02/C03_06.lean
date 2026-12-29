import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C03_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.SmoothData
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open D13Unified Set Filter Asymptotics
open scoped Topology ContDiff
namespace FourVolumes.EQ02.Perturbation

def polynomial {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (X : ℝ → B) (k : ℕ) (e h : ℝ) :=
  ∑ j ∈ Finset.range (k+1), (h^j / (j.factorial : ℝ)) • iteratedDeriv j X e

/-- The intermediate point bound implies the supremum bound on the parameter segment.
The enlarged interval carries the graph norm, including for a single observation. -/
def windowSpec : Prop :=
  ∀ {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : ParameterODE E P) (m k : ℕ), 1 ≤ k → k ≤ m →
    ContDiffOn ℝ m (fun z => F.eval z.1.1 z.1.2 z.2) F.domain →
    ∀ (a : ℝ → (ℝ × E) × P) (e l r : ℝ), ContDiffAt ℝ m a e → l ≤ r →
    (∀ t ∈ Icc l r, (t,a e) ∈ solutionDomain F) →
    ∃ L R : ℝ, L < l ∧ r < R ∧ ∃ (d : L < R)
      (S : Submodule ℝ (C(Icc L R,E) × C(Icc L R,E))),
      IsClosed (S : Set (C(Icc L R,E) × C(Icc L R,E))) ∧
      (∀ p, p ∈ S ↔ Specs.timeDerivative d p.1 p.2) ∧
      ∃ X : ℝ → S, ContDiffAt ℝ m X e ∧
      (∀ᶠ b in 𝓝 e, ∀ t : Icc L R, (t.val,a b) ∈ solutionDomain F ∧
        (X b).val.1 t = solutionValue F t (a b).1.1 (a b).1.2 (a b).2 ∧
        (X b).val.2 t = deriv (fun u => solutionValue F u (a b).1.1 (a b).1.2 (a b).2) t.val) ∧
      (∀ᶠ h in 𝓝 (0 : ℝ), ∃ z ∈ uIcc e (e+h),
        ‖X (e+h) - polynomial X k e h‖ ≤
          |h|^k / (k.factorial : ℝ) * ‖iteratedDeriv k X z - iteratedDeriv k X e‖) ∧
      (fun h => X (e+h) - polynomial X k e h) =o[𝓝 0] (fun h => |h|^k) ∧
      (k < m → (fun h => X (e+h) - polynomial X k e h) =O[𝓝 0] (fun h => |h|^(k+1)))

def velocity (g e t : ℝ) := if e = 0 then -g*t else -g*(1 - Real.exp (-e*t))/e

def dragSpec : Prop :=
  ∀ g : ℝ, 0 < g →
    (∀ e, velocity g e 0 = 0 ∧ ∀ t, HasDerivAt (velocity g e) (-g-e*velocity g e t) t) ∧
    (∀ t, velocity g 0 t = -g*t ∧ HasDerivAt (fun e => velocity g e t) (g*t^2/2) 0) ∧
    0 < g*(1/2 - Real.exp (-1)) ∧
    Tendsto (fun e : ℝ => let t := 1/e; (-g*t + e*g*t^2/2) - velocity g e t) (𝓝[>] 0) atTop ∧
    ∀ e : ℝ, 0 < e → Tendsto (velocity g e) atTop (𝓝 (-g/e)) ∧
      let t := 1/e
      (-g*t + e*g*t^2/2) - velocity g e t = g*(1/2 - Real.exp (-1))/e

end FourVolumes.EQ02.Perturbation
