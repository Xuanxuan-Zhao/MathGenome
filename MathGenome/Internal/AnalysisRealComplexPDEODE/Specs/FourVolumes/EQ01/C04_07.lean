import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Gaussian
import MathGenome.Internal.LinearPDE.P201Specs.Heat.ClassicalCauchy

noncomputable section
open Set MeasureTheory P201Specs P201Specs.HeatCauchy
namespace FourVolumes.EQ01.C04_07.Spec

def realStatement : Prop := classicalCauchyStatement

/-- Real and imaginary coordinates of complex data. The product topology
controls the supremum norms of both jets through order two. -/
abbrev Datum (n : ℕ) := BoundedContinuousFunction (Space n) ℝ
abbrev Source (n : ℕ) := ℝ → BoundedC2 n × BoundedC2 n

def combine (a b : ℝ) : ℂ := a + b * Complex.I

def evolution {n : ℕ} (t : ℝ) (g : Space n → ℂ) : Space n → ℂ :=
  if t = 0 then g else Gaussian.Spec.heatConvolution t g

def formula {n : ℕ} (g h : Datum n) (f : Source n) (z : Point n) : ℂ :=
  evolution z.2 (fun y => combine (g y) (h y)) z.1 +
    ∫ s in 0..z.2, evolution (z.2 - s)
      (fun y => combine (value (f s).1 y) (value (f s).2 y)) z.1

/-- The real heat operator acts separately on the two coordinates.
Both coordinates must be bounded on the whole cylinder. -/
def complexSolution {n : ℕ} (T : ℝ) (g h : Datum n) (f : Source n)
    (u : Point n → ℂ) : Prop :=
  IsSolution T g (fun s => value (f s).1) (fun z => (u z).re) ∧
  IsSolution T h (fun s => value (f s).2) (fun z => (u z).im)

def complexStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ T : ℝ, 0 < T →
    ∀ (g h : Datum n) (f : Source n), ContinuousOn f (Icc 0 T) →
    (∃ u, complexSolution T g h f u) ∧
    ∀ u, complexSolution T g h f u → EqOn u (formula g h f) (cylinder n T)

end FourVolumes.EQ01.C04_07.Spec
