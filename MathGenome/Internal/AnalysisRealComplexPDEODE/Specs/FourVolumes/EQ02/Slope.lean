import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.Real.Sqrt

open Set Filter
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.SlopeSpec

def localSlope : Prop :=
  ∀ (F D : (ℝ × ℝ) × ℝ → ℝ) (p : ℝ × ℝ) (v : ℝ),
    F (p,v) = 0 → D (p,v) ≠ 0 →
    (∀ᶠ z in 𝓝 (p,v), ContinuousAt F z ∧ ContinuousAt D z ∧
      HasDerivAt (fun w => F (z.1,w)) (D z) z.2) →
    ∃ (U : Set (ℝ × ℝ)) (a b : ℝ) (g : ℝ × ℝ → ℝ),
      IsOpen U ∧ p ∈ U ∧ v ∈ Ioo a b ∧ g p = v ∧ ContinuousOn g U ∧
      ∀ q ∈ U, g q ∈ Ioo a b ∧ ∀ w ∈ Icc a b, F (q,w) = 0 ↔ w = g q

def branching : Prop :=
  let F : (ℝ × ℝ) × ℝ → ℝ := fun z => z.2 - Real.sqrt |z.1.2|
  let f : ℝ → ℝ → ℝ := fun _ y => Real.sqrt |y|
  let x : ℝ → ℝ := fun t => (max t 0)^2 / 4
  Continuous F ∧ (∀ q w, HasDerivAt (fun u => F (q,u)) 1 w) ∧
    Continuous (fun q : ℝ × ℝ => f q.1 q.2) ∧
    (∀ q w, F (q,w) = 0 ↔ w = f q.1 q.2) ∧
    ClassicalIVP univ f univ (fun _ => 0) 0 0 ∧
    ClassicalIVP univ f univ x 0 0 ∧ ∀ t : ℝ, 0 < t → 0 < x t

end FourVolumes.EQ02.SlopeSpec
