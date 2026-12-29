import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.RealPicardHol
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Survival

open Set D13Unified FourVolumes.AN05
namespace FourVolumes.EQ02.RealPicard

def realClockSpec : Prop :=
  ∀ {n d : ℕ} (F : ParameterODE (Cn n) (Cn d)), ComplexBounds.Slices F.domain F.eval →
    ∀ (s : ℝ) (z : Cn (n+d)), ((s, state z), param z) ∈ F.domain →
    ∀ J : Set ℝ, IsCompact J → OrdConnected J → s ∈ J →
    J ⊆ lifespan F s (state z) (param z) →
    ∃ V : Set (Cn (n+d)), IsOpen V ∧ z ∈ V ∧
      (∀ w ∈ V, J ⊆ lifespan F s (state w) (param w)) ∧
      ContinuousOn (fun q => solutionValue F q.1 s (state q.2) (param q.2)) (J ×ˢ V) ∧
      ∀ t ∈ J, HolomorphicMapOn (fun w => solutionValue F t s (state w) (param w)) V

def absClockSpec : Prop :=
  (∀ t : ℝ, HolomorphicMapOn
    (fun z : Cn 2 => fun _ : Fin 1 => z 0 + (t * |t| / 2) • z 1) univ) ∧
  ∀ ξ p : ℂ, let x := fun t : ℝ => ξ + (t * |t| / 2) • p
    x 0 = ξ ∧ (∀ t, HasDerivAt x (|t| • p) t) ∧
    (p ≠ 0 → ¬ DifferentiableAt ℝ (deriv x) 0)

end FourVolumes.EQ02.RealPicard
