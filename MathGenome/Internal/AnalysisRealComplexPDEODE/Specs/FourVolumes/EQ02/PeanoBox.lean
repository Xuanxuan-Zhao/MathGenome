import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

open Set Metric
namespace FourVolumes.EQ02.PeanoTypes
universe u

def peano_right : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {s : ℝ} {ξ : E} {a b M h : ℝ},
    0 < a → 0 < b → 0 < h → h ≤ a → M*h ≤ b →
    ContinuousOn (Function.uncurry f) (Icc s (s+a) ×ˢ closedBall ξ b) →
    (∀ p ∈ (Icc s (s+a) ×ˢ closedBall ξ b), ‖f p.1 p.2‖ ≤ M) →
    ∃ x, ClassicalIVP (Icc s (s+a) ×ˢ closedBall ξ b) f (Icc s (s+h)) x s ξ

def peano_left : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {s : ℝ} {ξ : E} {a b M h : ℝ},
    0 < a → 0 < b → 0 < h → h ≤ a → M*h ≤ b →
    ContinuousOn (Function.uncurry f) (Icc (s-a) s ×ˢ closedBall ξ b) →
    (∀ p ∈ (Icc (s-a) s ×ˢ closedBall ξ b), ‖f p.1 p.2‖ ≤ M) →
    ∃ x, ClassicalIVP (Icc (s-a) s ×ˢ closedBall ξ b) f (Icc (s-h) s) x s ξ

def peano_box : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {s : ℝ} {ξ : E} {a b M h : ℝ},
    0 < a → 0 < b → 0 < h → h ≤ a → M*h ≤ b →
    ContinuousOn (Function.uncurry f) (Icc (s-a) (s+a) ×ˢ closedBall ξ b) →
    (∀ p ∈ (Icc (s-a) (s+a) ×ˢ closedBall ξ b), ‖f p.1 p.2‖ ≤ M) →
    ∃ x, ClassicalIVP (Icc (s-a) (s+a) ×ˢ closedBall ξ b) f (Icc (s-h) (s+h)) x s ξ

def peano_local : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {s : ℝ} {ξ : E} {U : Set (ℝ × E)},
    (s, ξ) ∈ interior U → ContinuousOn (Function.uncurry f) U →
    ∃ h : ℝ, 0 < h ∧ ∃ x, ClassicalIVP U f (Icc (s-h) (s+h)) x s ξ

end FourVolumes.EQ02.PeanoTypes
