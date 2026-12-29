import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.CriticalPowers

open Set
namespace FourVolumes.EQ02.Mixed.Types
universe u

def uniqueness : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {s a C k : ℝ},
    0 < a → a < 1 → 0 < C → 0 < k → k * (1-a) < 1 →
    (∀ t : ℝ, s < t → ∀ x y, (t,x) ∈ U → (t,y) ∈ U →
      ‖f t x - f t y‖ ≤ min (C * ‖x-y‖ ^ a) (k * ‖x-y‖ / (t-s))) →
    ∀ {I J : Set ℝ} {x y : ℝ → E} {ξ : E},
      ClassicalIVP U f I x s ξ → ClassicalIVP U f J y s ξ →
      EqOn x y ((I ∩ J) ∩ Ici s)

def branches (U : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry f) U ∧
  ∃ I x y, ClassicalIVP U f I x 0 0 ∧ ClassicalIVP U f I y 0 0 ∧
    ∃ b : ℝ, 0 < b ∧ Icc 0 b ⊆ I ∧ ∀ t ∈ Ioc 0 b, x t ≠ y t

def separate : Prop :=
  ∀ a C k : ℝ, 0 < a → a < 1 → 0 < C → 1 < k → k < 1 / (1-a) →
    (∃ f, branches univ f ∧ ∀ t x y, |f t x - f t y| ≤ C * |x-y| ^ a) ∧
    (∃ f, branches (Ici 0 ×ˢ univ) f ∧
      ∀ t : ℝ, 0 < t → ∀ x y, |f t x - f t y| ≤ k * |x-y| / t)

def equality : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 →
    let p := 1 / (1-a)
    ∃ f, branches (Ici 0 ×ˢ univ) f ∧
      ∀ t : ℝ, 0 < t → ∀ x y, |f t x - f t y| ≤ min (p * |x-y| ^ a) (p * |x-y| / t)

end FourVolumes.EQ02.Mixed.Types
