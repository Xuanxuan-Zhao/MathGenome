import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C01_08

open Set
namespace FourVolumes.EQ02.History
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure Data (s b : ℝ) (τ : ℝ → ℝ) (f : ℝ → E → E) (φ : ℝ → E) : Prop where
  pos : 0 < b
  bounds : ∀ t ∈ Ici s, 0 < τ t ∧ τ t ≤ b
  lag : ContinuousOn τ (Ici s)
  field : ContinuousOn (Function.uncurry f) (Ici s ×ˢ univ)
  past : ContinuousOn φ (Icc (s-b) s)

def Forward (s b : ℝ) (τ : ℝ → ℝ) (f : ℝ → E → E) (φ x : ℝ → E) : Prop :=
  ContinuousOn x (Ici (s-b)) ∧ EqOn x φ (Icc (s-b) s) ∧
  ∀ t ∈ Ici s, HasDerivWithinAt x (f t (x (t - τ t))) (Ici s) t

def Piece (s b : ℝ) (τ : ℝ → ℝ) (f : ℝ → E → E) (φ : ℝ → E) (T : ℝ) (x : ℝ → E) : Prop :=
  ContinuousOn x (Icc (s-b) T) ∧ EqOn x φ (Icc (s-b) s) ∧
  ∀ t ∈ Icc s T, x t = φ s + ∫ r in s..t, f r (x (r - τ r))

namespace Expected
def solution : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s b : ℝ} {τ : ℝ → ℝ} {f : ℝ → E → E} {φ : ℝ → E},
    Data s b τ f φ →
    ∃ x, Forward s b τ f φ x ∧
      (∀ y, Forward s b τ f φ y → EqOn y x (Ici (s-b))) ∧
      ∀ T ≥ s, Piece s b τ f φ T x ∧
        ∀ y, Piece s b τ f φ T y → EqOn y x (Icc (s-b) T)

def point : Prop :=
  ∀ s b : ℝ, 0 < b → ∃ x y : ℝ → ℝ,
    Forward s b (fun _ => b) (fun _ u => u) (fun _ => 0) x ∧
    Forward s b (fun _ => b) (fun _ u => u) (fun t => t-s) y ∧
    x s = y s ∧ HasDerivWithinAt x 0 (Ici s) s ∧ HasDerivWithinAt y (-b) (Ici s) s ∧
    ¬ EqOn x y (Ici s)

def zeroDelay : Prop :=
  Continuous (Function.uncurry Clocks.slow) ∧
  ∀ b : ℝ, 0 < b →
    Forward 0 b (fun _ => 0) Clocks.slow (fun _ => 0) (fun _ => 0) ∧
    ∀ a : ℝ, 0 ≤ a →
      Forward 0 b (fun _ => 0) Clocks.slow (fun _ => 0) (Clocks.delay a) ∧
      Clocks.delay a (a+1) = 1 / 4
end Expected
end FourVolumes.EQ02.History
