import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter Real
open scoped Topology

namespace JointExpansions.AN15.SingularLimit

noncomputable def profile (a b ε x : ℝ) : ℝ :=
  b + (a - b) * ((exp (-x / ε) - exp (-1 / ε)) / (1 - exp (-1 / ε)))

/-- Classical interior equation with continuous boundary values. -/
def Solves (a b ε : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Icc 0 1) ∧ y 0 = a ∧ y 1 = b ∧
  ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ y x ∧
    DifferentiableAt ℝ (deriv y) x ∧ ε * deriv (deriv y) x + deriv y x = 0

def Reduced (b : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Ioc 0 1) ∧ y 1 = b ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt y 0 x

def statement : Prop := ∀ a b : ℝ,
  (∀ ε ∈ Ioc (0 : ℝ) 1, Solves a b ε (profile a b ε) ∧
    (∀ y, Solves a b ε y → EqOn y (profile a b ε) (Icc 0 1)) ∧
    (a = b → ∀ x, profile a b ε x = b) ∧
    |profile a b ε 0 - b| = |a - b| ∧
    ε * deriv (profile a b ε) 0 = (b - a) / (1 - exp (-1 / ε))) ∧
  (Reduced b (fun _ => b) ∧ ∀ y, Reduced b y → EqOn y (fun _ => b) (Ioc 0 1)) ∧
  (∀ δ ∈ Ioc (0 : ℝ) 1,
    (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc δ 1,
      |profile a b ε x - b| ≤ |a - b| * (exp (-δ / ε) / (1 - exp (-1 / ε)))) ∧
    TendstoUniformlyOn (profile a b) (fun _ => b) (𝓝[>] 0) (Icc δ 1)) ∧
  (a ≠ b → ¬ TendstoUniformlyOn (profile a b) (fun _ => b) (𝓝[>] 0) (Icc 0 1)) ∧
  Tendsto (fun ε => ε * deriv (profile a b ε) 0) (𝓝[>] 0) (𝓝 (b - a)) ∧
  ∀ s : ℝ, 0 ≤ s → Tendsto (fun ε => profile a b ε (ε * s)) (𝓝[>] 0)
    (𝓝 (b + (a - b) * exp (-s)))

end JointExpansions.AN15.SingularLimit
