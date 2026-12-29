import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter Set Real
open scoped Topology
namespace FourVolumes.EQ01.D03_11

noncomputable def profile (a b ε x : ℝ) : ℝ :=
  b + (a - b) * ((exp (-x / ε) - exp (-1 / ε)) / (1 - exp (-1 / ε)))

def Solves (a b ε : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc 0 1) ∧ u 0 = a ∧ u 1 = b ∧
  ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
    ε * deriv (deriv u) x + deriv u x = 0

def endpointStatement : Prop := ∀ a b : ℝ,
  (∀ ε : ℝ, 0 < ε →
    (∀ x : ℝ, DifferentiableAt ℝ (profile a b ε) x ∧
      DifferentiableAt ℝ (deriv (profile a b ε)) x ∧
      ε * deriv (deriv (profile a b ε)) x + deriv (profile a b ε) x = 0) ∧
    Solves a b ε (profile a b ε) ∧
    (∀ u, Solves a b ε u → EqOn u (profile a b ε) (Icc 0 1)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, |profile a b ε x - (b + (a-b) * exp (-x / ε))| ≤
      |a-b| * exp (-1 / ε) / (1 - exp (-1 / ε))) ∧
    (∀ δ : ℝ, 0 < δ → ∀ x ∈ Icc δ 1,
      |profile a b ε x - b| ≤ |a-b| * exp (-δ / ε))) ∧
  (∀ δ : ℝ, 0 < δ → TendstoUniformlyOn (profile a b) (fun _ => b) (𝓝[>] 0) (Icc δ 1)) ∧
  (∀ r : ℝ, 0 ≤ r → Tendsto (fun ε => profile a b ε (ε*r)) (𝓝[>] 0)
    (𝓝 (b + (a-b) * exp (-r)))) ∧
  (∀ f, TendstoUniformlyOn (profile a b) f (𝓝[>] 0) (Icc 0 1) → a = b)

end FourVolumes.EQ01.D03_11
