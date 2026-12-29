import MathGenome.SingleVariableAnalysis.FunctionSeries

open Set Filter SingleVariableAnalysis
open scoped Topology

namespace Specs.FourVolumes.AN01

def derivative_limit_of_equicontinuous_extensions : Prop :=
  ∀ (F : ℕ → ℝ → ℝ) (a b x₀ : ℝ) (g : ℕ → Icc a b → ℝ) (E : Set (Icc a b)),
    a < b → x₀ ∈ Icc a b →
    (∀ n, ContinuousOn (F n) (Icc a b)) →
    (∀ n, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (F n) x) →
    (∃ L : ℝ, RealSequenceConverges (fun n => F n x₀) L) →
    (∀ n (x : Icc a b), x.val ∈ Ioo a b → g n x = deriv (F n) x.val) →
    Dense E →
    (∀ x ∈ E, ∃ l : ℝ, Tendsto (fun n => g n x) atTop (𝓝 l)) →
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x y : Icc a b),
      |x.val - y.val| < δ → |g n x - g n y| < ε) →
    ∃ f : ℝ → ℝ,
      RealUniformConverges (fun n (x : Icc a b) => F n x) (fun x => f x) ∧
      ContinuousOn f (Icc a b) ∧
      ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x ∧
        RealSequenceConverges (fun n => deriv (F n) x) (deriv f x)

end Specs.FourVolumes.AN01
