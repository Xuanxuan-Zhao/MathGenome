import MathGenome.SingleVariableAnalysis.FunctionSeries

open Filter SingleVariableAnalysis SingleVariableAnalysis.Riemann
open scoped Topology

namespace Specs.FourVolumes.AN01.C06_02

def uniformIntegration : Prop :=
  ∀ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) {a b : ℝ}, a ≤ b →
    (hF : ∀ n, RealIntegrable (F n) a b) →
    RealUniformConverges (fun n (x : Set.Icc a b) => F n x) (fun x => f x) →
    ∃ hf : RealIntegrable f a b,
      (∀ n, |realIntegral f hf - realIntegral (F n) (hF n)| ≤
        (b - a) * sSup ((fun x => |f x - F n x|) '' Set.Icc a b)) ∧
      Tendsto (fun n => (b - a) * sSup ((fun x => |f x - F n x|) '' Set.Icc a b))
        atTop (𝓝 0) ∧
      Tendsto (fun n => realIntegral (F n) (hF n)) atTop (𝓝 (realIntegral f hf))

def termwiseIntegration : Prop :=
  ∀ (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) {a b : ℝ}, a ≤ b →
    (hu : ∀ n, RealIntegrable (u n) a b) →
    RealFunctionSeriesUniformHasSum (fun n (x : Set.Icc a b) => u n x) (fun x => f x) →
    ∃ (hf : RealIntegrable f a b) (hS : ∀ N, RealIntegrable (realFunctionPartialSum u N) a b),
      (∀ N, realIntegral (realFunctionPartialSum u N) (hS N) =
        realPartialSum (fun n => realIntegral (u n) (hu n)) N) ∧
      (∀ N, |realIntegral f hf - realIntegral (realFunctionPartialSum u N) (hS N)| ≤
        (b - a) * sSup ((fun x => |f x - realFunctionPartialSum u N x|) '' Set.Icc a b)) ∧
      Tendsto (fun N => (b - a) *
        sSup ((fun x => |f x - realFunctionPartialSum u N x|) '' Set.Icc a b)) atTop (𝓝 0) ∧
      Tendsto (fun N => realIntegral (realFunctionPartialSum u N) (hS N))
        atTop (𝓝 (realIntegral f hf)) ∧
      RealSeriesHasSum (fun n => realIntegral (u n) (hu n)) (realIntegral f hf)

end Specs.FourVolumes.AN01.C06_02
