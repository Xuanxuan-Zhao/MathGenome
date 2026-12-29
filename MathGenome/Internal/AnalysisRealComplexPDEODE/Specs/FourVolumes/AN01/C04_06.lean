import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Asymptotics.Arith

open Filter Topology Asymptotics

namespace Specs.FourVolumes.AN01.C04_06

def incrementLimit : Prop :=
  ∀ (f : ℝ → ℝ) (x a : ℝ), HasDerivAt f a x ↔
    Tendsto (fun h => (f (x + h) - f x) / h) (𝓝[≠] 0) (𝓝 a)

def incrementRemainder : Prop :=
  ∀ (f : ℝ → ℝ) (x a : ℝ), HasDerivAt f a x ↔
    (fun h => f (x + h) - f x - a * h) =o[𝓝 0] (fun h => |h|)

def remainderLimit : Prop :=
  ∀ (f : ℝ → ℝ) (x a : ℝ), HasDerivAt f a x ↔
    Tendsto (fun h => (f (x + h) - f x - a * h) / |h|) (𝓝[≠] 0) (𝓝 0)

def continuous : Prop :=
  ∀ (f : ℝ → ℝ) (x a : ℝ), HasDerivAt f a x → ContinuousAt f x

def linearCombination : Prop :=
  ∀ {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (c d : ι → ℝ) (x : ℝ),
    (∀ i ∈ s, HasDerivAt (f i) (d i) x) →
    HasDerivAt (fun y => ∑ i ∈ s, c i * f i y) (∑ i ∈ s, c i * d i) x

def product : Prop :=
  ∀ (f g : ℝ → ℝ) (x a b : ℝ), HasDerivAt f a x → HasDerivAt g b x →
    HasDerivAt (fun y => f y * g y) (a * g x + f x * b) x

def reciprocal : Prop :=
  ∀ (f : ℝ → ℝ) (x a : ℝ), HasDerivAt f a x → f x ≠ 0 →
    HasDerivAt (fun y => 1 / f y) (-a / (f x) ^ 2) x

def chain : Prop :=
  ∀ (f g : ℝ → ℝ) (x a b : ℝ), HasDerivAt f a x → HasDerivAt g b (f x) →
    HasDerivAt (g ∘ f) (b * a) x

end Specs.FourVolumes.AN01.C04_06
