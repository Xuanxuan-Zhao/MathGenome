import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Asymptotics.Arith

open Filter Topology Asymptotics

namespace FourVolumes.AN01.C04_06

theorem incrementLimit :
  ∀ (f : ℝ → ℝ) (x a : ℝ), HasDerivAt f a x ↔
    Tendsto (fun h => (f (x + h) - f x) / h) (𝓝[≠] 0) (𝓝 a) := by
  intro f x a
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem incrementRemainder :
  ∀ (f : ℝ → ℝ) (x a : ℝ), HasDerivAt f a x ↔
    (fun h => f (x + h) - f x - a * h) =o[𝓝 0] (fun h => |h|) := by
  intro f x a
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simpa only [smul_eq_mul, mul_comm a] using
    (isLittleO_abs_right (l := 𝓝 (0 : ℝ))
      (f := fun h => f (x + h) - f x - a * h) (u := fun h => h)).symm

theorem remainderLimit :
  ∀ (f : ℝ → ℝ) (x a : ℝ), HasDerivAt f a x ↔
    Tendsto (fun h => (f (x + h) - f x - a * h) / |h|) (𝓝[≠] 0) (𝓝 0) := by
  intro f x a
  rw [incrementRemainder, isLittleO_iff_tendsto]
  · constructor
    · exact fun h => h.mono_left nhdsWithin_le_nhds
    · intro h
      conv => lhs; rw [← nhdsNE_sup_pure (0 : ℝ)]
      apply h.sup
      simp [Tendsto]
  · intro h hh
    simp [abs_eq_zero.mp hh]

theorem continuous :
  ∀ (f : ℝ → ℝ) (x a : ℝ), HasDerivAt f a x → ContinuousAt f x := by
  exact fun _ _ _ hf => hf.continuousAt

theorem linearCombination :
  ∀ {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (c d : ι → ℝ) (x : ℝ),
    (∀ i ∈ s, HasDerivAt (f i) (d i) x) →
    HasDerivAt (fun y => ∑ i ∈ s, c i * f i y) (∑ i ∈ s, c i * d i) x := by
  intro ι s f c d x hf
  exact HasDerivAt.fun_sum (A := fun i y => c i * f i y)
    (A' := fun i => c i * d i) fun i hi => (hf i hi).const_mul (c i)

theorem product :
  ∀ (f g : ℝ → ℝ) (x a b : ℝ), HasDerivAt f a x → HasDerivAt g b x →
    HasDerivAt (fun y => f y * g y) (a * g x + f x * b) x := by
  intro f g x a b hf hg
  exact hf.mul hg

theorem reciprocal :
  ∀ (f : ℝ → ℝ) (x a : ℝ), HasDerivAt f a x → f x ≠ 0 →
    HasDerivAt (fun y => 1 / f y) (-a / (f x) ^ 2) x := by
  intro f x a hf hx
  simp only [one_div]
  exact hf.inv hx

theorem chain :
  ∀ (f g : ℝ → ℝ) (x a b : ℝ), HasDerivAt f a x → HasDerivAt g b (f x) →
    HasDerivAt (g ∘ f) (b * a) x := by
  intro f g x a b hf hg
  exact hg.comp x hf

end FourVolumes.AN01.C04_06
