import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set Real
namespace FourVolumes.EQ01.PeriodicUniqueness
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Arguments are time (or height) first, space second. -/
def TraceZero (T : ℝ) (u : ℝ → ℝ → E) : Prop :=
  ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ) ∧ ∀ x, u 0 x = 0

/-- A classical partial derivative in the first argument
(time or height), jointly continuous in the open strip. -/
def Vertical (T : ℝ) (u w : ℝ → ℝ → E) : Prop :=
  ContinuousOn (Function.uncurry w) (Ioo 0 T ×ˢ univ) ∧
  ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => u s x) (w t x) t

/-- The spatial slice is periodic and its second derivative is minus g. -/
def Slice (f g : ℝ → E) : Prop :=
  Function.Periodic f (2 * π) ∧ ∃ d : ℝ → E,
    (∀ x, HasDerivAt f (d x) x) ∧ ∀ x, HasDerivAt d (-g x) x

namespace Spec
def heat : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}, 0 < T →
  ∀ u w : ℝ → ℝ → E, TraceZero T u → Vertical T u w →
  (∀ t ∈ Ioo 0 T, Slice (u t) (w t)) → ∀ t ∈ Ioo 0 T, ∀ x, u t x = 0

def laplace : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}, 0 < T →
  ∀ u w z : ℝ → ℝ → E, TraceZero T u → TraceZero T w →
  Vertical T u w → Vertical T w z →
  (∀ t ∈ Ioo 0 T, Slice (u t) (z t)) → ∀ t ∈ Ioo 0 T, ∀ x, u t x = 0
end Spec
end FourVolumes.EQ01.PeriodicUniqueness
