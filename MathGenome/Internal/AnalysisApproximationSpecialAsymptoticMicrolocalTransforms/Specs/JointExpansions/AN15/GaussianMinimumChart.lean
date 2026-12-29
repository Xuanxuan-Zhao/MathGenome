import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Basic

noncomputable section
open Set Metric Topology
namespace AN15.Gaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common x-radius and a common inner t-radius. The inverse works on
the entire image of the open x-interval. -/
structure MinimumChart (p : ℝ × E → ℝ) (m : E → ℝ) (K : Set E) where
  U : Set E
  isOpen_U : IsOpen U
  covers : K ⊆ U
  r : ℝ
  r_pos : 0 < r
  d : ℝ
  d_pos : 0 < d
  q : ℝ × E → ℝ
  t : ℝ × E → ℝ
  inv : ℝ × E → ℝ
  center : ∀ s ∈ U, q (m s,s) = deriv (deriv (fun x => p (x,s))) (m s)
  analytic_q : ∀ s ∈ U, ∀ x ∈ ball (m s) r, AnalyticAt ℝ q (x,s)
  positive : ∀ s ∈ U, ∀ x ∈ ball (m s) r, 0 < q (x,s)
  factor : ∀ s ∈ U, ∀ x ∈ ball (m s) r,
    p (x,s) - p (m s,s) = (x - m s)^2 * q (x,s) / 2
  coord : ∀ x s, t (x,s) = (x - m s) * Real.sqrt (q (x,s))
  analytic_t : ∀ s ∈ U, ∀ x ∈ ball (m s) r, AnalyticAt ℝ t (x,s)
  increasing : ∀ s ∈ U, StrictMonoOn (fun x => t (x,s)) (ball (m s) r)
  jac : ∀ s ∈ U, ∀ x ∈ ball (m s) r, 0 < deriv (fun y => t (y,s)) x
  left : ∀ s ∈ U, ∀ x ∈ ball (m s) r, inv (t (x,s),s) = x
  analytic_inv : ∀ s ∈ U, ∀ x ∈ ball (m s) r, AnalyticAt ℝ inv (t (x,s),s)
  inv_jac : ∀ s ∈ U, ∀ x ∈ ball (m s) r, 0 < deriv (fun y => inv (y,s)) (t (x,s))
  inner : ∀ s ∈ U, ball (0 : ℝ) d ⊆ (fun x => t (x,s)) '' ball (m s) r

def GaussianMinimumChart.{u} : Prop :=
  ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (p : ℝ × F → ℝ) (m : F → ℝ) (K : Set F), IsCompact K →
    (∀ s ∈ K, AnalyticAt ℝ m s) →
    (∀ s ∈ K, AnalyticAt ℝ p (m s,s)) →
    (∀ s ∈ K, ∀ᶠ a in 𝓝 s, deriv (fun x => p (x,a)) (m a) = 0) →
    (∀ s ∈ K, 0 < deriv (deriv (fun x => p (x,s))) (m s)) →
    Nonempty (MinimumChart p m K)

end AN15.Gaussian
