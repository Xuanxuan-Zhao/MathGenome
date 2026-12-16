import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

open Set Filter
open scoped Topology NNReal

namespace Specs.ShiftLimits.Classical.InverseMap

local notation "Euc" => fun d : ℕ => EuclideanSpace ℝ (Fin d)

/-- The inverse on open neighborhoods, with its derivative and two local metric bounds. -/
def LocalInverse : Prop :=
  ∀ {d m : ℕ} {U : Set (Euc d)} {f : Euc d → Euc d} {x₀ : Euc d}
    {A : Euc d ≃L[ℝ] Euc d},
    IsOpen U → x₀ ∈ U → 1 ≤ m → ContDiffOn ℝ m f U →
    HasFDerivAt f (A : Euc d →L[ℝ] Euc d) x₀ →
    ∃ e : OpenPartialHomeomorph (Euc d) (Euc d),
      (e : Euc d → Euc d) = f ∧ x₀ ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ m e.symm e.target ∧
      (∀ y ∈ e.target, ∃ D : Euc d ≃L[ℝ] Euc d,
        HasFDerivAt f (D : Euc d →L[ℝ] Euc d) (e.symm y) ∧
        HasFDerivAt e.symm (D.symm : Euc d →L[ℝ] Euc d) y) ∧
      ∃ K L : ℝ≥0, ∀ x ∈ e.source, ∀ z ∈ e.source,
        dist (f x) (f z) ≤ (K : ℝ) * dist x z ∧
        dist x z ≤ (L : ℝ) * dist (f x) (f z)

/-- A normalized map admits a closed ball on which its derivative differs from the
identity by at most one half in operator norm. -/
def NormalizedRadius : Prop :=
  ∀ {d : ℕ} {U : Set (Euc d)} {f : Euc d → Euc d},
    IsOpen U → 0 ∈ U → ContDiffOn ℝ 1 f U → f 0 = 0 →
    HasFDerivAt f (ContinuousLinearMap.id ℝ (Euc d)) 0 →
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : Euc d) r ⊆ U ∧
      ∀ x ∈ Metric.closedBall (0 : Euc d) r,
        ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1 / 2

/-- On any such closed ball the stated iteration converges geometrically to the
unique solution, from every starting point in the ball. -/
def NormalizedIteration : Prop :=
  ∀ {d m : ℕ} {U : Set (Euc d)} {f : Euc d → Euc d} {r : ℝ},
    IsOpen U → 1 ≤ m → ContDiffOn ℝ m f U → f 0 = 0 →
    HasFDerivAt f (ContinuousLinearMap.id ℝ (Euc d)) 0 →
    0 < r → Metric.closedBall (0 : Euc d) r ⊆ U →
    (∀ x ∈ Metric.closedBall (0 : Euc d) r,
      ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1 / 2) →
    LipschitzOnWith (1 / 2) (fun x => x - f x) (Metric.closedBall 0 r) ∧
    ∃ g : Euc d → Euc d, LipschitzOnWith 2 g (Metric.ball 0 (r / 2)) ∧
      ContDiffOn ℝ m g (Metric.ball 0 (r / 2)) ∧
      (let V := Metric.ball 0 (r / 2)
       let S := Metric.closedBall 0 r ∩ f ⁻¹' V
       IsOpen S ∧ MapsTo f S V ∧ MapsTo g V S ∧ InvOn g f S V) ∧
      ∀ y ∈ Metric.ball 0 (r / 2),
        g y ∈ Metric.ball 0 r ∧ f (g y) = y ∧
        (∀ x ∈ Metric.closedBall 0 r, f x = y → x = g y) ∧
        (∃ D : Euc d ≃L[ℝ] Euc d,
          HasFDerivAt f (D : Euc d →L[ℝ] Euc d) (g y) ∧
          HasFDerivAt g (D.symm : Euc d →L[ℝ] Euc d) y) ∧
        ∀ x ∈ Metric.closedBall 0 r,
          let step : Euc d → Euc d := fun z => z - f z + y
          (∀ k : ℕ, step^[k] x ∈ Metric.closedBall 0 r) ∧
          Tendsto (fun k : ℕ => step^[k] x) atTop (𝓝 (g y)) ∧
          ∀ k : ℕ, dist (step^[k] x) (step^[k+1] x) ≤ (1 / 2 : ℝ)^k * dist x (step x)

/-- With the independent coordinates retained, the implicit graph works for each
level near the base level. -/
def ImplicitFunction : Prop :=
  ∀ {a b m : ℕ} {U : Set (Euc a × Euc b)} {f : Euc a × Euc b → Euc b}
    {p : Euc a × Euc b} {D : (Euc a × Euc b) →L[ℝ] Euc b} {B : Euc b ≃L[ℝ] Euc b},
    IsOpen U → p ∈ U → 1 ≤ m → ContDiffOn ℝ m f U → HasFDerivAt f D p →
    D.comp (ContinuousLinearMap.inr ℝ (Euc a) (Euc b)) = (B : Euc b →L[ℝ] Euc b) →
    ∃ (S T : Set (Euc a × Euc b)) (g : Euc a × Euc b → Euc b),
      IsOpen S ∧ IsOpen T ∧ p ∈ S ∧ (p.1, f p) ∈ T ∧ S ⊆ U ∧
      ContDiffOn ℝ m g T ∧
      (∀ q ∈ T, (q.1, g q) ∈ S ∧ f (q.1, g q) = q.2) ∧
      (∀ x ∈ S, (x.1, f x) ∈ T ∧ g (x.1, f x) = x.2)

def CounterexampleMapType : Type := ℝ → ℝ

noncomputable def counterexampleMapValue (x : ℝ) : ℝ :=
  if x = 0 then 0 else x + x ^ 2 * Real.sin (1 / x ^ 2)

def Counterexample : Prop :=
  Continuous counterexampleMapValue ∧
  HasDerivAt counterexampleMapValue 1 0 ∧
  (∀ n : ℕ, 1 ≤ n →
    deriv counterexampleMapValue (Real.sqrt (n * Real.pi))⁻¹ =
      1 - 2 * (-1 : ℝ)^n * Real.sqrt (n * Real.pi)) ∧
  (∀ ε : ℝ, 0 < ε →
    (∃ x : ℝ, 0 < |x| ∧ |x| < ε ∧ deriv counterexampleMapValue x < 0) ∧
    (∃ x : ℝ, 0 < |x| ∧ |x| < ε ∧ 0 < deriv counterexampleMapValue x)) ∧
  (∀ U : Set ℝ, U ∈ 𝓝 0 → ¬ InjOn counterexampleMapValue U)

end Specs.ShiftLimits.Classical.InverseMap
