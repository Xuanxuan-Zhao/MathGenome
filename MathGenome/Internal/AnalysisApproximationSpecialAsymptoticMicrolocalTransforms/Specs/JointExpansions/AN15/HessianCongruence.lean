import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped ContDiff
open Metric Filter Topology
noncomputable section
namespace JointExpansions.AN15
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ
abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

def hess (f : E → ℝ) := fderiv ℝ (fderiv ℝ f)
def averaged (f : E → ℝ) (z : E) : Form E :=
  (2 : ℝ) • ∫ t in (0 : ℝ)..1, (1-t) • hess f (t • z)

def RegularCenter (f : E → ℝ) : Prop :=
  fderiv ℝ f 0 = 0 ∧ (∀ u v, hess f 0 u v = hess f 0 v u) ∧
  ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ), e.toContinuousLinearMap = hess f 0

def factor (R : Op E → Op E) (f : E → ℝ) (z : E) :=
  R ((hess f 0).inverse.comp (averaged f z))

def Represents (R : Op E → Op E) (f : E → ℝ) (z : E) : Prop :=
  f z - f 0 = (1/2 : ℝ) * averaged f z z z ∧
  ∀ u v, hess f 0 (factor R f z u) (factor R f z v) = averaged f z u v

def WorksOn (R : Op E → Op E) (f : E → ℝ) (r : ℝ) : Prop :=
  averaged f 0 = hess f 0 ∧ factor R f 0 = 1 ∧
  ContDiffOn ℝ ∞ (factor R f) (ball 0 r) ∧ ∀ z ∈ ball (0 : E) r, Represents R f z

def ExpectedCongruence : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∃ R : Op E → Op E, AnalyticAt ℝ R 1 ∧ R 1 = 1 ∧
    (∀ᶠ A in 𝓝 (1 : Op E), R A * R A = A) ∧
    (∀ f : E → ℝ, (∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ f x) → RegularCenter f →
      ∃ r > 0, WorksOn R f r) ∧
    (∀ (ι : Type) (f : ι → E → ℝ) (a : ℝ), 0 < a →
      (∀ i, ContDiffOn ℝ ∞ (f i) (ball 0 a) ∧ RegularCenter (f i)) →
      (∀ n : ℕ, 0 < n → ∃ C : ℝ, ∀ i, ∀ z ∈ ball (0 : E) a,
        ‖iteratedFDeriv ℝ n (f i) z‖ ≤ C) →
      (∃ C : ℝ, ∀ i, ‖(hess (f i) 0).inverse‖ ≤ C) →
      ∃ r > 0, r ≤ a ∧ (∀ i, WorksOn R (f i) r) ∧
        ∀ n : ℕ, ∃ C : ℝ, ∀ i, ∀ z ∈ ball (0 : E) r,
          ‖iteratedFDeriv ℝ n (factor R (f i)) z‖ ≤ C) ∧
    (∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      (p : P) (c : P → E) (φ : P × E → ℝ),
      (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ c q) → (∀ᶠ x in 𝓝 (p,c p), ContDiffAt ℝ ∞ φ x) →
      (∀ᶠ q in 𝓝 p, fderiv ℝ (fun z => φ (q,c q + z)) 0 = 0) →
      RegularCenter (fun z => φ (p,c p + z)) →
      ∃ U ∈ 𝓝 p, ∃ r > 0,
        (∀ q ∈ U, WorksOn R (fun z => φ (q,c q + z)) r) ∧
        ContDiffOn ℝ ∞ (fun x : P × E => factor R (fun z => φ (x.1,c x.1 + z)) x.2)
          (U ×ˢ ball 0 r))
end JointExpansions.AN15
