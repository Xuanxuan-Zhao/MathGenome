import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Hadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

open Filter Set Topology
namespace Specs.FourVolumes.EQ01.C03_02
universe u v

def DifferenceEstimate : Prop :=
  ∀ {D : Type u} {X : Type v} [MetricSpace D] [MetricSpace X]
    (R : D → X → Prop) (K : ℝ),
    (∀ d, ∃ x, R d x) →
    (∀ d e x y, R d x → R e y → dist x y ≤ K * dist d e) →
    WellPosed R

def CubeRoot : Prop :=
  WellPosed (fun d x : ℝ => x ^ 3 = d) ∧
  ∀ S : ℝ → ℝ, (∀ d, S d ^ 3 = d) →
    ∀ M δ : ℝ, 0 < δ → ∃ d : ℝ, 0 < d ∧ d < δ ∧
      M * dist d 0 < dist (S d) (S 0)

noncomputable section

/-- The real representative is constrained only on the closed time interval. -/
def IVP (T d : ℝ) (u : C(Icc (0 : ℝ) T, ℝ)) : Prop :=
  ∃ f : ℝ → ℝ, f 0 = d ∧ (∀ t : Icc (0 : ℝ) T, f t = u t) ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt f (f t) t

def flow (T d : ℝ) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t => Real.exp t * d, by fun_prop⟩

def Growth : Prop :=
  (∀ T : ℝ, 0 ≤ T → WellPosed (IVP T) ∧
    (∀ d u, IVP T d u ↔ u = flow T d) ∧
    ∀ d e, dist (flow T d) (flow T e) = Real.exp T * dist d e) ∧
  ∀ K : ℝ, ∃ T : ℝ, 0 < T ∧ K < dist (flow T 1) (flow T 0)

abbrev Interval := Icc (0 : ℝ) 1

/-- A C¹ datum represented by its value and derivative, both continuous
on the closed interval. Endpoint derivatives are one-sided. -/
def Jet (u v : C(Interval, ℝ)) : Prop :=
  ∃ f : ℝ → ℝ, ∀ x : Interval, f x = u x ∧ HasDerivWithinAt f (v x) Interval x

def wave (n : ℕ) : C(Interval, ℝ) :=
  ⟨fun x => Real.sin (n * (x : ℝ)) / n, by fun_prop⟩

def DataTopology : Prop :=
  (∀ u v w, Jet u v → Jet u w → v = w) ∧
  (∀ u v : C(Interval, ℝ), Jet u v → |v ⟨0, by simp [Interval]⟩| ≤ ‖u‖ + ‖v‖) ∧
  Tendsto wave atTop (𝓝 0) ∧
  (∀ n : ℕ, 0 < n → ∃ v, Jet (wave n) v ∧ v ⟨0, by simp [Interval]⟩ = 1) ∧
  ¬ ∃ F : C(Interval, ℝ) → ℝ, ContinuousOn F {u | ∃ v, Jet u v} ∧
    ∀ u v, Jet u v → F u = v ⟨0, by simp [Interval]⟩
end
end Specs.FourVolumes.EQ01.C03_02
