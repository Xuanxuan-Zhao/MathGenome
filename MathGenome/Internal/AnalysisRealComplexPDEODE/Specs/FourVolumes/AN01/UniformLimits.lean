import MathGenome.SingleVariableAnalysis.FunctionSeries
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Filter SingleVariableAnalysis
open scoped Topology
namespace Specs.FourVolumes.AN01
universe u

def uniformErrorType : Type (u + 1) := {E : Type u} → (E → ℝ) → (E → ℝ) → ENNReal

noncomputable def uniformErrorValue : {E : Type u} → (E → ℝ) → (E → ℝ) → ENNReal :=
  fun g f => ⨆ x, ENNReal.ofReal |g x - f x|

def uniform_iff_sup : Prop :=
  ∀ {E : Type u} (F : ℕ → E → ℝ) (f : E → ℝ),
    RealUniformConverges F f ↔
      Tendsto (fun n => ⨆ x : E, ENNReal.ofReal |F n x - f x|) atTop (𝓝 0)

def sup_empty : Prop :=
  ∀ {E : Type u} [IsEmpty E] (g f : E → ℝ),
    (⨆ x : E, ENNReal.ofReal |g x - f x|) = 0

def uniform_series_iff : Prop :=
  ∀ {E : Type u} (u : ℕ → E → ℝ) (f : E → ℝ),
    RealFunctionSeriesUniformHasSum u f ↔
      RealUniformConverges (fun N x => ∑ k ∈ Finset.range (N + 1), u k x) f

def locally_uniform_iff : Prop :=
  ∀ {U : Set ℝ}, IsOpen U → Set.OrdConnected U →
    ∀ (F : ℕ → U → ℝ) (f : U → ℝ), RealLocallyUniformConverges F f ↔
      ∀ (a b : ℝ) (h : Set.Icc a b ⊆ U),
        RealUniformConverges (fun n (x : Set.Icc a b) => F n ⟨x, h x.property⟩)
          (fun x => f ⟨x, h x.property⟩)

def uniform_cauchy_iff : Prop :=
  ∀ {E : Type u} (F : ℕ → E → ℝ),
    (∃ f : E → ℝ, RealUniformConverges F f) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x, |F n x - F m x| < ε

end Specs.FourVolumes.AN01
