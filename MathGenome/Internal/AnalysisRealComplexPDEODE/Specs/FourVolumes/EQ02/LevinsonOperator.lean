import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02.Levinson
variable {n : ℕ}

abbrev Column (n : ℕ) (T : ℝ) := BoundedContinuousFunction (Ici T) (Fin n → ℂ)

def Separation (L : Fin n → ℝ → ℂ) (k : Fin n) (a C : ℝ) (S : Set (Fin n)) : Prop :=
  ∀ j, let d := fun t => (L j t - L k t).re
       (j ∈ S → Tendsto (fun t => ∫ x in a..t, d x) atTop atBot ∧
         ∀ u v : ℝ, a ≤ u → u ≤ v → (∫ x in u..v, d x) ≤ C) ∧
       (j ∉ S → ∀ u v : ℝ, a ≤ u → u ≤ v → -C ≤ ∫ x in u..v, d x)

def kernel (L : Fin n → ℝ → ℂ) (k j : Fin n) (t u : ℝ) :=
  Complex.exp (∫ x in u..t, L j x - L k x)

open Classical in
/-- Signed range indicator on the integration tail. -/
def weight (L : Fin n → ℝ → ℂ) (k : Fin n) (S : Set (Fin n)) (j : Fin n) (t u : ℝ) :=
  if j ∈ S then if u ≤ t then kernel L k j t u else 0
  else if t ≤ u then -kernel L k j t u else 0

def value {T : ℝ} (z : Column n T) (u : ℝ) := z ⟨max T u, le_max_left T u⟩

def entry {T : ℝ} (L : Fin n → ℝ → ℂ) (R : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    (k : Fin n) (S : Set (Fin n)) (z : Column n T) (t : Ici T) (j : Fin n) :=
  (if j = k then (1 : ℂ) else 0) +
    ∫ u in Ici T, weight L k S j t u * (R u (value z u)) j

def rate (R : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) (C T : ℝ) :=
  Real.exp C * ∫ u in Ici T, ‖R u‖

end FourVolumes.EQ02.Levinson

open FourVolumes.EQ02.Levinson
def Specs.FourVolumes.EQ02.levinsonOperator : Prop :=
  ∀ {n : ℕ} (L : Fin n → ℝ → ℂ) (R : ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    (k : Fin n) (a C : ℝ) (S : Set (Fin n)), 0 ≤ C →
    (∀ j, ContinuousOn (L j) (Ici a)) → IntegrableOn R (Ici a) →
    Separation L k a C S →
    ∃ T : ℝ, a ≤ T ∧ rate R C T < 1 ∧
      ∃ F : Column n T → Column n T,
        (∀ z t j, F z t j = entry L R k S z t j) ∧
        (∀ z w, dist (F z) (F w) ≤ rate R C T * dist z w) ∧
        ∃ z, F z = z
