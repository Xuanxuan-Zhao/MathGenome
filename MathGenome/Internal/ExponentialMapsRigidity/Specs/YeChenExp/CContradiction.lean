import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLift
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.CContradiction

open Base (planeArea)
open CLiftDef (CLiftData endpoint)
open Limits (HolomorphicConvergesOn)

universe u v

/-- The affine changes of coordinate act on the values of the lift charts.
The common open limit domain contains the whole real stretch segment. -/
def HasAffineChartLimit {ι : Type u} (l : Filter ι) (M : ℝ)
    (O : ι → Set ℂ) (J : ι → ℂ → ℂ) : Prop :=
  ∃ (D : Set ℂ) (scale center : ι → ℂ) (slope offset : ℂ),
    Complex.ofReal '' Icc (1 : ℝ) M ⊆ D ∧ slope ≠ 0 ∧
    (∀ᶠ i in l, scale i ≠ 0) ∧
    HolomorphicConvergesOn l O D (fun i z => scale i * J i z + center i)
      (fun z => slope * z + offset)

def affine_chart_derivative_ratio_type : Prop :=
  ∀ {ι : Type u} (l : Filter ι) {M : ℝ} (O : ι → Set ℂ) (J : ι → ℂ → ℂ),
    1 < M → HasAffineChartLimit l M O J →
    Tendsto (fun i => deriv (J i) (M : ℂ) / deriv (J i) 1) l (𝓝 1)

def uniform_affine_chart_derivative_ratio_type : Prop :=
  ∀ {ι : Type u} (l : Filter ι) {M : ℝ} (X : ι → Type v)
    (O : ∀ i, X i → Set ℂ) (J : ∀ i, X i → ℂ → ℂ),
    1 < M → (∀ i, Nonempty (X i)) →
    (∀ x : ∀ i, X i, HasAffineChartLimit l M (fun i => O i (x i)) (fun i => J i (x i))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x : X i,
      |‖deriv (J i x) (M : ℂ) / deriv (J i x) 1‖ - 1| < ε

/-- For a fixed stretch the data need only exist on a large set of indices.
The input area and the output bound use constants fixed before the stretch. -/
def EventualLiftAreaBounds {ι : Type u} (l : Filter ι) (M b C : ℝ) : Prop :=
  ∃ (S : Set ι) (L : Type v) (_ : Countable L) (d : S → CLiftData M L) (B : S → Set ℂ),
    S ∈ l ∧
    (∀ i : S, ENNReal.ofReal b ≤ planeArea (d i).A ∧
      planeArea (B i) ≤ ENNReal.ofReal C ∧ NullMeasurableSet (B i) planeArea ∧
      range (endpoint (d i)) ⊆ B i ∧
      ∀ x y : (d i).A, endpoint (d i) x = endpoint (d i) y → (d i).label x = (d i).label y) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ hi : i ∈ S, ∀ x : (d ⟨i, hi⟩).A,
      |‖deriv ((d ⟨i, hi⟩).chart x).J (M : ℂ) /
        deriv ((d ⟨i, hi⟩).chart x).J 1‖ - 1| < ε

def lift_area_fixed_stretch_type : Prop :=
  ∀ {ι : Type u} (l : Filter ι) [NeBot l] {M b C : ℝ},
    1 < M → 0 < b → 0 ≤ C → EventualLiftAreaBounds.{u,v} l M b C → M * b ≤ C

def lift_area_contradiction_type : Prop :=
  ∀ {ι : Type u} (l : Filter ι) [NeBot l] {b C : ℝ},
    0 < b → 0 ≤ C → (∀ M : ℝ, 1 < M → EventualLiftAreaBounds.{u,v} l M b C) → False

end Specs.YeChenExp.CContradiction
