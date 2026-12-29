import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace FourVolumes.EQ01.C02_09.Spec
abbrev Plane := ℝ × ℝ
abbrev pos : Measure ℝ := volume.restrict (Ioi 0)
abbrev slab : Measure Plane := pos.prod volume
def initial (x : ℝ) : ℝ := if 0 < x then 1 else 0
def jump (z : Plane) : ℝ := if z.1 / 2 < z.2 then 1 else 0
def fan (z : Plane) : ℝ := max 0 (min (z.2 / z.1) 1)
def flux (r : ℝ) := r^2 / 2
def q (r : ℝ) := r^3 / 3
def Test (φ : Plane → ℝ) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ
def D (φ : Plane → ℝ) (v z : Plane) := fderiv ℝ φ z v
def bulk (u : Plane → ℝ) (A B : ℝ → ℝ) (φ : Plane → ℝ) (z : Plane) :=
  A (u z) * D φ (1,0) z + B (u z) * D φ (0,1) z
def balance (u : Plane → ℝ) (A B : ℝ → ℝ) (φ : Plane → ℝ) :=
  (∫ z, bulk u A B φ z ∂slab) + ∫ x : ℝ, A (initial x) * φ (0,x)
def entropy (u : Plane → ℝ) : Prop :=
  ∀ φ, Test φ → (∀ z, 0 ≤ φ z) → tsupport φ ⊆ {z | 0 < z.1} →
    0 ≤ ∫ z, bulk u flux q φ z ∂slab
def burgers : Prop :=
  (∀ φ, Test φ →
    balance jump id flux φ = 0 ∧ balance fan id flux φ = 0 ∧
    balance fan flux q φ = 0 ∧
    -balance jump flux q φ = (1/12 : ℝ) * ∫ t : ℝ in Ioi 0, φ (t,t/2)) ∧
  entropy fan ∧ ¬ entropy jump
def initialBalances : Prop :=
  ∀ φ : Plane → ℝ, Spatial.Spec.InitialSpaceTimeTest φ →
    balance jump id flux φ = 0 ∧ balance fan id flux φ = 0 ∧
    balance fan flux q φ = 0 ∧
    -balance jump flux q φ = (1/12 : ℝ) * ∫ t : ℝ in Ioi 0, φ (t,t/2)
end FourVolumes.EQ01.C02_09.Spec
