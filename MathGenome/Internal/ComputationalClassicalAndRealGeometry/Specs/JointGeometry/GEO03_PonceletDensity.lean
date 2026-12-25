import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_TangentBiquadratic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Sqrt

namespace JointGeometry.Specs.GEO03.Poncelet.Density

open Biquadratic
open scoped ContDiff

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The two affine charts, with `true` denoting the reciprocal chart. -/
def chart : Bool → ℝ → Parameter
  | false, s => ![1, s]
  | true, s => ![s, 1]

noncomputable def density (K C : Plane ≃ᵃ[ℝ] P) (i : Bool) (s : ℝ) : ℝ :=
  1 / Real.sqrt (discriminant K C (chart i s))

def ChartType := Bool → ℝ → Parameter

def DensityType := ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
  (Plane ≃ᵃ[ℝ] P) → (Plane ≃ᵃ[ℝ] P) → Bool → ℝ → ℝ

def ChartCover : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K : Plane ≃ᵃ[ℝ] P) (p : P), p ∈ boundary K ↔
      ∃ (i : Bool) (s : ℝ), point K (chart i s) = p

def DensityTransition : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K C : Plane ≃ᵃ[ℝ] P), StrictlyNested K C →
    (∀ i s, 0 < density K C i s) ∧
    ∀ s : ℝ, s ≠ 0 →
      point K (chart true s⁻¹) = point K (chart false s) ∧
      density K C true s⁻¹ * |deriv (fun x : ℝ => x⁻¹) s| = density K C false s

def RootDerivativeSquares : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (K C : Plane ≃ᵃ[ℝ] P) (i j : Bool) (s t : ℝ),
    Q K C (chart i s) (chart j t) = 0 →
    (deriv (fun y => Q K C (chart i s) (chart j y)) t) ^ 2 =
      discriminant K C (chart i s) ∧
    (deriv (fun x => Q K C (chart i x) (chart j t)) s) ^ 2 =
      discriminant K C (chart j t)

def OrientedBranchTest : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (o : P ≃ᵃ[ℝ] Plane) (K C : Plane ≃ᵃ[ℝ] P), Positive o C → StrictlyNested K C →
    ∀ (i j : Bool) (s t : ℝ) (c : P), c ∈ inside C →
    Q K C (chart i s) (chart j t) = 0 →
      let p := point K (chart i s)
      let q := point K (chart j t)
      sideDet o p q c ≠ 0 ∧ (LeftStep o K C p q ↔ 0 < sideDet o p q c)

/-- Local graphs of the actual left-step relation in any available pair of charts,
with the pullback of the target density equal to the source density. -/
def SmoothInvariantLeftBranch : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (o : P ≃ᵃ[ℝ] Plane) (K C : Plane ≃ᵃ[ℝ] P), Positive o C → StrictlyNested K C →
    ∀ (i j : Bool) (s t : ℝ),
      LeftStep o K C (point K (chart i s)) (point K (chart j t)) →
      ∃ (U : Set ℝ) (f : ℝ → ℝ), IsOpen U ∧ s ∈ U ∧ f s = t ∧
        ContDiffOn ℝ ∞ f U ∧
        ∀ x ∈ U,
          LeftStep o K C (point K (chart i x)) (point K (chart j (f x))) ∧
          density K C j (f x) * |deriv f x| = density K C i x

end JointGeometry.Specs.GEO03.Poncelet.Density
