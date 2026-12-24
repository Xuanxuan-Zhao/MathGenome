import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import Mathlib.Analysis.Complex.Trigonometric

noncomputable section

open Set

namespace Specs.YeChenExp.CLossDef

open Base (unitDisk)
open Geometry (hyperbolicDensity PlaneHolomorphicCover)

abbrev hyperbolicDeriv_type := Set ℂ → Set ℂ → (ℂ → ℂ) → ℂ → ℝ

/-- The modulus of the hyperbolic derivative, using the curvature −1
densities of the source and target domains in that order. -/
def hyperbolicDeriv : hyperbolicDeriv_type :=
  fun U V F z => ‖deriv F z‖ * hyperbolicDensity V (F z) / hyperbolicDensity U z

abbrev rightHalfPlane_type := Set ℂ

def rightHalfPlane : rightHalfPlane_type := {w | 0 < w.re}

abbrev powerModel_type := ℕ → ℂ → ℂ

/-- The finite model (p_m) on the unit disk for integral degrees (m ≥ 2). -/
def powerModel : powerModel_type := fun m z => z ^ m

abbrev exponentialModel_type := ℂ → ℂ

/-- The infinite-degree model (p_∞), with the right half-plane as source. -/
def exponentialModel : exponentialModel_type := fun w => Complex.exp (-w)

def powerModel_on_unitDisk_type : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    D12Complex.HolomorphicOn unitDisk (powerModel m) ∧
    MapsTo (powerModel m) unitDisk unitDisk

def exponentialModel_on_rightHalfPlane_type : Prop :=
  D12Complex.HolomorphicOn rightHalfPlane exponentialModel ∧
  MapsTo exponentialModel rightHalfPlane unitDisk

def exponentialModel_cover_type : Prop :=
  PlaneHolomorphicCover rightHalfPlane (unitDisk \ {0}) exponentialModel

abbrev X_type := ℝ → ℝ

/-- The height coordinate used in the cost of restriction. -/
def X : X_type := fun t => Real.sinh (t / 2) ^ 2

abbrev B_type := ℝ → ℝ

/-- The exponential model's derivative factor, with the value at zero filled in. -/
def B : B_type := fun t => if t = 0 then 1 else t / Real.sinh t

abbrev H_type := ℝ → ℝ

def H : H_type := fun t => -Real.log (B t)

abbrev infiniteLoss_type := ℝ → ℝ

def infiniteLoss : infiniteLoss_type := H

abbrev finiteLoss_type := ℕ → ℝ → ℝ

/-- The loss in the degree (m ≥ 2) model, as a function of target height. -/
def finiteLoss : finiteLoss_type := fun m t => H t - H (t / (m : ℝ))

end Specs.YeChenExp.CLossDef
