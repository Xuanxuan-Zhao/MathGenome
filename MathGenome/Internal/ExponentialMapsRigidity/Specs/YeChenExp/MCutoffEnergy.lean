import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Specs.YeChenExp.MCutoffEnergy

open Base (planeArea unitDisk UnivalentOn)
open Geometry (hyperbolicDistance)

abbrev logCutoff_type := ℝ → ℝ → ℂ → ℝ

/-- The parameters are the two logarithmic heights, with (a<κ). -/
def logCutoff : logCutoff_type := fun a κ z =>
  if ‖z‖ ≤ Real.exp (-κ) then 1
  else if Real.exp (-a) ≤ ‖z‖ then 0
  else (-Real.log ‖z‖ - a) / (κ - a)

abbrev logCutoffEnergyDensity_type := ℝ → ℝ → ℂ → ℝ≥0∞

/-- Squared gradient on the transition annulus, extended by zero. -/
def logCutoffEnergyDensity : logCutoffEnergyDensity_type := fun a κ z =>
  if Real.exp (-κ) < ‖z‖ ∧ ‖z‖ < Real.exp (-a) then
    ENNReal.ofReal (((κ - a) * ‖z‖)⁻¹ ^ 2)
  else 0

def logCutoff_gradient_type : Prop :=
  ∀ {a κ : ℝ}, a < κ →
    ∀ᵐ z ∂planeArea, DifferentiableAt ℝ (logCutoff a κ) z ∧
      ENNReal.ofReal (‖fderiv ℝ (logCutoff a κ) z‖ ^ 2) = logCutoffEnergyDensity a κ z

def logCutoff_totalEnergy_type : Prop :=
  ∀ {a κ : ℝ}, a < κ →
    (∫⁻ z, logCutoffEnergyDensity a κ z ∂planeArea) =
      ENNReal.ofReal (2 * Real.pi / (κ - a))

def logCutoff_hyperbolicLipschitz_type : Prop :=
  ∀ {d₀ a κ : ℝ} {g : ℂ → ℂ} {p : ℂ},
    0 < d₀ → d₀ ≤ κ - a → UnivalentOn unitDisk g →
    p ∉ g '' unitDisk → ‖p‖ ≤ Real.exp (-κ) →
    ∀ x ∈ unitDisk, ∀ y ∈ unitDisk,
      ENNReal.ofReal |logCutoff a κ (g y) - logCutoff a κ (g x)| ≤
        ENNReal.ofReal (4 / d₀) * hyperbolicDistance unitDisk x y

abbrev cutoffStripWidth_type := ℝ → ℝ
def cutoffStripWidth : cutoffStripWidth_type := fun d₀ => min (1 / 2) (d₀ / 64)

def logCutoff_horizontalVariation_type : Prop :=
  ∀ {d₀ a κ q : ℝ} {g : ℂ → ℂ} {p : ℂ},
    0 < d₀ → d₀ ≤ κ - a → UnivalentOn unitDisk g →
    p ∉ g '' unitDisk → ‖p‖ ≤ Real.exp (-κ) →
    0 < q → q < 1 → Real.exp (-a) ≤ ‖g 0‖ → ‖g (q : ℂ)‖ = Real.exp (-κ) →
    ∀ y : ℝ, |y| ≤ cutoffStripWidth d₀ * (1 - q) →
      (∀ t ∈ Icc (0 : ℝ) q, (t : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk) ∧
      1 / 2 ≤ logCutoff a κ (g ((q : ℂ) + (y : ℂ) * Complex.I)) -
        logCutoff a κ (g ((y : ℂ) * Complex.I))

def logCutoff_imageEnergy_type : Prop :=
  ∀ {d₀ a κ q : ℝ} {g : ℂ → ℂ} {p : ℂ},
    0 < d₀ → d₀ ≤ κ - a → UnivalentOn unitDisk g →
    p ∉ g '' unitDisk → ‖p‖ ≤ Real.exp (-κ) →
    0 < q → q < 1 → Real.exp (-a) ≤ ‖g 0‖ → ‖g (q : ℂ)‖ = Real.exp (-κ) →
    ENNReal.ofReal (cutoffStripWidth d₀ * (1 - q) / (2 * q)) ≤
      ∫⁻ z in g '' unitDisk, logCutoffEnergyDensity a κ z ∂planeArea

end Specs.YeChenExp.MCutoffEnergy
