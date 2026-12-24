import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHeightDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLossDef

noncomputable section

open Function Set
open scoped BigOperators

namespace Specs.YeChenExp.CWidthDef

abbrev terminalChart_type := ℂ → ℂ → ℂ

/-- Relative terminal coordinates for a nonzero terminal mark in the central
piece, in the regime where its Green height tends to infinity. -/
def relativeTerminal : terminalChart_type := fun y₀ v => y₀ * (1 + v)

/-- The inverse of the relative affine chart for a nonzero terminal mark. -/
def relativeTerminalInv : terminalChart_type := fun y₀ z => (z - y₀) / y₀

/-- Additive terminal coordinates for bounded terminal Green height. -/
def additiveTerminal : terminalChart_type := fun y₀ v => y₀ + v

def additiveTerminalInv : terminalChart_type := fun y₀ z => z - y₀

/-- The terminal projection for the logarithmic lift at positive lags. -/
def logarithmicTerminal : terminalChart_type := fun y₀ v => y₀ * Complex.exp v

abbrev terminalWidth_type := ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → ℝ

/-- The width at a relative lag `1 ≤ i ≤ q`, where the terminal height is finite
and the last exponential step is treated separately. -/
def relativeWidth : terminalWidth_type := fun c Γ x q m i =>
  (CHeightDef.lagHeight c Γ x q m 0).toReal *
    ∏ j ∈ Finset.Ico 1 i, CLossDef.B (CHeightDef.lagHeight c Γ x q m j).toReal

/-- The width at an additive lag `0 ≤ i ≤ q`, including the last
exponential step for every positive lag. -/
def additiveWidth : terminalWidth_type := fun c Γ x q m i =>
  CHeightDef.lagRadius c Γ x q m 0 *
    ∏ j ∈ Finset.range i, CLossDef.B (CHeightDef.lagHeight c Γ x q m j).toReal

abbrev terminalLagMap_type := ℂ → ℂ → ℕ → ℕ → (ℂ → ℂ) → ℂ → ℂ

/-- The relative displacement map on the source disk for a centered chart
`χi` at lag `1 ≤ i ≤ q`, stopping one iterate before the terminal mark. -/
def relativeLagMap : terminalLagMap_type := fun c x q i χi z =>
  (Exp.f c)^[i - 1] (χi z) - CPuzzleDef.lagPoint c x q 1

/-- The additive displacement map on the source disk for a centered chart
`χi` at lag `0 ≤ i ≤ q`. -/
def additiveLagMap : terminalLagMap_type := fun c x q i χi z =>
  (Exp.f c)^[i] (χi z) - CPuzzleDef.lagPoint c x q 0

abbrev relativeInverseWidth_type := ℝ → ℝ

/-- The width scale for a relative affine inverse disk. The logarithmic
lift uses the full relative width. -/
def relativeInverseWidth : relativeInverseWidth_type := fun W => min 1 W

abbrev affineInverseBranch_type := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ

/-- The map Hᵢ in either affine coordinate, with `τinv` the inverse
terminal chart and `h` the branch hᵢ. -/
def affineInverseBranch : affineInverseBranch_type := fun τinv h => τinv ∘ h

abbrev affineForwardIterate_type := ℂ → ℕ → (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ

/-- The map Aᵢ in either affine coordinate. -/
def affineForwardIterate : affineForwardIterate_type := fun c i τ τinv =>
  τinv ∘ (Exp.f c)^[i] ∘ τ

def relativeTerminal_inverse_type : Prop :=
  ∀ y₀ : ℂ, y₀ ≠ 0 →
    LeftInverse (relativeTerminalInv y₀) (relativeTerminal y₀) ∧
    RightInverse (relativeTerminalInv y₀) (relativeTerminal y₀)

def additiveTerminal_inverse_type : Prop :=
  ∀ y₀ : ℂ,
    LeftInverse (additiveTerminalInv y₀) (additiveTerminal y₀) ∧
    RightInverse (additiveTerminalInv y₀) (additiveTerminal y₀)

def affineInverseBranch_zero_type : Prop :=
  ∀ τ τinv : ℂ → ℂ, LeftInverse τinv τ → affineInverseBranch τinv τ = id

/-- The conjugated forward iterate inverts Hᵢ on the defining disk of hᵢ.
The affine inverse laws here apply to both terminal charts. -/
def affineForwardIterate_inverse_type : Prop :=
  ∀ (c : ℂ) (i : ℕ) (τ τinv h : ℂ → ℂ) (S : Set ℂ),
    LeftInverse τinv τ → RightInverse τinv τ →
    EqOn ((Exp.f c)^[i] ∘ h) τ S →
    EqOn (affineForwardIterate c i τ τinv ∘ affineInverseBranch τinv h) id S

end Specs.YeChenExp.CWidthDef
