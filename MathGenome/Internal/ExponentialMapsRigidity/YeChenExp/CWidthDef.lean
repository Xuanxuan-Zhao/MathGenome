import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLossDef

noncomputable section

open Function
open scoped BigOperators

namespace YeChenExp

abbrev relativeTerminal := Specs.YeChenExp.CWidthDef.relativeTerminal
abbrev relativeTerminalInv := Specs.YeChenExp.CWidthDef.relativeTerminalInv
abbrev additiveTerminal := Specs.YeChenExp.CWidthDef.additiveTerminal
abbrev additiveTerminalInv := Specs.YeChenExp.CWidthDef.additiveTerminalInv
abbrev logarithmicTerminal := Specs.YeChenExp.CWidthDef.logarithmicTerminal

/-- The width for (1 ≤ i ≤ q) with the last exponential step removed. -/
def relativeWidth (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ) : ℝ :=
  (lagHeight c Γ x q m 0).toReal *
    ∏ j ∈ Finset.Ico 1 i, B (lagHeight c Γ x q m j).toReal

/-- The width for (0 ≤ i ≤ q) in additive terminal coordinates. -/
def additiveWidth (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ) : ℝ :=
  lagRadius c Γ x q m 0 *
    ∏ j ∈ Finset.range i, B (lagHeight c Γ x q m j).toReal

def relativeLagMap (c x : ℂ) (q i : ℕ) (χi : ℂ → ℂ) (z : ℂ) : ℂ :=
  (f c)^[i - 1] (χi z) - lagPoint c x q 1

def additiveLagMap (c x : ℂ) (q i : ℕ) (χi : ℂ → ℂ) (z : ℂ) : ℂ :=
  (f c)^[i] (χi z) - lagPoint c x q 0

abbrev relativeInverseWidth := Specs.YeChenExp.CWidthDef.relativeInverseWidth
abbrev affineInverseBranch := Specs.YeChenExp.CWidthDef.affineInverseBranch

def affineForwardIterate (c : ℂ) (i : ℕ) (τ τinv : ℂ → ℂ) : ℂ → ℂ :=
  τinv ∘ (f c)^[i] ∘ τ

theorem relativeTerminal_inverse (y₀ : ℂ) (hy₀ : y₀ ≠ 0) :
    LeftInverse (relativeTerminalInv y₀) (relativeTerminal y₀) ∧
    RightInverse (relativeTerminalInv y₀) (relativeTerminal y₀) := by
  constructor
  · intro v
    change (y₀ * (1 + v) - y₀) / y₀ = v
    rw [show y₀ * (1 + v) - y₀ = v * y₀ by ring, mul_div_cancel_right₀ _ hy₀]
  · intro z
    change y₀ * (1 + (z - y₀) / y₀) = z
    rw [mul_add, mul_one, mul_div_cancel₀ _ hy₀, add_sub_cancel]

theorem additiveTerminal_inverse (y₀ : ℂ) :
    LeftInverse (additiveTerminalInv y₀) (additiveTerminal y₀) ∧
    RightInverse (additiveTerminalInv y₀) (additiveTerminal y₀) := by
  constructor
  · intro v
    change y₀ + v - y₀ = v
    exact add_sub_cancel_left _ _
  · intro z
    change y₀ + (z - y₀) = z
    exact add_sub_cancel _ _

theorem affineInverseBranch_zero (τ τinv : ℂ → ℂ) (hleft : LeftInverse τinv τ) :
    affineInverseBranch τinv τ = id :=
  funext hleft

theorem affineForwardIterate_inverse (c : ℂ) (i : ℕ) (τ τinv h : ℂ → ℂ) (S : Set ℂ)
    (hleft : LeftInverse τinv τ) (hright : RightInverse τinv τ)
    (hbranch : S.EqOn ((f c)^[i] ∘ h) τ) :
    S.EqOn (affineForwardIterate c i τ τinv ∘ affineInverseBranch τinv h) id := by
  intro v hv
  change τinv ((f c)^[i] (τ (τinv (h v)))) = v
  have heq : (f c)^[i] (h v) = τ v := hbranch hv
  rw [hright (h v), heq, hleft]

end YeChenExp
