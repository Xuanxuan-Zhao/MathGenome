import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChainDef
import Mathlib.Order.LiminfLimsup

noncomputable section

open Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.CTruncDef

open Base (T disk unitDisk)
open Geometry (conformalRadius green)
open CChainDef (chainChart)

abbrev chainTruncationSet_type := (ℝ → Set ℂ) → ℝ → ℝ → Set ℂ

/-- The component through zero after cutting the current domain at radius (r_*/2).
The radius parameter `r` represents (r_*>0). -/
def chainTruncatedComponent : chainTruncationSet_type :=
  fun U r K => connectedComponentIn (U K ∩ disk 0 (r / 2)) 0

/-- The truncated component in the normalized disk coordinates of the full domain. -/
def chainTruncatedDisk : chainTruncationSet_type :=
  fun U r K => chainChart U K '' chainTruncatedComponent U r K

abbrev chainTruncationLoss_type := (ℝ → Set ℂ) → ℝ → ℝ → ℝ

/-- The loss in the logarithm of the conformal radius at zero. -/
def chainTruncationLoss : chainTruncationLoss_type :=
  fun U r K => Real.log (conformalRadius (U K) 0 /
    conformalRadius (chainTruncatedComponent U r K) 0)

abbrev centeredGreen_type := Set ℂ → ℂ → ℝ≥0∞

/-- Green height with pole at zero and the shared zero extension off the domain. -/
def centeredGreen : centeredGreen_type :=
  fun O z => green O 0 z

abbrev chainFractionalGreenLoss_type := (ℝ → Set ℂ) → ℝ → ℝ → ℂ → ℝ

/-- On the punctured open disk the quotient uses finite Green heights.
At the pole the fractional loss is set to zero. -/
def chainFractionalGreenLoss : chainFractionalGreenLoss_type :=
  fun U r K z =>
    if z = 0 then 0 else
      1 - (centeredGreen (chainTruncatedDisk U r K) z).toReal /
        (centeredGreen unitDisk z).toReal

abbrev chainDirectionalLoss_type := (ℝ → Set ℂ) → ℝ → ℝ → T → ℝ

/-- The lower limit along approaches to the circle direction from inside the disk. -/
def chainDirectionalLoss : chainDirectionalLoss_type :=
  fun U r K ξ => Filter.liminf (chainFractionalGreenLoss U r K) (𝓝[unitDisk] (ξ : ℂ))

end Specs.YeChenExp.CTruncDef
