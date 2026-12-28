import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section

namespace FourVolumeAnalysis.AN02

abbrev VolterraSpace := C(Set.Icc (0 : ℝ) 1, ℝ)

def sineOp (u : VolterraSpace) : VolterraSpace :=
  ⟨fun t => Real.sin (u t), Real.continuous_sin.comp u.continuous⟩

def cosMultiplier (u : VolterraSpace) : VolterraSpace →L[ℝ] VolterraSpace :=
  ContinuousLinearMap.mul ℝ VolterraSpace
    ⟨fun t => Real.cos (u t), Real.continuous_cos.comp u.continuous⟩

end FourVolumeAnalysis.AN02

open FourVolumeAnalysis.AN02
namespace Specs.FourVolumeAnalysis.AN02

def sineOp_lipschitz : Prop := LipschitzWith 1 sineOp

def sineOp_remainder : Prop := ∀ u v : VolterraSpace,
  ‖sineOp (u + v) - sineOp u - cosMultiplier u v‖ ≤ ‖v‖ ^ 2 / 2

def cosMultiplier_norm : Prop := ∀ u : VolterraSpace, ‖cosMultiplier u‖ ≤ 1

def cosMultiplier_sub : Prop := ∀ u w : VolterraSpace,
  ‖cosMultiplier u - cosMultiplier w‖ ≤ ‖u - w‖

def sineOp_hasFDerivAt : Prop := ∀ u : VolterraSpace, HasFDerivAt sineOp (cosMultiplier u) u

def sineOp_contDiff : Prop := ContDiff ℝ 1 sineOp

end Specs.FourVolumeAnalysis.AN02
