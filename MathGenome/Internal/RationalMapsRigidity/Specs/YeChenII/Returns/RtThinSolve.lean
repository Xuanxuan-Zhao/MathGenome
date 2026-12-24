import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtThinSpectrum
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcdefs

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace YeChenII.ThinSolveSpec

open ThinSpectrumSpec (TorusL2 haar quotient)
open QcSpec (HasW12Derivatives wirtingerBar wirtingerZ)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def mean (w : TorusL2) : ℂ := ∫ t, w t ∂haar

def constant (c : ℂ) : TorusL2 := c • AN06.Fourier.modeL2 1 2 0

def lift (D M : ℝ) (w : TorusL2) (z : ℂ) : ℂ :=
  w (quotient D M ![z.re, z.im])

/-- The zero-mean periodic solution with its physical coordinate partials,
and the isometry obtained by adjoining the corrected zero mode to ∂u. -/
def solve_type : Prop :=
  ∀ D M : ℝ, 0 < D → D ≤ M →
    ∃ U X Y : TorusL2 →ₗ[ℂ] TorusL2, ∃ S : TorusL2 →ₗᵢ[ℂ] TorusL2,
      ∀ w : TorusL2,
        mean (U w) = 0 ∧
        ‖U w‖ ≤ (M / Real.pi) * ‖w - constant (mean w)‖ ∧
        Real.sqrt (‖X w‖ ^ 2 + ‖Y w‖ ^ 2) = 2 * ‖w - constant (mean w)‖ ∧
        HasW12Derivatives univ (lift D M (U w)) (lift D M (X w)) (lift D M (Y w)) ∧
        (∀ᵐ z ∂ DiskSpec.planeArea,
          wirtingerBar (lift D M (X w) z) (lift D M (Y w) z) = lift D M w z - mean w) ∧
        (∀ᵐ z ∂ DiskSpec.planeArea,
          lift D M (S w) z =
            -mean w + wirtingerZ (lift D M (X w) z) (lift D M (Y w) z))

end YeChenII.ThinSolveSpec

namespace YeChenII.ThinSolveSpec

abbrev mean_type := type_of% mean
abbrev constant_type := type_of% constant
abbrev lift_type := type_of% lift

end YeChenII.ThinSolveSpec
