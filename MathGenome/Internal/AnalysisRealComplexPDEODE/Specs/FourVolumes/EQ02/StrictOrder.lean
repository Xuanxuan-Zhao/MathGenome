import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Barrier

open Set Filter
open scoped Topology

namespace FourVolumes.EQ02.StrictOrderTypes

def right : Prop :=
  ∀ {U : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {I J : Set ℝ} {u v : ℝ → ℝ} {s : ℝ},
    ContinuousOn (Function.uncurry f) U → BarrierCurve U I u → BarrierCurve U J v →
    (∀ᶠ t in 𝓝[Ioi s] s, t ∈ I ∩ J ∧ u t < v t) →
    (∀ t ∈ I ∩ J, s < t → barrierResidual f I u t < barrierResidual f J v t) →
    ∀ t ∈ I ∩ J, s < t → u t < v t

def rightStart : Prop :=
  ∀ {U : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {I J : Set ℝ} {u v : ℝ → ℝ} {s : ℝ},
    ContinuousOn (Function.uncurry f) U → BarrierCurve U I u → BarrierCurve U J v →
    s ∈ I ∩ J → u s = v s → barrierResidual f I u s < barrierResidual f J v s →
    ∀ᶠ t in 𝓝[(I ∩ J) ∩ Ioi s] s, u t < v t

def left : Prop :=
  ∀ {U : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {I J : Set ℝ} {u v : ℝ → ℝ} {s : ℝ},
    ContinuousOn (Function.uncurry f) U → BarrierCurve U I u → BarrierCurve U J v →
    (∀ᶠ t in 𝓝[Iio s] s, t ∈ I ∩ J ∧ u t < v t) →
    (∀ t ∈ I ∩ J, t < s → barrierResidual f I u t > barrierResidual f J v t) →
    ∀ t ∈ I ∩ J, t < s → u t < v t

def leftStart : Prop :=
  ∀ {U : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {I J : Set ℝ} {u v : ℝ → ℝ} {s : ℝ},
    ContinuousOn (Function.uncurry f) U → BarrierCurve U I u → BarrierCurve U J v →
    s ∈ I ∩ J → u s = v s → barrierResidual f I u s > barrierResidual f J v s →
    ∀ᶠ t in 𝓝[(I ∩ J) ∩ Iio s] s, u t < v t

end FourVolumes.EQ02.StrictOrderTypes
