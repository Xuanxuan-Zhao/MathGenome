import Mathlib.Analysis.Complex.Basic

namespace Specs.FourVolumes.AN01

universe u

def heineCantor : Prop :=
  ∀ {K : Type u} [MetricSpace K] [CompactSpace K] {𝕜 : Type} [RCLike 𝕜]
    {f : K → 𝕜}, Continuous f → UniformContinuous f

def heineCantorIcc : Prop :=
  ∀ {a b : ℝ} {𝕜 : Type} [RCLike 𝕜] {f : Set.Icc a b → 𝕜},
    Continuous f → UniformContinuous f

end Specs.FourVolumes.AN01
