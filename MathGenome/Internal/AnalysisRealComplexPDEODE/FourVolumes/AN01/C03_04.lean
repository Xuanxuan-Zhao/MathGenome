import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

namespace FourVolumes.AN01

universe u

/-- AN-01, Theorem 1.18 (Heine–Cantor). -/
theorem heineCantor {K : Type u} [MetricSpace K] [CompactSpace K]
    {𝕜 : Type} [RCLike 𝕜] {f : K → 𝕜} (hf : Continuous f) :
    UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous hf

/-- The closed interval carries its relative metric and is compact. -/
theorem heineCantorIcc {a b : ℝ} {𝕜 : Type} [RCLike 𝕜]
    {f : Set.Icc a b → 𝕜} (hf : Continuous f) : UniformContinuous f :=
  heineCantor hf

end FourVolumes.AN01
