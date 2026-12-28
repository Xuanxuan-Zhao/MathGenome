import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.RungeCompact
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

open D12Complex Filter
open Specs.D12Complex.Ch07.RationalInfinity.Objects

namespace Specs.FourVolumeAnalysis.AN04.C05_01

def compactRunge : Prop :=
  Specs.FourVolumeAnalysis.AN04.RungeCompact.allowedPoles

def polynomialRunge : Prop :=
  Specs.FourVolumeAnalysis.AN04.RungeCompact.polynomialApproximation

/-- Only points of A outside the open set can be used as poles. -/
def openRunge : Prop :=
  ∀ (Ω : Set ℂ) (A : Set RiemannSphere) (f : ℂ → ℂ), IsOpen Ω →
    (∀ p ∈ (sphereFinite '' Ω)ᶜ,
      (connectedComponentIn (sphereFinite '' Ω)ᶜ p ∩ A).Nonempty) →
    HolomorphicOn Ω f →
    ∃ P Q : ℕ → Polynomial ℂ,
      (∀ n, Q n ≠ 0) ∧
      (∀ n p, extension (P n) (Q n) p = sphereInfty → p ∈ A ∩ (sphereFinite '' Ω)ᶜ) ∧
      (∀ n, ∀ z ∈ Ω, extension (P n) (Q n) (sphereFinite z) =
        sphereFinite (finiteCoordinate (extension (P n) (Q n) (sphereFinite z)))) ∧
      (∀ n, HolomorphicOn Ω
        (fun z => finiteCoordinate (extension (P n) (Q n) (sphereFinite z)))) ∧
      TendstoLocallyUniformlyOn
        (fun n z => finiteCoordinate (extension (P n) (Q n) (sphereFinite z)))
        f atTop Ω

end Specs.FourVolumeAnalysis.AN04.C05_01
