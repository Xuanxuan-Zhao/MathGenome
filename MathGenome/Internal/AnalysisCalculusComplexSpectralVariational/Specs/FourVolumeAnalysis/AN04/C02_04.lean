import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CycleDefs
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch09.Rouche

open Set D12Complex
namespace Specs.FourVolumeAnalysis.AN04.C02_04

/-- The image is given on all active paths, with the same parameter intervals.
The signed order is defined wherever its weight can matter. -/
def argumentPrinciple_type : Prop :=
  ∀ (Ω : Set ℂ) (F : ℂ → RiemannSphere) (Γ : IntegralCycle),
    ScalarMeromorphicOn Ω F → Γ.trace ⊆ Ω →
    (∀ w, w ∉ Ω → Γ.index w = 0) →
    (∀ a ∈ Ω, a ∈ Γ.trace ∨ Γ.index a ≠ 0 →
      ¬ EqOn F (fun _ => sphereFinite 0) (connectedComponentIn Ω a)) →
    (∀ z ∈ Γ.trace, F z ≠ sphereFinite 0 ∧ F z ≠ sphereInfty) →
    let w := fun a => Γ.index a * (((scalarSignedOrder F a).getD 0 : ℤ) : ℂ)
    let J := Γ.integral (logDeriv (scalarFinitePart F)) / (2 * Real.pi * Complex.I : ℂ)
    (∀ a, Γ.index a ≠ 0 → ∃ m : ℤ, scalarSignedOrder F a = some m) ∧
    (Function.support w).Finite ∧
    (∀ a, a ∈ Function.support w ↔
      Γ.index a ≠ 0 ∧ (F a = sphereFinite 0 ∨ F a = sphereInfty)) ∧
    ∃ p : PiecewiseC1Path → PiecewiseC1Path,
      (∀ γ ∈ Γ.chain.support,
        (p γ).path.a = γ.path.a ∧ (p γ).path.b = γ.path.b ∧
        ∀ t, p γ t = scalarFinitePart F (γ t)) ∧
      ∃ Δ : IntegralCycle, Δ.chain = Γ.chain.mapDomain p ∧
        0 ∉ Δ.trace ∧ Δ.index 0 = J ∧ J = ∑ᶠ a, w a

/-- Finite index-weighted sums of analytic multiplicities on a common open neighborhood. -/
def roucheCycle_type : Prop := Specs.D12Complex.Ch09.Rouche.cycle_type

/-- Ordinary multiplicity sums over exactly the zeros in the open disk. -/
def roucheCircle_type : Prop := Specs.D12Complex.Ch09.Rouche.circle_type

end Specs.FourVolumeAnalysis.AN04.C02_04
