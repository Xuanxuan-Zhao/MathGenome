import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch05.LocalZeroFactorization
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

open Set Filter Metric D12Complex
namespace Specs.FourVolumeAnalysis.AN04.C04_01

def montel : Prop :=
  ∀ (Ω : Set ℂ) (S : Set (ℂ → ℂ)), IsOpen Ω → (∀ g ∈ S, HolomorphicOn Ω g) →
    ((∀ K : Set ℂ, IsCompact K → K ⊆ Ω →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ S, ∀ z ∈ K, ‖g z‖ ≤ M) ↔
    ∀ F : ℕ → ℂ → ℂ, (∀ n, F n ∈ S) →
      ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧ HolomorphicOn Ω f ∧
        TendstoLocallyUniformlyOn (fun n => F (φ n)) f atTop Ω)

def closedDiskCounts : Prop :=
  ∀ (Ω : Set ℂ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
    IsDomain Ω → (∀ n, HolomorphicOn Ω (F n)) → HolomorphicOn Ω f →
    TendstoLocallyUniformlyOn F f atTop Ω → ¬ EqOn f (fun _ => 0) Ω →
    ∀ (c : ℂ) (r : ℝ), 0 ≤ r → closedBall c r ⊆ Ω →
      (∀ z ∈ sphere c r, f z ≠ 0) →
      ∀ᶠ n in atTop, (∀ z ∈ sphere c r, F n z ≠ 0) ∧
        ∃ s t : Finset ℂ,
          (∀ z, z ∈ s ↔ z ∈ closedBall c r ∧ f z = 0) ∧
          (∀ z, z ∈ t ↔ z ∈ closedBall c r ∧ F n z = 0) ∧
          (∀ z ∈ s, Specs.D12Complex.Ch05.LocalZeroFactorization.HasFiniteOrder_value
            f z (analyticOrderNatAt f z)) ∧
          (∀ z ∈ t, Specs.D12Complex.Ch05.LocalZeroFactorization.HasFiniteOrder_value
            (F n) z (analyticOrderNatAt (F n) z)) ∧
          (∑ z ∈ s, analyticOrderNatAt f z) = ∑ z ∈ t, analyticOrderNatAt (F n) z

def zeroFreeLimit : Prop :=
  ∀ (Ω : Set ℂ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
    IsDomain Ω → (∀ n, HolomorphicOn Ω (F n)) →
    TendstoLocallyUniformlyOn F f atTop Ω → (∀ n, ∀ z ∈ Ω, F n z ≠ 0) →
    (∀ z ∈ Ω, f z ≠ 0) ∨ EqOn f (fun _ => 0) Ω

def injectiveLimit : Prop :=
  ∀ (Ω : Set ℂ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
    IsDomain Ω → (∀ n, HolomorphicOn Ω (F n)) →
    TendstoLocallyUniformlyOn F f atTop Ω → (∀ n, InjOn (F n) Ω) →
    InjOn f Ω ∨ ∃ c : ℂ, EqOn f (fun _ => c) Ω

end Specs.FourVolumeAnalysis.AN04.C04_01
