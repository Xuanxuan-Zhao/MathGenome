import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch05.TaylorSmoothness
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch05.LocalMappingNormalForm
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.ClusterPt

open D12Complex Filter Set Metric
open scoped Topology

namespace Specs.FourVolumeAnalysis.AN04.C01_05

def taylor : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ) (a : ℂ), HolomorphicOn Ω f → a ∈ Ω →
    0 < infEDist a Ωᶜ ∧ infEDist a Ωᶜ ≤ powerSeriesRadius (Taylor.coefficients f a) ∧
    ∀ z ∈ eball a (infEDist a Ωᶜ),
      HasSum (fun n => Taylor.coefficients f a n * (z - a)^n) (f z)

def factorZero : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ) (a : ℂ), HolomorphicOn Ω f → a ∈ Ω →
    f a = 0 → ¬ (∀ᶠ z in 𝓝 a, f z = 0) →
    ∃ (m : ℕ) (h : ℂ → ℂ) (U : Set ℂ), 0 < m ∧ a ∈ U ∧ HolomorphicOn U h ∧
      h a ≠ 0 ∧ ∀ᶠ z in 𝓝 a, f z = (z - a)^m * h z

def identity : Prop :=
  ∀ (Ω S : Set ℂ) (f g : ℂ → ℂ) (a : ℂ),
    IsDomain Ω → HolomorphicOn Ω f → HolomorphicOn Ω g →
    S ⊆ Ω → a ∈ Ω → AccPt a (𝓟 S) → EqOn f g S → EqOn f g Ω

def normalForm : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ) (a : ℂ) (m : ℕ), HolomorphicOn Ω f → a ∈ Ω →
    analyticOrderAt (fun z => f z - f a) a = m →
    ∃ (U V : Set ℂ) (w v : ℂ → ℂ), a ∈ U ∧ U ⊆ Ω ∧ BiholomorphicPair U V w v ∧
      w a = 0 ∧ ∀ z ∈ U, f z = f a + (w z)^m

def openMapping : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → HolomorphicOn Ω f →
    (¬ ∃ c : ℂ, ∀ z ∈ Ω, f z = c) → IsOpenMap (fun z : Ω => f z)

def univalentInverse : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → HolomorphicOn Ω f → InjOn f Ω →
    ∃ g : ℂ → ℂ, BiholomorphicPair Ω (f '' Ω) f g

def univalentDeriv : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → HolomorphicOn Ω f → InjOn f Ω →
    ∀ a ∈ Ω, deriv f a ≠ 0

end Specs.FourVolumeAnalysis.AN04.C01_05
