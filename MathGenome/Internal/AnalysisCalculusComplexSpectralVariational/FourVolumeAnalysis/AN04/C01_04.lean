import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C01_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CycleDefs
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.FiniteCycleCauchy
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.HomotopyIntegrals
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.SimplyConnectedCalculus

open D12Complex
open scoped Topology unitInterval

namespace FourVolumeAnalysis.AN04.C01_04

theorem index_eq_integral (Γ : IntegralCycle) (b : ℂ) (hb : b ∉ Γ.trace) :
    Γ.index b = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      Γ.integral (fun z => 1 / (z - b)) :=
  CycleDefs.index_eq_integral Γ b hb

theorem cycle_index_integer (Γ : IntegralCycle) (a : ℂ) (ha : a ∉ Γ.trace) :
    ∃ m : ℤ, Γ.index a = (m : ℂ) :=
  IndexProperties.cycle_index_integer Γ a ha

theorem cycle_index_locally_constant (Γ : IntegralCycle) (a : ℂ) (ha : a ∉ Γ.trace) :
    ∀ᶠ b in 𝓝 a, b ∉ Γ.trace ∧ Γ.index b = Γ.index a :=
  IndexProperties.cycle_index_locally_constant Γ a ha

theorem cycle_index_zero_on_unbounded_component (Γ : IntegralCycle) (a : ℂ)
    (ha : a ∉ Γ.trace) (hu : ¬ Bornology.IsBounded (connectedComponentIn Γ.traceᶜ a)) :
    Γ.index a = 0 :=
  IndexProperties.cycle_index_zero_on_unbounded_component Γ a ha hu

theorem cycle_cauchy_theorem (Ω : Set ℂ) (f : ℂ → ℂ) (Γ : IntegralCycle)
    (hf : HolomorphicOn Ω f) (hΓ : Γ.trace ⊆ Ω) (hzero : ∀ b, b ∉ Ω → Γ.index b = 0) :
    Γ.integral f = 0 :=
  FiniteCycleCauchy.cycle_cauchy_theorem Ω f Γ hf hΓ hzero

theorem cycle_cauchy_derivatives (Ω : Set ℂ) (f : ℂ → ℂ) (Γ : IntegralCycle)
    (hf : HolomorphicOn Ω f) (hΓ : Γ.trace ⊆ Ω) (hzero : ∀ b, b ∉ Ω → Γ.index b = 0)
    (a : ℂ) (ha : a ∈ Ω) (hat : a ∉ Γ.trace) (n : ℕ) :
    Γ.index a * iteratedDeriv n f a =
      (n.factorial : ℂ) / (2 * Real.pi * Complex.I) *
        Γ.integral (fun z => f z / (z - a) ^ (n + 1)) :=
  FiniteCycleCauchy.cycle_cauchy_derivatives Ω f Γ hf hΓ hzero a ha hat n

theorem fixed_endpoint_integral (Ω : Set ℂ) (f : ℂ → ℂ) (hf : HolomorphicOn Ω f)
    (γ η : PiecewiseC1Path) (hγ : γ.trace ⊆ Ω) (hη : η.trace ⊆ Ω)
    (H : C(I × I, ℂ)) (hH : ∀ p, H p ∈ Ω)
    (h₀ : ∀ t : I, H (0, t) = γ (γ.path.a + (γ.path.b - γ.path.a) * (t : ℝ)))
    (h₁ : ∀ t : I, H (1, t) = η (η.path.a + (η.path.b - η.path.a) * (t : ℝ)))
    (hs : ∀ s : I, H (s, 0) = γ.path.source)
    (he : ∀ s : I, H (s, 1) = γ.path.target) :
    γ.integral f = η.integral f :=
  HomotopyIntegrals.fixed_endpoint_integral Ω f hf γ η hγ hη H hH h₀ h₁ hs he

theorem free_loop_integral (Ω : Set ℂ) (f : ℂ → ℂ) (hf : HolomorphicOn Ω f)
    (γ η : PiecewiseC1Path) (hγ : γ.trace ⊆ Ω) (hη : η.trace ⊆ Ω)
    (hcγ : γ.IsClosed) (hcη : η.IsClosed)
    (H : C(I × I, ℂ)) (hH : ∀ p, H p ∈ Ω)
    (h₀ : ∀ t : I, H (0, t) = γ (γ.path.a + (γ.path.b - γ.path.a) * (t : ℝ)))
    (h₁ : ∀ t : I, H (1, t) = η (η.path.a + (η.path.b - η.path.a) * (t : ℝ)))
    (hc : ∀ s : I, H (s, 0) = H (s, 1)) :
    γ.integral f = η.integral f :=
  HomotopyIntegrals.free_loop_integral Ω f hf γ η hγ hη hcγ hcη H hH h₀ h₁ hc

theorem exists_primitive (Ω : Set ℂ) (f : ℂ → ℂ) (hΩ : IsDomain Ω)
    (hsc : IsSimplyConnected Ω) (hf : HolomorphicOn Ω f) :
    ∃ F : ℂ → ℂ, HolomorphicOn Ω F ∧ ∀ z ∈ Ω, deriv F z = f z :=
  SimplyConnectedCalculus.exists_primitive Ω f hΩ hsc hf

end FourVolumeAnalysis.AN04.C01_04
