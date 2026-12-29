import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic

open Filter Topology
namespace FourVolumes.EQ01.AnalyticODE.Spec

def localODE (K : Type) [NontriviallyNormedField K] : Prop :=
  ∀ {I : Type} [Fintype I] (s₀ : K) (w₀ : I → K)
    (H : K × (I → K) → I → K), AnalyticAt K H (s₀, w₀) →
    ∃ w : K → I → K, w s₀ = w₀ ∧ AnalyticAt K w s₀ ∧
      (∀ᶠ s in 𝓝 s₀, HasDerivAt w (H (s, w s)) s) ∧
      ∀ v : K → I → K, v s₀ = w₀ → AnalyticAt K v s₀ →
        (∀ᶠ s in 𝓝 s₀, HasDerivAt v (H (s, v s)) s) → v =ᶠ[𝓝 s₀] w

def complexType : Prop := localODE ℂ
def realType : Prop := localODE ℝ

end FourVolumes.EQ01.AnalyticODE.Spec
