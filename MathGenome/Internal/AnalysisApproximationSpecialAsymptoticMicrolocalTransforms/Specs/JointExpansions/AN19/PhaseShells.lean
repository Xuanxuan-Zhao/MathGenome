import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DistributionOrder

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.Shells

variable {d N : ℕ}

def data (U : Opens (E d)) (Ω : Set (E d × E N)) (φ : E d × E N → ℝ)
    (μ : ℝ) (a : E d × E N → ℂ) : Prop :=
  Ω ⊆ (U : Set (E d)) ×ˢ Set.univ ∧ NondegeneratePhase Ω φ ∧
  angularLocalization Ω a ∧ phaseSymbol U μ a ∧
  -- The punctured frequency domain is empty in dimension zero.
  (N = 0 → ∀ x ∈ U, a (x,0) = 0)

def outside (Ω : Set (E d × E N)) (φ : E d × E N → ℝ)
    (a : E d × E N → ℂ) (x ξ : E d) : Prop :=
  ∀ q ∈ criticalSet Ω φ ∩ phaseEssentialSupport a, q.1 = x →
    ¬ ∀ z, (phaseLift φ q).2 z = dot z ξ

def normalized (φ : E d × E N → ℝ) (t : ℝ) (v : E d) (q : E d × E N) :=
  t * φ q - dot q.1 v

def Expected.phaseEstimates : Prop :=
  ∀ {d N : ℕ} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ},
    NondegeneratePhase Ω φ → ∀ K ⊆ Ω, IsCompact K →
    (∀ j : ℕ, ∃ B : ℝ, ∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → ∀ v : E d, t + ‖v‖ = 1 →
      ‖iteratedFDeriv ℝ j (normalized φ t v) q‖ ≤ B) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → ∀ v : E d, t + ‖v‖ = 1 →
      (t ≤ c ∨ ‖v‖ ≤ c) → c ≤ ‖fderiv ℝ (normalized φ t v) q‖

def Expected.separation : Prop :=
  ∀ {d N : ℕ} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
    (a : E d × E N → ℂ) (x ξ : E d), NondegeneratePhase Ω φ → ξ ≠ 0 →
    outside Ω φ a x ξ → ∀ K ⊆ Ω, IsCompact K →
    ∃ W : Set (E d × E N), IsOpen W ∧ K ∩ phaseEssentialSupport a ⊆ W ∧
      ∃ V ∈ 𝓝 x, ∃ Γ, JointAnalysis.AN11.IsOpenCone Γ ∧ ξ ∈ Γ ∧
        ∃ c : ℝ, 0 < c ∧ ∀ q ∈ K ∩ W, q.1 ∈ V →
          ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Γ, t + ‖v‖ = 1 →
            c ≤ ‖fderiv ℝ (normalized φ t v) q‖

def annular (ψ : E N → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ᶠ u in 𝓝 0, ψ u = 0

def Expected.rescaling : Prop :=
  ∀ {d N : ℕ} {U : Opens (E d)} {μ : ℝ} {a : E d × E N → ℂ},
    phaseSymbol U μ a → ∀ K ⊆ (U : Set (E d)) ×ˢ {u : E N | u ≠ 0}, IsCompact K →
    ∀ j : ℕ, ∃ B : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ q ∈ K,
      ‖iteratedFDeriv ℝ j (fun p : E d × E N => (R ^ (-μ) : ℝ) • a (p.1,R • p.2)) q‖ ≤ B

def piece (φ : E d × E N → ℝ) (a : E d × E N → ℂ) (ψ : E N → ℂ)
    (R : ℝ) (f : E d → ℂ) : ℂ :=
  ∫ x, phaseCutoffKernel φ a ψ R⁻¹ x * f x

def Expected.pairing : Prop :=
  ∀ {d N : ℕ} {U : Opens (E d)} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
    {μ : ℝ} {a : E d × E N → ℂ}, data U Ω φ μ a →
    ∀ ψ : E N → ℂ, annular ψ → ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ R : ℝ, 1 ≤ R → ∀ f : TestSpace U, ∀ A : ℝ, 0 ≤ A →
      (∀ j ≤ M, ∀ x, ‖iteratedFDeriv ℝ j (⇑f) x‖ ≤ A) →
      ‖piece φ a ψ R f‖ ≤ C * R ^ (μ + N - M) * A

def Expected.fourierEstimate : Prop :=
  ∀ {d N : ℕ} {U : Opens (E d)} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
    {μ : ℝ} {a : E d × E N → ℂ}, data U Ω φ μ a →
    ∀ x ∈ U, ∀ ξ : E d, ξ ≠ 0 → outside Ω φ a x ξ →
    ∃ χ : TestSpace U, (∀ᶠ y in 𝓝 x, χ y = 1) ∧
      ∃ Γ, JointAnalysis.AN11.IsOpenCone Γ ∧ ξ ∈ Γ ∧
      ∀ ψ : E N → ℂ, annular ψ → ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ R : ℝ, 1 ≤ R → ∀ ζ ∈ Γ,
        ‖piece φ a ψ R (fun y => Complex.exp (-Complex.I * dot y ζ) * χ y)‖ ≤
          C * R ^ (μ + N) * ((1 + R + ‖ζ‖) ^ M)⁻¹

def regularizers (b : ℕ → E N → ℂ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i)) ∧
  (∀ θ, θ ≠ 0 → Tendsto (fun i => b i θ) atTop (𝓝 1)) ∧
  (∀ j : ℕ, ∃ C : ℝ, ∀ i (R : ℝ), 0 < R → ∀ u : E N, ‖u‖ = 1 →
    ‖iteratedFDeriv ℝ j (fun w : E N => b i (R • w)) u‖ ≤ C)

def Expected.convergence : Prop :=
  ∀ {d N : ℕ} {U : Opens (E d)} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
    {μ : ℝ} {a : E d × E N → ℂ}, data U Ω φ μ a →
    ∃ K : DistributionSpace U,
      (∀ χ, FrequencyCutoff χ → ∀ f : TestSpace U,
        Tendsto (fun ε => ∫ x, phaseCutoffKernel φ a χ ε x * f x) (𝓝[>] 0) (𝓝 (K f))) ∧
      (∀ b, regularizers b → ∀ f : TestSpace U,
        Tendsto (fun i => piece φ a (b i) 1 f) atTop (𝓝 (K f))) ∧
      ∀ χ, FrequencyCutoff χ → ∀ f : TestSpace U,
        HasSum (fun j : ℕ => piece φ a (fun w => χ ((2 : ℝ)⁻¹ • w) - χ w)
          ((2 : ℝ)^j) f) (K f - piece φ a χ 1 f)

end JointExpansions.AN19.Shells
