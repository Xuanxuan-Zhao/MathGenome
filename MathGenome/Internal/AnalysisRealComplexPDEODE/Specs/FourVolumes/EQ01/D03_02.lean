import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TimeLift
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_06

noncomputable section
namespace FourVolumes.EQ01.D03_02.Spec
open MeasureTheory Time Triple.Spec Forms.Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {𝕜 X V H B : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  (i : HilbertTriple 𝕜 V H) (e : V →L[𝕜] X) (p : X →L[𝕜] H)
  (T : X →L[ℝ] B) (b : {t : ℝ // 0 < t})
local notation "D" => Antidual 𝕜 V
local notation "μ" => timeMeasure b

def Admissible (G u : ℝ → X) : Prop :=
  ∃ w : ℝ → V, MemLp w 2 μ ∧ MemTimeH1 b (J i ∘ w) ∧
    ∀ᵐ t ∂μ, u t = e (w t) + G t

def Solution (A : ℝ → X →L[𝕜] D) (x : H) (f : ℝ → D) (h : ℝ → B) (u : ℝ → X) : Prop :=
  T ∘ u =ᵐ[μ] h ∧ HasTimeDeriv b (fun t => j i (p (u t))) (fun t => f t - A t (u t)) ∧
  ∃ r : ℝ → H, ContinuousOn r (Set.Icc 0 b.val) ∧ r =ᵐ[μ] p ∘ u ∧ r 0 = x

def Result [CompleteSpace B] : Prop :=
  (∀ h : ℝ → B, MemTimeH1 b h → ∃ G, MemTimeH1 b G ∧ T ∘ G =ᵐ[μ] h) ∧
  ∀ (h : ℝ → B) (G : ℝ → X), MemTimeH1 b G → T ∘ G =ᵐ[μ] h →
    (∀ F, MemTimeH1 b F → T ∘ F =ᵐ[μ] h → ∀ u,
      Admissible i e b G u ↔ Admissible i e b F u) ∧
    ∀ (A : ℝ → X →L[𝕜] D) (K M ω α : ℝ) (a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜),
      (∀ z, AEStronglyMeasurable (fun t => A t z) μ) →
      (∀ᵐ t ∂μ, ‖A t‖ ≤ K) →
      (∀ t v w, a t v w = A t (e v) w) →
      MeasurableFamily b a M → ShiftedCoercive i b a ω α →
      ∀ (x : H) (f : ℝ → D), MemLp f 2 μ →
      ∃ u, Admissible i e b G u ∧ Solution i p T b A x f h u ∧
        ∀ v, Admissible i e b G v → Solution i p T b A x f h v → v =ᵐ[μ] u

open P201 P201Specs.Trace SpatialTrace.Spec
def OnDomain {n : ℕ} {Ω : Domain n} (tr : P201.H 𝕜 Ω 1 →L[ℝ] B) : Prop :=
  ∃ (_ : CompleteSpace B) (ι : HilbertTriple 𝕜 (H10 𝕜 Ω) (P201.Lp 𝕜 Ω 2)),
    ι.val = hZeroUnderlying Ω ∧ ∀ b,
    Result ι (P201Specs.hZeroSubmodule 𝕜 Ω).subtypeL (hUnderlying Ω 1) tr b

def realStatement : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω),
    ∃ (tr : P201.H ℝ Ω 1 →L[ℝ] Hhalf Ω h) (L : Hhalf Ω h →L[ℝ] P201.H ℝ Ω 1),
      AgreesWithSmooth tr ∧ Function.Surjective tr ∧ (∀ g, tr (L g) = g) ∧
      tr.ker = P201Specs.hZeroSubmodule ℝ Ω ∧ OnDomain tr

def complexStatement : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω),
    ∃ (tr : P201.H ℂ Ω 1 →L[ℝ] Data Ω h) (L : Data Ω h →L[ℝ] P201.H ℂ Ω 1),
      Exact tr L ∧ OnDomain tr

end FourVolumes.EQ01.D03_02.Spec
