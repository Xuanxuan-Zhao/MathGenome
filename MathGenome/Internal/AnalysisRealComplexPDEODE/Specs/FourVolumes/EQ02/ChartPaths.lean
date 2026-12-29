import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter
open scoped Manifold Topology ContDiff
namespace FourVolumes.EQ02.ChartPathTypes
universe u w

def transition : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (a b x : M), x ∈ (chartAt E a).source → x ∈ (chartAt E b).source →
    tangentCoordChange 𝓘(ℝ, E) x b x (v x) =
      fderiv ℝ (chartAt E b ∘ (chartAt E a).symm) (chartAt E a x)
        (tangentCoordChange 𝓘(ℝ, E) x a x (v x))

def chart_iff : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (a : M) {J : Set ℝ} {γ : ℝ → M}, MapsTo γ J (chartAt E a).source →
    (IsMIntegralCurveOn γ v J ↔ ∀ t ∈ J, HasDerivWithinAt (chartAt E a ∘ γ)
      (tangentCoordChange 𝓘(ℝ, E) (γ t) a (γ t) (v (γ t))) J t)

def local_exists : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (_hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M))) (s : ℝ) (x : M),
    ∃ γ : ℝ → M, γ s = x ∧ IsMIntegralCurveAt γ v s

def agreement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (_hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {I J : Set ℝ} {γ η : ℝ → M} {s : ℝ}, OrdConnected I → OrdConnected J →
    IsMIntegralCurveOn γ v I → IsMIntegralCurveOn η v J →
    s ∈ I ∩ J → γ s = η s → EqOn γ η (I ∩ J)

def maximal : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (_hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M))) (s : ℝ) (x : M),
    ∃ (I : Set ℝ) (γ : ℝ → M), IsOpen I ∧ OrdConnected I ∧ s ∈ I ∧ γ s = x ∧
      IsMIntegralCurveOn γ v I ∧
      ∀ (J : Set ℝ) (η : ℝ → M), OrdConnected J → s ∈ J → η s = x →
        IsMIntegralCurveOn η v J → J ⊆ I ∧ EqOn γ η J

end FourVolumes.EQ02.ChartPathTypes
