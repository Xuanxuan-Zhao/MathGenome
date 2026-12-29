import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ChartPaths
open Set
open scoped Manifold ContDiff
namespace FourVolumes.EQ02.ChartFlowSpec
universe u w

def flow : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (_hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M))),
    ∃ (D : Set (ℝ × M)) (Φ : ℝ × M → M),
      IsOpen D ∧ ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ Φ D ∧
      (∀ x : M, let I := {t | (t, x) ∈ D}
                 let γ := fun t => Φ (t, x)
                 OrdConnected I ∧ 0 ∈ I ∧ γ 0 = x ∧ IsMIntegralCurveOn γ v I ∧
                 ∀ (J : Set ℝ) (η : ℝ → M), OrdConnected J → 0 ∈ J → η 0 = x →
                   IsMIntegralCurveOn η v J → J ⊆ I ∧ EqOn γ η J) ∧
      (CompactSpace M → D = univ)

end FourVolumes.EQ02.ChartFlowSpec
