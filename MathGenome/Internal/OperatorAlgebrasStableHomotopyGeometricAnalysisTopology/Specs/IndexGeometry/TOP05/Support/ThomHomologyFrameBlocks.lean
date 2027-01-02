import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomLevels
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VBundle

open JointTopology
namespace IndexGeometry.TOP05.ThomHomologyFrameBlocks
open ThomLevels

def splitType : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (U V W : VBundle ℂ X)
    (u : ∀ z, U.E z →ₗ[ℂ] (ℕ → ℂ))
    (v : ∀ z, V.E z →ₗ[ℂ] (ℕ → ℂ))
    (w : ∀ z, W.E z →ₗ[ℂ] (ℕ → ℂ)),
    (∀ z, Function.Injective (u z)) →
    (∀ z, Function.Injective (v z)) →
    (∀ z, Function.Injective (w z)) →
    (∀ (D : Type) [TopologicalSpace D] (p : D → X), Continuous p →
      ∀ t : ∀ d, U.E (p d), Continuous (fun d => (⟨p d,t d⟩ : U.Total)) ↔
        Continuous (fun d => u (p d) (t d))) →
    (∀ (D : Type) [TopologicalSpace D] (p : D → X), Continuous p →
      ∀ t : ∀ d, V.E (p d), Continuous (fun d => (⟨p d,t d⟩ : V.Total)) ↔
        Continuous (fun d => v (p d) (t d))) →
    (∀ (D : Type) [TopologicalSpace D] (p : D → X), Continuous p →
      ∀ t : ∀ d, W.E (p d), Continuous (fun d => (⟨p d,t d⟩ : W.Total)) ↔
        Continuous (fun d => w (p d) (t d))) →
    ∀ {r s N M L : ℕ} (i : Fin (N+M) ↪ Fin L),
    (∀ z, ∃ (a : Frame ℂ r N) (b : Frame ℂ s M) (c : Frame ℂ (r+s) L),
      joined i a b c ∧ LinearMap.range (u z) = LinearMap.range c.eval ∧
        LinearMap.range (v z) = LinearMap.range a.eval ∧
        LinearMap.range (w z) = LinearMap.range b.eval) →
    ∃ e : ∀ z, U.E z ≃ₗ[ℂ] V.E z × W.E z,
      Continuous (fun z : U.Total => (⟨z.1,(e z.1 z.2).1⟩ : V.Total)) ∧
      Continuous (fun z : U.Total => (⟨z.1,(e z.1 z.2).2⟩ : W.Total))

end IndexGeometry.TOP05.ThomHomologyFrameBlocks
