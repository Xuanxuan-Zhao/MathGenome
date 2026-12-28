import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Contours

namespace Specs.FourVolumeAnalysis.AN09
open Set ExpandedFA.BanachAlgebra.ContourCalculus

def polygonEdgesCycle : Prop :=
  ∀ {ι : Type*} [Finite ι] {D : Set ℂ} {e : ι → C1Arc}, polygonEdges D e →
    ∃ Γ : Cycle, ∃ σ : Fin Γ.count ≃ ι, Γ.arc = e ∘ σ

def polygonBoundaryIndex : Prop :=
  ∀ {D : Set ℂ} {Γ : Cycle}, polygonBoundary D Γ →
    (∀ z ∈ D, Γ.winding z = 1) ∧ (∀ z ∉ closure D, Γ.winding z = 0)

def polygonBoundaryAdmissible : Prop :=
  ∀ {D K U : Set ℂ} {Γ : Cycle}, polygonBoundary D Γ → K ⊆ D → closure D ⊆ U →
    Γ.Admissible K U

def existsPolygonBoundary : Prop :=
  ∀ {K U : Set ℂ}, IsCompact K → IsOpen U → K ⊆ U →
    ∃ (D : Set ℂ) (Γ : Cycle), polygonBoundary D Γ ∧ K ⊆ D ∧ closure D ⊆ U ∧
      Γ.Admissible K U

end Specs.FourVolumeAnalysis.AN09
