import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

open Set
open scoped Matrix.Norms.Elementwise
namespace FourVolumes.EQ01.BoundaryCharts.Spec
open FourVolumes.EQ01.Spatial.Spec

def geometry : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m + 1)),
    Bornology.IsBounded (Ω : Set (Space (m + 1))) →
    P201.HasCkBoundary Ω 2 →
    P201.HasC11Boundary Ω ∧ P201.IsBoundedLipschitzOpen Ω

def matrixLipschitz : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m + 1)),
    Bornology.IsBounded (Ω : Set (Space (m + 1))) →
    P201.HasCkBoundary Ω 2 →
    ∀ A : Space (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      (∀ i j, CkUpToBoundary Ω 1 (fun x => A x i j)) →
      ∃ L, LipschitzOnWith L A (closure (Ω : Set (Space (m + 1))))

end FourVolumes.EQ01.BoundaryCharts.Spec
