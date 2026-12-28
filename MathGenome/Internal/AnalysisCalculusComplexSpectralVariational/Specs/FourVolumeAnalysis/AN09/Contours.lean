import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Resolvent
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.BanachAlgebra.ContourCalculus

noncomputable section
namespace Specs.FourVolumeAnalysis.AN09

open Set ExpandedFA.BanachAlgebra.ContourCalculus

universe u

def polygonEdgesType := ∀ {ι : Type u} [Finite ι], Set ℂ → (ι → C1Arc) → Prop

/-- Reduced directed edges, before any matching of endpoints. Subdivide at
vertices. At an interior point the region locally occupies the open left
half-plane, which also gives the clockwise orientation around a hole.
The disjointness condition counts each surviving edge exactly once. -/
def polygonEdges {ι : Type u} [Finite ι] (D : Set ℂ) (e : ι → C1Arc) : Prop :=
  IsOpen D ∧ Bornology.IsBounded D ∧
  frontier D = ⋃ i, (e i).path '' Icc 0 1 ∧
  (∀ i j, i ≠ j → Disjoint ((e i).path '' Ioo 0 1) ((e j).path '' Icc 0 1)) ∧
  ∀ i, let p := (e i).path
       p 0 ≠ p 1 ∧
       (∀ t ∈ Icc (0 : ℝ) 1, p t = p 0 + t • (p 1 - p 0)) ∧
       ∀ t ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
         ∀ z ∈ Metric.ball (p t) r, z ∈ D ↔
           0 < ((z - p t) / (p 1 - p 0)).im

def polygonBoundaryType := Set ℂ → Cycle → Prop

def polygonBoundary (D : Set ℂ) (Γ : Cycle) : Prop := polygonEdges D Γ.arc

def contourValueType :=
  ∀ {A : Type u} [NormedRing A] [NormedAlgebra ℂ A], Cycle → A → (ℂ → ℂ) → A

def contourValue {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (Γ : Cycle) (T : A) (f : ℂ → ℂ) : A :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • cycleIntegral Γ (fun z => f z • resolvent T z)

def holomorphicValueType :=
  ∀ {A : Type u} [NormedRing A] [NormedAlgebra ℂ A], A → Set ℂ → (ℂ → ℂ) → A

def holomorphicValue {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (T : A) (U : Set ℂ) (f : ℂ → ℂ) : A :=
  contourValue (Spec.SelectedCycleValue (spectrum ℂ T) U) T f

end Specs.FourVolumeAnalysis.AN09
