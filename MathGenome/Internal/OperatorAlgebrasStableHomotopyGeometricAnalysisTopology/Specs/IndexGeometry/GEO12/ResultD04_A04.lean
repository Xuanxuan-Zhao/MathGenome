import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ComparisonEmbeddings
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.FixedAtlas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pointed

noncomputable section
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.MaximalFlowData P202.ConnectionData P202.GeodesicData
open Filter Set
namespace IndexGeometry.GEO12.ReferenceSlice
open Pointed RicciFlow FixedAtlas

/-- Test a common open normal radius in the boundaryless presentation.
The radius can be chosen strictly below the injectivity lower bound. -/
def HasRadius {n : ℕ} {X : Type} [TopologicalSpace X] {kind : SmoothManifolds.ModelKind}
    (S : SmoothManifold n kind X) (m : P202.MetricData.RiemannianMetric S)
    (C : Connection (tangentBundle S)) (ρ : ℝ) : Prop :=
  match kind, S, m, C with
  | .euclidean, S, m, C => ∃ F : CurveFamily (Phase S),
      P202.GeodesicData.IsMaximalFamily S C F ∧ NormalBounds.NormalRadius m F ρ
  | _, _, _, _ => False

def Injectivity {M : Manifold} (b : RiemannianMetric M) (ρ : ℝ) : Prop :=
  ∃ (m : P202.MetricData.RiemannianMetric M.presentation)
    (C : Connection (tangentBundle M.presentation)),
    Transport.Matches b m ∧ P202.LeviCivitaData.IsLeviCivita m C ∧
    HasRadius M.presentation m C ρ

variable {A : ℕ → Manifold} {Y : Manifold} {p : Y} {q : ∀ i, A i}

/-- Restrict both domains and maps without changing the spatial gauge. -/
def restrict (E : Comparison p q) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    Comparison (A := fun i => A (ψ i)) p (fun i => q (ψ i)) where
  domain i := E.domain (ψ i)
  map i := E.map (ψ i)
  opened i := E.opened (ψ i)
  nested := E.nested.comp hψ.monotone
  exhausts K hK := hψ.tendsto_atTop.eventually (E.exhausts K hK)
  openImage := hψ.tendsto_atTop.eventually E.openImage
  pointedEmbedding := hψ.tendsto_atTop.eventually E.pointedEmbedding

/-- Includes constant compact intervals and expanding domains exhausting
negative time. Bounds may depend on the compact subinterval. -/
def FlowData (b : ∀ i, RiemannianMetric (A i)) (a : ℝ) (I : Set ℝ)
    (J : ℕ → Set ℝ) (g : ∀ i, ℝ → RiemannianMetric (A i)) : Prop :=
  Convex ℝ I ∧ a ∈ I ∧ (∀ i, g i a = b i) ∧
  ∀ L : Set ℝ, IsCompact L → Convex ℝ L → a ∈ L → L ⊆ I →
    ∃ K : ℕ → ℝ, ∀ᶠ i in atTop, L ⊆ J i ∧ IsFlow (g i) L ∧ Controls (g i) L K

def Extends (E : Comparison p q) (b : ∀ i, RiemannianMetric (A i))
    (h : RiemannianMetric Y) : Prop :=
  ∀ a I J g, FlowData b a I J g →
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (H : ℝ → RiemannianMetric Y),
      H a = h ∧ IsFlow H I ∧ (∀ t ∈ I, completeMetric (H t)) ∧
      flowAlong (restrict E ψ hψ) (fun i => J (ψ i)) (fun i => g (ψ i)) I H

def ReferenceData (n : ℕ) (ρ : ℝ) (K : ℕ → ℝ)
    (b : ∀ i, RiemannianMetric (A i)) : Prop :=
  ∀ i, (A i).dim = n ∧ Closed (A i) ∧ ConnectedSpace (A i) ∧
    Injectivity (b i) ρ ∧ ∀ k, Bound (b i) (jet (b i) (curvatureForm (b i)) k) (K k)

def ReferenceLimit (n : ℕ) (E : Comparison p q)
    (b : ∀ i, RiemannianMetric (A i)) (h : RiemannianMetric Y) : Prop :=
  Y.dim = n ∧ Y.kind = .euclidean ∧ ConnectedSpace Y ∧
  completeMetric h ∧ sliceAlong E b h

def Compactness : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 0 < ρ → ∀ (K : ℕ → ℝ) (M : ℕ → Manifold)
    (o : ∀ i, M i) (b : ∀ i, RiemannianMetric (M i)), ReferenceData n ρ K b →
    ∃ (φ : ℕ → ℕ) (N : Manifold) (x : N) (h : RiemannianMetric N)
      (E : Comparison (A := fun i => M (φ i)) x (fun i => o (φ i))),
      StrictMono φ ∧ ReferenceLimit n E (fun i => b (φ i)) h ∧
      Extends E (fun i => b (φ i)) h
end IndexGeometry.GEO12.ReferenceSlice

namespace Specs.IndexGeometry.GEO12
def resultD04_A04 : Prop := _root_.IndexGeometry.GEO12.ReferenceSlice.Compactness
end Specs.IndexGeometry.GEO12
