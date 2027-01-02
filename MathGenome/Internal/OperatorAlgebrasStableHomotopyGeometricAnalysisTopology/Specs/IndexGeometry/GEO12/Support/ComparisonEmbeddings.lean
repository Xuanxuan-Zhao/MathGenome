import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LimitAtlas

noncomputable section
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open P202.CompleteExponentialData Filter Set
open scoped Topology ContDiff
namespace IndexGeometry.GEO12.ComparisonEmbeddings
open MetricLimit NormalBounds LimitAtlas

variable {n : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]

def coordMap (c : ModelChart n .euclidean Y) (d : ModelChart n .euclidean X)
    (e : Y → X) (v : Euclidean n) : Euclidean n :=
  (d (e (c.symm ⟨v, by simp [modelSet]⟩))).val

def pulled {S : SmoothManifold n .euclidean X}
    (g : P202.MetricData.RiemannianMetric S)
    (d : ModelChart n .euclidean X) (hd : d ∈ S.smoothStructure.val)
    (z : Euclidean n → Euclidean n) (r t : Fin n) (x : Euclidean n) : ℝ :=
  let J := fderiv ℝ z x
  ∑ u, ∑ v, J (Pi.single r 1) u * (J (Pi.single t 1) v * coefficients g d hd (z x) u v)

/-- For equal-dimensional boundaryless manifolds, smooth immersion is tested
in one pair of charts at each point of the open domain. -/
def embedding (S : SmoothManifold n .euclidean Y) (T : SmoothManifold n .euclidean X)
    (U : Set Y) (e : Y → X) : Prop :=
  IsOpen (e '' U) ∧ Topology.IsEmbedding (fun y : U => e y.val) ∧
  ∀ y ∈ U, ∃ c ∈ S.smoothStructure.val, ∃ d ∈ T.smoothStructure.val,
    y ∈ c.source ∧ e y ∈ d.source ∧
    ContDiffAt ℝ ∞ (coordMap c d e) (c y).val ∧
    Function.Injective (fderiv ℝ (coordMap c d e) (c y).val)

def compactness : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 0 < ρ → ∀ (K : ℕ → ℝ) (s : ℕ → Slice n ρ K),
  ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y)
    (p : Y) (S : SmoothManifold n .euclidean Y) (g : P202.MetricData.RiemannianMetric S)
    (U : ℕ → Set Y) (e : ∀ i, Y → (s (φ i)).X)
    (c : ℕ → ModelChart n .euclidean Y) (hc : ∀ j, c j ∈ S.smoothStructure.val)
    (d : ∀ i, ℕ → ModelChart n .euclidean (s (φ i)).X)
    (hd : ∀ i j, d i j ∈ (s (φ i)).S.smoothStructure.val),
    StrictMono φ ∧ (∀ x y, lengthDistance g x y = dist x y) ∧ CompleteSpace Y ∧
    Monotone U ∧ (∀ A, IsCompact A → ∀ᶠ i in atTop, A ⊆ U i) ∧
    (∀ i, IsOpen (U i) ∧ IsCompact (closure (U i)) ∧ p ∈ U i ∧
      e i p = (s (φ i)).o ∧ embedding S (s (φ i)).S (U i) (e i)) ∧
    (∀ y, ∃ j, y ∈ (c j).source) ∧
    ∀ j, let D := {v : Euclidean n | (⟨v, by simp [modelSet]⟩ : ModelSpace n .euclidean) ∈ (c j).target}
         (∀ A, IsCompact A → A ⊆ D → ∀ᶠ i in atTop, ∀ x ∈ A,
           e i ((c j).symm ⟨x, by simp [modelSet]⟩) ∈ (d i j).source) ∧
         ∀ r t, smoothOnCompacts D
           (fun i => pulled (s (φ i)).g (d i j) (hd i j) (coordMap (c j) (d i j) (e i)) r t)
           (fun x => coefficients g (c j) (hc j) x r t)

end IndexGeometry.GEO12.ComparisonEmbeddings

namespace Specs.IndexGeometry.GEO12.ComparisonEmbeddings
def compactnessType : Prop := _root_.IndexGeometry.GEO12.ComparisonEmbeddings.compactness
end Specs.IndexGeometry.GEO12.ComparisonEmbeddings
