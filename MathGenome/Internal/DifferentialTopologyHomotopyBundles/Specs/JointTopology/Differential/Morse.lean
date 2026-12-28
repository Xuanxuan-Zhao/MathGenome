import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Localization.Partitions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Scalar Morse theory in the full ambient coordinates of a smooth chart. -/
namespace JointTopology.MorseData
open SmoothManifolds SmoothManifolds.ModelData Filter Topology
noncomputable section
universe u

/-- Squared Euclidean length, with the empty sum zero. -/
def squareSum {n : ℕ} (x : Euclidean n) : ℝ :=
  ∑ i : Fin n, x i ^ 2

def disk (n : ℕ) : Set (Euclidean n) :=
  {x | squareSum x ≤ 1}

/-- Indexed by disk dimension, so index zero denotes the empty sphere. -/
def sphereBoundary (n : ℕ) : Set (Euclidean n) :=
  {x | squareSum x = 1}

def quadraticModel {k l : ℕ} (x : Euclidean k) (y : Euclidean l) : ℝ :=
  -squareSum x + squareSum y

def IsSmoothReal {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) : Prop :=
  PartitionData.ScalarSmooth S.smoothStructure.val f

def IsChartExtension {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M)
    (c : ModelChart n a M) (g : Euclidean n → ℝ) : Prop :=
  c ∈ S.smoothStructure.val ∧ p ∈ c.source ∧
    ∃ U : Set (Euclidean n), IsOpen U ∧ (c p).val ∈ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g U ∧ (fun q => g (c q).val) =ᶠ[𝓝 p] f

/-- The derivative acts on all n coordinates, including the normal at a boundary point. -/
def IsCriticalChart {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M)
    (c : ModelChart n a M) (g : Euclidean n → ℝ) : Prop :=
  IsChartExtension S f p c g ∧ fderiv ℝ g (c p).val = 0

def IsCritical {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M) : Prop :=
  ∃ c g, IsCriticalChart S f p c g

def chartHessian {n : ℕ} (g : Euclidean n → ℝ) (z : Euclidean n) : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ g) z

def HasHessianIn {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M)
    (c : ModelChart n a M) (g : Euclidean n → ℝ) (H : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ) : Prop :=
  IsCriticalChart S f p c g ∧ H = chartHessian g (c p).val

def IsNonsingular {n : ℕ} (H : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ) : Prop :=
  ∀ v, (∀ w, H v w = 0) → v = 0

/-- The zero subspace is admissible and all dimensions are bounded by n. -/
def negativeIndex {n : ℕ} (H : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ) : ℕ :=
  sSup {d : ℕ | ∃ V : Submodule ℝ (Euclidean n), Module.finrank ℝ V = d ∧
    ∀ v ∈ V, v ≠ 0 → H v v < 0}

def HasIndex {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M) (k : ℕ) : Prop :=
  ∃ c g H, HasHessianIn S f p c g H ∧ negativeIndex H = k

def IsNondegenerateCritical {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M) : Prop :=
  ∃ c g H, HasHessianIn S f p c g H ∧ IsNonsingular H

def IsMorse {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) : Prop :=
  IsSmoothReal S f ∧ ∀ p, IsCritical S f p → IsNondegenerateCritical S f p

def sublevel {M : Type u} (f : M → ℝ) (t : ℝ) : Set M :=
  {p | f p ≤ t}

def level {M : Type u} (f : M → ℝ) (t : ℝ) : Set M :=
  {p | f p = t}

def slab {M : Type u} (f : M → ℝ) (s t : ℝ) : Set M :=
  f ⁻¹' Set.Icc s t

/-- A nonzero scalar differential is onto. The test is vacuous on an empty fiber. -/
def IsRegularLevel {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (t : ℝ) : Prop :=
  ∀ p ∈ level f t, ∃ c g, IsChartExtension S f p c g ∧ fderiv ℝ g (c p).val ≠ 0

namespace Contracts

def squareSumType := ∀ {n : ℕ} (_x : Euclidean n), ℝ
def squareSumValue : squareSumType := @squareSum

def diskType := ∀ (n : ℕ), Set (Euclidean n)
def diskValue : diskType := @disk

def sphereBoundaryType := ∀ (n : ℕ), Set (Euclidean n)
def sphereBoundaryValue : sphereBoundaryType := @sphereBoundary

def quadraticModelType := ∀ {k l : ℕ} (_x : Euclidean k) (_y : Euclidean l), ℝ
def quadraticModelValue : quadraticModelType := @quadraticModel

def IsSmoothRealType := ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (_S : Manifold n a M) (_f : M → ℝ), Prop
def IsSmoothRealValue : IsSmoothRealType := @IsSmoothReal

def IsChartExtensionType := ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (_S : Manifold n a M) (_f : M → ℝ) (_p : M)
    (_c : ModelChart n a M) (_g : Euclidean n → ℝ), Prop
def IsChartExtensionValue : IsChartExtensionType := @IsChartExtension

def IsCriticalChartType := ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (_S : Manifold n a M) (_f : M → ℝ) (_p : M)
    (_c : ModelChart n a M) (_g : Euclidean n → ℝ), Prop
def IsCriticalChartValue : IsCriticalChartType := @IsCriticalChart

def IsCriticalType := ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (_S : Manifold n a M) (_f : M → ℝ) (_p : M), Prop
def IsCriticalValue : IsCriticalType := @IsCritical

def chartHessianType := ∀ {n : ℕ} (_g : Euclidean n → ℝ) (_z : Euclidean n), Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ
def chartHessianValue : chartHessianType := @chartHessian

def HasHessianInType := ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (_S : Manifold n a M) (_f : M → ℝ) (_p : M)
    (_c : ModelChart n a M) (_g : Euclidean n → ℝ) (_H : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ), Prop
def HasHessianInValue : HasHessianInType := @HasHessianIn

def IsNonsingularType := ∀ {n : ℕ} (_H : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ), Prop
def IsNonsingularValue : IsNonsingularType := @IsNonsingular

def negativeIndexType := ∀ {n : ℕ} (_H : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ), ℕ
def negativeIndexValue : negativeIndexType := @negativeIndex

def HasIndexType := ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (_S : Manifold n a M) (_f : M → ℝ) (_p : M) (_k : ℕ), Prop
def HasIndexValue : HasIndexType := @HasIndex

def IsNondegenerateCriticalType := ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (_S : Manifold n a M) (_f : M → ℝ) (_p : M), Prop
def IsNondegenerateCriticalValue : IsNondegenerateCriticalType := @IsNondegenerateCritical

def IsMorseType := ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (_S : Manifold n a M) (_f : M → ℝ), Prop
def IsMorseValue : IsMorseType := @IsMorse

def sublevelType := ∀ {M : Type u} (_f : M → ℝ) (_t : ℝ), Set M
def sublevelValue : sublevelType := @sublevel

def levelType := ∀ {M : Type u} (_f : M → ℝ) (_t : ℝ), Set M
def levelValue : levelType := @level

def slabType := ∀ {M : Type u} (_f : M → ℝ) (_s _t : ℝ), Set M
def slabValue : slabType := @slab

def IsRegularLevelType := ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (_S : Manifold n a M) (_f : M → ℝ) (_t : ℝ), Prop
def IsRegularLevelValue : IsRegularLevelType := @IsRegularLevel

end Contracts
end
end JointTopology.MorseData
