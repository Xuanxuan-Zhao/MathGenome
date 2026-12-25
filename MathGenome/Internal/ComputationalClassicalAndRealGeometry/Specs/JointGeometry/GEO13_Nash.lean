import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact

/-! Euclidean, analytic, and semialgebraic interfaces for the Nash chapter. -/

namespace JointGeometry.Nash

universe u v

/-- Real Euclidean space with its standard inner product and topology. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Read the standard coordinates in the tuple representation of the ordered-ring syntax. -/
noncomputable def coordinates (n : ℕ) : Euclidean n ≃L[ℝ] (Fin n → ℝ) :=
  EuclideanSpace.equiv (Fin n) ℝ

/-- Identify the real line with the one-coordinate Euclidean space. -/
noncomputable def lineCoordinates : ℝ ≃L[ℝ] Euclidean 1 :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm

/-- Semialgebraicity with real parameters, in standard ambient coordinates. -/
def IsSemialgebraic {n : ℕ} (M : Set (Euclidean n)) : Prop :=
  OrderedRing.IsSemialgebraic (coordinates n '' M)

/-- The graph is tested in the combined input and output coordinates on the given domain. -/
def HasSemialgebraicGraph {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (f : M → N) : Prop :=
  OrderedRing.IsSemialgebraicMap (S := coordinates n '' M) fun x =>
    coordinates m (f ⟨(coordinates n).symm x.val, by
      obtain ⟨y, hy, hxy⟩ := x.property
      rw [← hxy, ContinuousLinearEquiv.symm_apply_apply]
      exact hy⟩).val

/-- A local presentation as a real analytic graph in split linear coordinates. -/
structure AnalyticGraphChart {n : ℕ} (M : Set (Euclidean n)) (d k : ℕ) where
  split : Euclidean n ≃L[ℝ] (Euclidean d × Euclidean k)
  ambient : Set (Euclidean n)
  isOpen_ambient : IsOpen ambient
  base : Set (Euclidean d)
  isOpen_base : IsOpen base
  height : Euclidean d → Euclidean k
  analytic_height : AnalyticOnNhd ℝ height base
  eq_graph : M ∩ ambient = (fun a => split.symm (a, height a)) '' base

namespace AnalyticGraphChart

variable {n d k : ℕ} {M : Set (Euclidean n)}

/-- Evaluate the graph parametrization at a point of the open base. -/
def param (c : AnalyticGraphChart M d k) (a : c.base) : M := by
  refine ⟨c.split.symm (a.val, c.height a.val), ?_⟩
  have h : c.split.symm (a.val, c.height a.val) ∈ M ∩ c.ambient := by
    rw [c.eq_graph]
    exact ⟨a.val, a.property, rfl⟩
  exact h.1

end AnalyticGraphChart

/-- The dimension can vary between components. All bases are open in the full model space. -/
def IsEmbeddedAnalyticManifold {n : ℕ} (M : Set (Euclidean n)) : Prop :=
  ∀ x : M, ∃ (d k : ℕ) (c : AnalyticGraphChart M d k), x.val ∈ c.ambient

/-- The fixed-dimension form of the embedded analytic manifold predicate. -/
def IsEmbeddedAnalyticManifoldOfDim {n : ℕ} (M : Set (Euclidean n)) (d : ℕ) : Prop :=
  ∀ x : M, ∃ (k : ℕ) (c : AnalyticGraphChart M d k), x.val ∈ c.ambient

def IsAffineNashManifold {n : ℕ} (M : Set (Euclidean n)) : Prop :=
  IsEmbeddedAnalyticManifold M ∧ IsSemialgebraic M

def IsAffineNashManifoldOfDim {n : ℕ} (M : Set (Euclidean n)) (d : ℕ) : Prop :=
  IsEmbeddedAnalyticManifoldOfDim M d ∧ IsSemialgebraic M

/-- Local analyticity in source and target graph charts. The open set W is
a neighborhood of the source coordinate on which the given map is represented. -/
def IsAnalyticMap {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (f : M → N) : Prop :=
  ∀ x : M, ∃ (d k e l : ℕ) (c : AnalyticGraphChart M d k) (b : AnalyticGraphChart N e l)
    (W : Set (Euclidean d)) (h : Euclidean d → Euclidean e),
    x.val ∈ c.ambient ∧ (f x).val ∈ b.ambient ∧
    IsOpen W ∧ (c.split x.val).1 ∈ W ∧ AnalyticOnNhd ℝ h W ∧
    ∃ hW : W ⊆ c.base, ∀ a : W, ∃ ha : h a.val ∈ b.base,
      f (c.param ⟨a.val, hW a.property⟩) = b.param ⟨h a.val, ha⟩

/-- A Nash map between affine Nash manifolds is analytic with semialgebraic graph. -/
def IsNashMap {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (f : M → N) : Prop :=
  IsAffineNashManifold M ∧ IsAffineNashManifold N ∧ IsAnalyticMap f ∧ HasSemialgebraicGraph f

/-- A real-valued Nash function, with the codomain the whole real line. -/
def IsNashFunction {n : ℕ} {M : Set (Euclidean n)} (f : M → ℝ) : Prop :=
  IsNashMap (N := Set.univ) fun x => ⟨lineCoordinates (f x), Set.mem_univ _⟩

/-- A bijection whose forward and inverse maps are Nash. -/
def IsNashDiffeomorphism {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (f : M ≃ N) : Prop :=
  IsNashMap f ∧ IsNashMap f.symm

/-- Compact subsets of the codomain have compact inverse images, in the given topologies. -/
def HasCompactPreimages {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K)

end JointGeometry.Nash

namespace Specs.GEO13_Nash

open JointGeometry.Nash
universe u v

def EuclideanType := ℕ → Type
def EuclideanValue := Euclidean

def CoordinatesType := ∀ n : ℕ, Euclidean n ≃L[ℝ] (Fin n → ℝ)
noncomputable def CoordinatesValue := coordinates

def LineCoordinatesType := ℝ ≃L[ℝ] Euclidean 1
noncomputable def LineCoordinatesValue := lineCoordinates

def SemialgebraicType := ∀ {n : ℕ}, Set (Euclidean n) → Prop
def SemialgebraicValue := @IsSemialgebraic

def SemialgebraicGraphType :=
  ∀ {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}, (M → N) → Prop
def SemialgebraicGraphValue := @HasSemialgebraicGraph

def AnalyticGraphChartType := ∀ {n : ℕ}, Set (Euclidean n) → ℕ → ℕ → Type
def AnalyticGraphChartValue := @AnalyticGraphChart

def EmbeddedAnalyticManifoldType := ∀ {n : ℕ}, Set (Euclidean n) → Prop
def EmbeddedAnalyticManifoldValue := @IsEmbeddedAnalyticManifold

def EmbeddedAnalyticManifoldOfDimType := ∀ {n : ℕ}, Set (Euclidean n) → ℕ → Prop
def EmbeddedAnalyticManifoldOfDimValue := @IsEmbeddedAnalyticManifoldOfDim

def AffineNashManifoldType := ∀ {n : ℕ}, Set (Euclidean n) → Prop
def AffineNashManifoldValue := @IsAffineNashManifold

def AffineNashManifoldOfDimType := ∀ {n : ℕ}, Set (Euclidean n) → ℕ → Prop
def AffineNashManifoldOfDimValue := @IsAffineNashManifoldOfDim

def AnalyticMapType :=
  ∀ {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}, (M → N) → Prop
def AnalyticMapValue := @IsAnalyticMap

def NashMapType :=
  ∀ {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}, (M → N) → Prop
def NashMapValue := @IsNashMap

def NashFunctionType := ∀ {n : ℕ} {M : Set (Euclidean n)}, (M → ℝ) → Prop
def NashFunctionValue := @IsNashFunction

def NashDiffeomorphismType :=
  ∀ {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}, (M ≃ N) → Prop
def NashDiffeomorphismValue := @IsNashDiffeomorphism

set_option linter.checkUnivs false in
def CompactPreimagesType :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y], (X → Y) → Prop
def CompactPreimagesValue := @HasCompactPreimages.{u, v}

end Specs.GEO13_Nash
