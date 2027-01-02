import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Manifolds
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleGluing
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

noncomputable section
open scoped Manifold ContDiff Topology
open SmoothManifolds Filter Set
namespace IndexGeometry.GEO12.Atlas
variable (M N : Manifold)

abbrev chartsOf := atlas (ModelData.ModelSpace M.dim M.kind) M
abbrev chart (x : M) := chartAt (ModelData.ModelSpace M.dim M.kind) x
abbrev coords (x : M) := coordinateDerivationEquiv M.presentation x (chart M x)
  (M.compatible (chart_mem_atlas _ x)) (mem_chart_source _ x)

def tangentEquiv (x : M) : Tangent M x ≃ₗ[ℝ] TangentData.TangentSpace M.presentation x :=
  (tangentSpaceCastModel M.model x).toLinearEquiv.trans (coords M x).symm

def ambientScalar (U : Set M) (f : M → ℝ) :=
  ∀ x ∈ U, PartitionData.ScalarContDiffAt ⊤ M.presentation.smoothStructure.val f x

/-- A fiber identification in which the two blocks of real coordinates are
the real and imaginary parts of the given complex frame. -/
structure RealForm (E : SmoothBundle M ℂ) where
  B : SmoothBundle M ℝ
  indices : (Fin E.rank ⊕ Fin E.rank) ≃ Fin B.rank
  e : ∀ x, RestrictScalars ℝ ℂ (E.fiber x) ≃ₗ[ℝ] B.fiber x
  patch : B.patch = E.patch
  re : ∀ a x v i, B.coord a x (e x v) (indices (.inl i)) = (E.coord a x v i).re
  im : ∀ a x v i, B.coord a x (e x v) (indices (.inr i)) = (E.coord a x v i).im

variable {M N} {E : SmoothBundle M ℂ}
def RealForm.J (R : RealForm M E) (x : M) : Module.End ℝ (R.B.fiber x) :=
  (R.e x).conj (RestrictScalars.lsmul ℝ ℂ (E.fiber x) Complex.I)

def RealForm.transport (R : RealForm M E) (s : ∀ x, E.fiber x) :=
  fun x => R.e x (s x)
end IndexGeometry.GEO12.Atlas

namespace Specs.IndexGeometry.GEO12.Atlas
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Atlas

def maximal : Prop := ∀ M : Manifold,
  maximalExtension ⊤ (chartsOf M) = M.presentation.smoothStructure.val

def maps : Prop := ∀ (M N : Manifold) (f : M → N),
  Smooth M N f ↔ IsSmoothMap M.presentation N.presentation f

def differentialComparison : Prop :=
  ∀ (M N : Manifold) (f : M → N) (h : IsSmoothMap M.presentation N.presentation f)
    (x : M) (v : Tangent M x),
    tangentEquiv N (f x) (mfderiv M.model N.model f x v) =
      differential M.presentation N.presentation f h x (tangentEquiv M x v)

def scalars : Prop := ∀ (M : Manifold) (U : Set M), IsOpen U → ∀ f : M → ℝ,
  ScalarOn M U f ↔ ambientScalar M U f

def sections : Prop := ∀ (M : Manifold) (B : SmoothBundle M ℝ) (U : Set M), IsOpen U →
  ∀ s, B.SectionOn U s ↔ ∀ a i, ambientScalar M (U ∩ B.patch a)
    (fun x => B.coord a x (s x) i)

def realForms : Prop := ∀ (M : Manifold) (E : SmoothBundle M ℂ), Nonempty (RealForm M E)

def realSections : Prop := ∀ (M : Manifold) (E : SmoothBundle M ℂ) (R : RealForm M E),
  (∀ U s, E.SectionOn U s ↔ R.B.SectionOn U (R.transport s)) ∧
  (∀ x v, R.J x (R.J x v) = -v) ∧
  ∀ U s, R.B.SectionOn U s → R.B.SectionOn U (fun x => R.J x (s x))

def metrics : Prop := ∀ (M : Manifold) (E : SmoothBundle M ℂ) (R : RealForm M E)
  (h : E.Metric), ∃ g : R.B.Metric, ∀ x v w,
    h.h x v w = (g.h x (R.e x v) (R.e x w) : ℂ) +
      Complex.I * g.h x (R.e x v) (R.J x (R.e x w))

def connections : Prop := ∀ (M : Manifold) (E : SmoothBundle M ℂ) (R : RealForm M E)
  (D : E.Connection), ∃ A : R.B.Connection, ∀ s x v,
    A.D (R.transport s) x v = R.e x (D.D s x v)

def pullbacks : Prop := ∀ (M N : Manifold) (E : SmoothBundle M ℂ) (R : RealForm M E)
  (f : N → M) (hf : Smooth N M f), ∃ S : RealForm N (E.pullback f hf),
    S.B = R.B.pullback f hf ∧ ∀ x v,
      HEq (S.e x v) (R.e (f x) v)
end Specs.IndexGeometry.GEO12.Atlas

namespace Specs.IndexGeometry.GEO12.Atlas
open _root_.IndexGeometry.GEO12

/-- A GEO-07 real bundle with the prescribed coordinates in every original
frame, including on overlaps. Apply to the real form for complex bundles. -/
def realization : Prop := ∀ (M : Manifold) (B : SmoothBundle M ℝ),
  ∃ (V : M → Type) (_grp : ∀ x, AddCommGroup (V x)) (_mod : ∀ x, Module ℝ (V x))
    (_top : TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean B.rank) V))
    (G : BundleData.SmoothVectorBundle M.presentation B.rank M V)
    (e : ∀ x, B.fiber x ≃ₗ[ℝ] V x),
    G.baseSet = B.patch ∧ ∀ a x, x ∈ B.patch a → ∀ v,
      (G.trivialization a ⟨x, e x v⟩).2 = B.coord a x v
end Specs.IndexGeometry.GEO12.Atlas
