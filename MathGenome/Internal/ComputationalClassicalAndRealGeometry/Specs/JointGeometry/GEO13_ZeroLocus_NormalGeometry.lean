import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ZeroLocus

noncomputable section

namespace JointGeometry.ZeroLocus_NormalGeometry.Specs

open CategoryTheory
open JointGeometry.Smooth (Manifold IsSmoothMap boundary)
open JointGeometry.ZeroLocus.Specs (graph zeros zeroPair sectionPairMap IsTransverse)
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.BundleData (SmoothVectorBundle)
open Geo0702.ThomData.Spec (RealBundleAtlas ofSmoothBundle liftedSimplex fiberSimplex)
open Bundle (TotalSpace)
open P202Specs.ComplexProjectiveRing (positiveSimplexCoordinates)

universe u v

def isClosed_zerosType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (_A : RealBundleAtlas r ι E) (s : ∀ p, E p)
    (_hs : Continuous (graph (r := r) s)), IsClosed (zeros s)

/-- The actual local section coordinate admits a slice through the given zero
in every bundle trivialization defined there. -/
def sectionNormalSliceType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {n : ℕ} {a : ModelKind} {S : Manifold n a M}
    (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (_hs : IsSmoothMap S B.totalManifold (graph s))
    (_ht : IsTransverse B s) (_hS : boundary S = ∅)
    (p : zeros s) (i : ι) (_hi : p.val ∈ B.baseSet i),
    ∃ V : Set (Euclidean r), IsOpen V ∧ ∃ hV : (0 : Euclidean r) ∈ V,
      ∃ g : C(V, M), g ⟨0, hV⟩ = p.val ∧
        ∀ v : V, g v ∈ B.baseSet i ∧ ((B.trivialization i) (graph s (g v))).2 = v.val

/-- The section image of a relative normal simplex is homotopic as a map of
pairs to the affine Thom simplex of the actual bundle fiber. -/
def normalSimplexHomotopyType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {n : ℕ} {a : ModelKind} {S : Manifold n a M}
    (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s))
    (_ht : IsTransverse B s) (_hS : boundary S = ∅) (p : zeros s)
    (U : Set M) (_hU : IsOpen U) (_hpU : p.val ∈ U),
    let A := ofSmoothBundle B
    let hsc : Continuous (graph (r := r) s) := continuous_iff_continuousAt.mpr fun x => (hs x).1
    ∃ (b : Module.Basis (Fin r) ℝ (E p.val)) (d : liftedSimplex.{u} r ⟶ zeroPair s),
      (∀ x, d.map x ∈ U) ∧
      (∀ x, d.map x = p.val ↔ positiveSimplexCoordinates r x.down = 0) ∧
      Nonempty (P202Specs.PrismHomotopy.PairHomotopy
        (d ≫ sectionPairMap A s hsc) (fiberSimplex A p.val b))

end JointGeometry.ZeroLocus_NormalGeometry.Specs
