import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothClassify
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDeRham
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Homology

noncomputable section
namespace JointTopology.Bundles.CycleTest
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames Grass SmoothFrames SmoothGrass
open SmoothClassify Specs.Geo0702.Core.Principal Geo0702.Cohomology.Spec
open P202Specs.SmoothSingularComparison Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open CategoryTheory

abbrev Coh (X : Type) [TopologicalSpace X] (q : ℕ) := Absolute ℝ (TopCat.of X) (q : ℤ)

def inc {X : Type} [TopologicalSpace X] (U : Set X) : TopCat.of U ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def compactType : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (q : ℕ) (x y : Coh X q),
    (∀ C : Set X, IsCompact C → ∃ U : Set X, IsOpen U ∧ C ⊆ U ∧
      pullback ℝ (inc U) q x = pullback ℝ (inc U) q y) → x = y

/-- Only the naturality equations for the actual local bundle isometries are needed. -/
def ordinaryType (K : Type) [RCLike K] : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
    {V : VBundle K X} (A : Lift S V) (m : V.Metric), Regular A (some m) →
    ∀ (q B : ℕ) (x y : Coh X q)
      (a b : ∀ N ≥ B, Geometry K N V.rank → Coh (Plane K V.rank ↑N) q),
    (∀ N h D, a N h D = b N h D) →
    (∀ N h D (U : Set X) (ho : IsOpen U) (E : Embedding A m U N) f
      (c : Classified ho E D f),
      pullback ℝ (inc U) q x = pullback ℝ (underlyingMap _ _ f c.1) q (a N h D) ∧
      pullback ℝ (inc U) q y = pullback ℝ (underlyingMap _ _ f c.1) q (b N h D)) → x = y

def realType := ordinaryType ℝ
def complexType := ordinaryType ℂ

/-- The second factor is a singleton in positive rank and records both
choices of orientation of the zero bundle in rank zero. -/
abbrev Signed (r N : ℕ) := Oriented r ↑N × (PLift (r = 0) → Bool)

def orientedType : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
    {V : VBundle ℝ X} (A : Lift S V) (m : V.Metric), Regular A (some m) →
    ∀ (o : Orientation A m) (q B : ℕ) (x y : Coh X q)
      (a b : ∀ N ≥ B, ∀ D : Geometry ℝ N V.rank, OrientedGeometry D → Coh (Signed V.rank N) q),
    (∀ N h D R, a N h D R = b N h D R) →
    (∀ N h D (U : Set X) (ho : IsOpen U) (E : Embedding A m U N) f,
      Classified ho E D f →
      ∀ (R : OrientedGeometry D) (g : U → Oriented V.rank ↑N)
        (hg : IsSmooth (openManifold S U ho) R.model g), (∀ z, forget (g z) = f z) →
      (∀ z, ∃ (u : Std ℝ V.rank ≃ₗ[ℝ] V.E z.val) (v : Stiefel ℝ V.rank ↑N),
        o.positive z.val u ∧ orientedSpan v = g z ∧ ∀ w, v.eval w = E.L z.val (u w)) →
      let j : TopCat.of U ⟶ TopCat.of (Signed V.rank N) :=
        TopCat.ofHom ⟨fun z => (g z, fun e : PLift (V.rank = 0) => o.sign e.down z.val),
          (continuous_iff_continuousAt.mpr fun z => (hg z).1).prodMk
            (continuous_pi fun e : PLift (V.rank = 0) => (o.continuous e.down).comp continuous_subtype_val)⟩
      pullback ℝ (inc U) q x = pullback ℝ j q (a N h D R) ∧
      pullback ℝ (inc U) q y = pullback ℝ j q (b N h D R)) → x = y

/-- Connection independence allows the two restrictions to be computed
using different connections. Transfer that equality to the test above. -/
def transferType : Prop :=
  ∀ {n d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Manifold n .euclidean X) (T : Manifold d .euclidean Y)
    (U : Set X) (ho : IsOpen U) (f : U → Y) (hf : IsSmooth (openManifold S U ho) T f)
    (q : ℕ) (x : deRhamValue S q) (a : deRhamValue T q)
    (hi : IsSmooth (openManifold S U ho) S Subtype.val),
    deRhamPullbackValue Subtype.val hi q x = deRhamPullbackValue f hf q a →
    pullback ℝ (inc U) q (comparisonValue S q x) =
      pullback ℝ (underlyingMap _ _ f hf) q (comparisonValue T q a)

end JointTopology.Bundles.CycleTest
