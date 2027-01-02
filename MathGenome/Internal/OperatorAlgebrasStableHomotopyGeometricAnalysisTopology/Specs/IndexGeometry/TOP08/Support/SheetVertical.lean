import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.IntersectionSheets
noncomputable section
namespace IndexGeometry.TOP08.IntersectionSheets
open GEO12 IndexGeometry.TOP08.Geometry JointTopology.Homotopy.HCover.Spec IntersectionSpec
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open JointTopology
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
abbrev coords (k : ℕ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)
variable {M : Space} {b : M} {X : Type} [TopologicalSpace X]
def graphSet (f : C(X,Total b)) := {w : X × Total b | f w.1 = w.2}
abbrev GraphGroup (f : C(X,Total b)) :=
  SupportedGroup ℤ (X × Total b) (graphSet f) M.dim

/-- Normalization in graph coordinates, with first coordinate minus second.
It is independent of the choice of cycles and their degrees. -/
def GraphOrientation (o : GEO12.Orientation M) (f : C(X,Total b))
    (θ : GraphGroup f →ₗ[ℤ] ℤ) : Prop :=
  ∀ x : X, ∃ W ∈ 𝓝 (x,f x),
    ∃ Q : LocalGroup ℤ (E M.dim) 0 M.dim →ₗ[ℤ] ℤ,
      (∀ u, LinearSignSpec.Oriented ℤ (coords M.dim) 1 u →
        Q u = chartSign o (down (f x))) ∧
      ∀ (B : Pair.{0}) (a : B ⟶ supportedPair (X × Total b) (graphSet f))
        (D : B ⟶ localPair (E M.dim) 0),
        (∀ v, a.map v ∈ W) →
        (∀ v, D.map v = extChartAt M.model (down (f x)) (down (f (a.map v).1)) -
          extChartAt M.model (down (f x)) (down (a.map v).2)) →
        ∀ w, θ ((relativeHomologyFunctor ℤ ℤ M.dim).map a w) =
          Q ((relativeHomologyFunctor ℤ ℤ M.dim).map D w)

end IndexGeometry.TOP08.IntersectionSheets

namespace IndexGeometry.TOP08.SheetVerticalSpec
open GEO12 Geometry JointTopology.Homotopy.HCover.Spec IntersectionSpec IntersectionSheets
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open P202Specs.SingularChains JointTopology
open scoped Topology

def degree : Prop :=
  ∀ (M : Space) [ConnectedSpace M] (b : M) [T2Space (Total b)]
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (f : C(X,Total b)), Set.range f ⊆ interiorLift b →
    ∀ K : Set (Total b), IsCompact K → K ⊆ interiorLift b →
    ∀ v : Cn (Total b) M.dim,
    (∃ u, DiskSpec.Represents ℤ (supportedPair (Total b) K) v u) →
    ∀ τ : Cn (X × Total b) M.dim →ₗ[ℤ] ℤ,
    (∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Total b)) M.dim z) = 0) →
    (∀ z, τ (((chainMap ℤ ℤ (supportedPair (X × Total b) (graphSet f)).inclusion).f M.dim).hom z) = 0) →
    ∀ o : GEO12.Orientation M, (∀ y ∈ K, localFund o v y) →
    ∀ θ : GraphGroup f →ₗ[ℤ] ℤ, GraphOrientation o f θ →
    (∀ a u, DiskSpec.Represents ℤ (supportedPair (X × Total b) (graphSet f)) a u → τ a = θ u) →
    ∀ x : X, f x ∈ K → ∀ᶠ z in 𝓝 x,
      (-1 : ℤ)^M.dim • τ (imageChain
        (⟨fun y => (z,y), continuous_const.prodMk continuous_id⟩ : C(Total b,X × Total b)) v) = 1

end IndexGeometry.TOP08.SheetVerticalSpec
