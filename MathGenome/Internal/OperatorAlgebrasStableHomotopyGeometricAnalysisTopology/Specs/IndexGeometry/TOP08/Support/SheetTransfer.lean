import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.IntersectionSheets
noncomputable section
namespace IndexGeometry.TOP08.IntersectionSheets
open GEO12 IndexGeometry.TOP08.Geometry JointTopology.Homotopy.HCover.Spec IntersectionSpec
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open JointTopology
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {M : Space} {p q : ℕ}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {b : M}
open DiskSpec hiding E
variable {k : ℕ}
open scoped TensorProduct
open P202Specs.ShuffleModel P202Specs.CupProduct LocalSpec.Singular

def slant (h : p+q=k) (τ : Cn (X × Y) k →ₗ[ℤ] ℤ) (c : Cn X p) :
    Cn Y q →ₗ[ℤ] ℤ :=
  τ.comp ((castChains ℤ h).comp ((shuffleComponent ℤ (TopCat.of X) (TopCat.of Y) p q).comp
    (TensorProduct.mk ℤ _ _ c)))
def backEval (ψ : Cn Y q →ₗ[ℤ] ℤ) :
    Cn Y p ⊗[ℤ] Cn Y q →ₗ[ℤ] Cn Y p :=
  (TensorProduct.rid ℤ _).toLinearMap.comp (TensorProduct.map LinearMap.id ψ)
def transfer (h : p+q=k) (τ : Cn (X × Y) k →ₗ[ℤ] ℤ) (v : Cn Y k) (c : Cn X p) :
    Cn Y p :=
  (-1 : ℤ)^q • backEval (slant h τ c) (awPart (TopCat.of Y) h v)

end IndexGeometry.TOP08.IntersectionSheets

namespace IndexGeometry.TOP08.SheetTransferSpec
open GEO12 Geometry JointTopology.Homotopy.HCover.Spec IntersectionSpec IntersectionSheets
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation P202Specs.SingularChains
open JointTopology.DiskSpec
open scoped Topology

def compare : Prop :=
  ∀ (M : Space) [ConnectedSpace M] (b : M) [T2Space (Total b)]
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (f : C(X,Total b)), Set.range f ⊆ interiorLift b →
  ∀ K : Set (Total b), IsCompact K → K ⊆ interiorLift b →
  ∀ v : Cn (Total b) M.dim, (∃ u, Represents ℤ (supportedPair (Total b) K) v u) →
  ∀ τ : Cn (X × Total b) M.dim →ₗ[ℤ] ℤ,
    (∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Total b)) M.dim z) = 0) →
    (∀ z, τ (((chainMap ℤ ℤ
      (supportedPair (X × Total b) {w | f w.1 = w.2}).inclusion).f M.dim).hom z) = 0) →
    (∀ x : X, f x ∈ K → ∀ᶠ z in 𝓝 x,
      (-1 : ℤ)^M.dim • τ (imageChain
        (⟨fun y => (z,y), continuous_const.prodMk continuous_id⟩ : C(Total b,X × Total b)) v) = 1) →
  ∀ (p q : ℕ) (h : p+q=M.dim) (c : Cn X p), cycle c →
    Same ℤ (supportedPair (Total b) K) (transfer h τ v c) (imageChain f c)

end IndexGeometry.TOP08.SheetTransferSpec
