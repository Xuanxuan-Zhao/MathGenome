import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LocalProduct
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.UniversalCover
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.TransportData

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.TransverseTransport

open Set
open _root_.Geo0702 (BasedPath)
open _root_.Geo0702.BundleData (SmoothSubbundle IsParallelSubbundle)
open _root_.Geo0701.Specs.UniversalDeck (Total projection)
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.CoveringData _root_.SmoothManifolds.ModelData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open Specs.Geo0702.Holonomy.LocalProduct (IsOrthogonalSplitting)
open Specs.Geo0702.Core.TransportData (basedTransportValue)
open P202Specs.Topology (SubgroupCover)

universe u

variable {n k l : ℕ} {M : Type u} {N : Type u} [TopologicalSpace M]
  [TopologicalSpace N] {S : SmoothManifold n .euclidean M}
  {T : SmoothManifold k .euclidean N}

/-- The actual ambient image with the same compact interval parameter. -/
def IsImagePath (i : N → M) {a b : ℝ} {x y : N}
    (α : BasedPath T a b x y) (γ : BasedPath S a b (i x) (i y)) : Prop :=
  ∀ t : Icc a b, γ.val t = i (α.val t)

/-- Transport on the second distribution descends on the intrinsic first leaf.
The leaf can be presented by its smooth inclusion, with the intrinsic topology
on the source and the first distribution as the tangent image. -/
def HomotopyTransport : Prop :=
  ∀ {n k l : ℕ} {M : Type u} {N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold k .euclidean N}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l),
    IsLeviCivita g C → IsOrthogonalSplitting g E F →
    IsParallelSubbundle C E → IsParallelSubbundle C F →
    ∀ (i : N → M) (hi : IsSmoothMap T S i),
    (∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q)) →
    ∀ (x y : N), ∃ P : Path.Homotopic.Quotient x y → (F.fiber (i x) ≃ₗ[ℝ] F.fiber (i y)),
      ∀ {a b : ℝ} (α : BasedPath T a b x y),
        (∃ γ : BasedPath S a b (i x) (i y), IsImagePath i α γ) ∧
        ∀ (γ : BasedPath S a b (i x) (i y)), IsImagePath i α γ →
          ∀ w : F.fiber (i x),
            ((P (.mk α.toPath) w : F.fiber (i y)) : _) = basedTransportValue C γ w.val

/-- Local bundle-frame form of joint smoothness. The cover-to-base map is
smooth and, in a smooth local frame for the second subbundle, the output
coordinates are given by a fixed linear isomorphism of the initial fiber.
In particular the coordinate map in the two variables is smooth. -/
def HasLocalSmoothTransportFrames (F : SmoothSubbundle (tangentBundle S) l)
    (i : N → M) {x : N} (V : SmoothManifold k .euclidean (Total x))
    (P : (z : Total x) → F.fiber (i x) ≃ₗ[ℝ] F.fiber (i (projection x z))) : Prop :=
  IsSmoothMap V S (i ∘ projection x) ∧
  ∀ z₀ : Total x, ∃ (O : Set (Total x)) (_hO : IsOpen O)
    (U : Set M) (hU : IsOpen U) (hmap : MapsTo (i ∘ projection x) O U),
    z₀ ∈ O ∧
    ∃ (s : Fin l → LocalSection (tangentBundle S) U hU)
      (A : F.fiber (i x) ≃ₗ[ℝ] (Fin l → ℝ)),
      (∀ q : U, LinearIndependent ℝ (fun j => (s j).val q) ∧
        Submodule.span ℝ (range (fun j => (s j).val q)) = F.fiber q.val) ∧
      ∀ (z : O) (w : F.fiber (i x)),
        ((P z.val w : F.fiber (i (projection x z.val))) : _) =
          ∑ j : Fin l, A w j • (s j).val ⟨i (projection x z.val), hmap z.property⟩

/-- The transport family is defined on the pointed cover in its smooth
covering structure and evaluates to parallel transport on every representative. -/
def SmoothCoverTransport : Prop :=
  ∀ {n k l : ℕ} {M : Type u} {N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold k .euclidean N}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l),
    IsLeviCivita g C → IsOrthogonalSplitting g E F →
    IsParallelSubbundle C E → IsParallelSubbundle C F →
    ∀ (i : N → M) (hi : IsSmoothMap T S i),
    (∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q)) →
    ∀ (x : N) (V : SmoothManifold k .euclidean (Total x)),
      IsSmoothCovering V T (projection x) →
      ∃ P : (z : Total x) → F.fiber (i x) ≃ₗ[ℝ] F.fiber (i (projection x z)),
        HasLocalSmoothTransportFrames F i V P ∧
        ∀ {y : N} {a b : ℝ} (α : BasedPath T a b x y)
          (γ : BasedPath S a b (i x) (i y)), IsImagePath i α γ →
          ∀ w : F.fiber (i x),
            (P (SubgroupCover.mk ⊥ α.toPath) w).val =
              basedTransportValue C γ w.val

end Specs.Geo0702.Holonomy.TransverseTransport
