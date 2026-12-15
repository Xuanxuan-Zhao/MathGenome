import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HImageRay
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSequenceSurjection

/-! The set-level boundary map of D01.05 and its basepoint compatibility. -/

namespace Geo05.BoundaryMapSpec

open Metric Set
open SegmentSpec (GeodesicRay)
open HSlimSpec (Hyperbolic)
open RayClassSpec (RayBoundary rayClass)
open Specs.Geo05 (IsQuasiIsometricEmbedding)

universe u v

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- The canonical change of origin preserves the ray's class at finite Hausdorff distance. -/
def IsRayRebase {o o' : X} (e : RayBoundary o ≃ RayBoundary o') : Prop :=
  ∀ (a : GeodesicRay o) (b : GeodesicRay o'),
    e (rayClass a) = rayClass b ↔ hausdorffEDist (range a.val) (range b.val) < ⊤

/-- The image boundary class is represented precisely by rays asymptotic to the image. -/
def IsBoundaryMap {o : X} {p : Y} (f : X → Y) (F : RayBoundary o → RayBoundary p) : Prop :=
  ∀ (a : GeodesicRay o) (b : GeodesicRay p),
    F (rayClass a) = rayClass b ↔
      hausdorffEDist (range (f ∘ a.val)) (range b.val) < ⊤

def hausdorffEDist_image_lt_top_iff : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {f : X → Y}, IsQuasiIsometricEmbedding f → ∀ s t : Set X,
      hausdorffEDist (f '' s) (f '' t) < ⊤ ↔ hausdorffEDist s t < ⊤

def rayBoundary_rebase : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X], Hyperbolic X → ∀ o o' : X,
    ∃! e : RayBoundary o ≃ RayBoundary o', IsRayRebase e

def boundaryMap_existsUnique : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y],
    Hyperbolic X → Hyperbolic Y → ∀ {f : X → Y}, IsQuasiIsometricEmbedding f →
    ∀ (o : X) (p : Y), ∃! F : RayBoundary o → RayBoundary p, IsBoundaryMap f F

def boundaryMap_injective : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {f : X → Y},
    IsQuasiIsometricEmbedding f → ∀ {o : X} {p : Y} {F : RayBoundary o → RayBoundary p},
    IsBoundaryMap f F → Function.Injective F

def boundaryMap_rebase : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {f : X → Y}
    {o o' : X} {p p' : Y} {F : RayBoundary o → RayBoundary p}
    {F' : RayBoundary o' → RayBoundary p'} {e : RayBoundary o ≃ RayBoundary o'}
    {e' : RayBoundary p ≃ RayBoundary p'},
    IsQuasiIsometricEmbedding f → IsBoundaryMap f F → IsBoundaryMap f F' →
    IsRayRebase e → IsRayRebase e' →
    e' ∘ F = F' ∘ e

end Geo05.BoundaryMapSpec
