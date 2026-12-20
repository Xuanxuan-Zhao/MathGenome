import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LoopSets
import Mathlib.Algebra.Group.Subgroup.Lattice

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.HolonomyGroups

open _root_.Geo0702 (BasedPath)
open _root_.Geo0702.BundleData (BundleConnection IsMetricCompatible)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData
open Specs.Geo0702.Holonomy.LoopSets
open Specs.Geo0702.Core.TransportData (basedTransportValue)

universe u v w

variable {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- The carrier theorem identifies this algebraically generated subgroup with
the parallel transports of based loops. -/
def fullHolonomyGroupValue (C : BundleConnection B) (g : SmoothFiberMetric B)
    (hC : IsMetricCompatible C g.form) (p : M) :
    Subgroup (fiberOrthogonalGroupValue (g.form p)) :=
  Subgroup.closure (fullHolonomyValue C g hC p)

/-- The carrier theorem identifies this algebraically generated subgroup with
the parallel transports of based null-homotopic loops. -/
def restrictedHolonomyGroupValue (C : BundleConnection B) (g : SmoothFiberMetric B)
    (hC : IsMetricCompatible C g.form) (p : M) :
    Subgroup (fiberOrthogonalGroupValue (g.form p)) :=
  Subgroup.closure (restrictedHolonomyValue C g hC p)

abbrev FullHolonomyGroupType := type_of% (@fullHolonomyGroupValue)
abbrev RestrictedHolonomyGroupType := type_of% (@restrictedHolonomyGroupValue)

def FullHolonomyCarrier : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (C : BundleConnection B) (g : SmoothFiberMetric B) (hC : IsMetricCompatible C g.form)
    (p : M), (fullHolonomyGroupValue C g hC p : Set _) = fullHolonomyValue C g hC p

def RestrictedHolonomyCarrier : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (C : BundleConnection B) (g : SmoothFiberMetric B) (hC : IsMetricCompatible C g.form)
    (p : M), (restrictedHolonomyGroupValue C g hC p : Set _) = restrictedHolonomyValue C g hC p

def RestrictedHolonomyNormal : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (C : BundleConnection B) (g : SmoothFiberMetric B) (hC : IsMetricCompatible C g.form)
    (p : M),
    restrictedHolonomyGroupValue C g hC p ≤ fullHolonomyGroupValue C g hC p ∧
      ((restrictedHolonomyGroupValue C g hC p).subgroupOf
        (fullHolonomyGroupValue C g hC p)).Normal

/-- Conjugation by transport gives both equalities, expressed in the group of
linear automorphisms of the target fibre. The subgroups themselves lie in its
orthogonal group. -/
def HolonomyConjugate : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (C : BundleConnection B) (g : SmoothFiberMetric B) (hC : IsMetricCompatible C g.form)
    {a b : ℝ} {p q : M} (γ : BasedPath S a b p q),
    ∃ e : E p ≃ₗ[ℝ] E q,
      (∀ x, e x = basedTransportValue C γ x) ∧
      (∀ x y, g.form q (e x) (e y) = g.form p x y) ∧
      ((fun A : fiberOrthogonalGroupValue (g.form p) =>
        (e.symm.trans (A : E p ≃ₗ[ℝ] E p)).trans e) ''
          (fullHolonomyGroupValue C g hC p : Set _) =
        (fun A : fiberOrthogonalGroupValue (g.form q) => (A : E q ≃ₗ[ℝ] E q)) ''
          (fullHolonomyGroupValue C g hC q : Set _)) ∧
      ((fun A : fiberOrthogonalGroupValue (g.form p) =>
        (e.symm.trans (A : E p ≃ₗ[ℝ] E p)).trans e) ''
          (restrictedHolonomyGroupValue C g hC p : Set _) =
        (fun A : fiberOrthogonalGroupValue (g.form q) => (A : E q ≃ₗ[ℝ] E q)) ''
          (restrictedHolonomyGroupValue C g hC q : Set _))

end Specs.Geo0702.Holonomy.HolonomyGroups
