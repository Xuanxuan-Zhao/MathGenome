import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.TransportData
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Equiv.Basic

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.LoopSets

open _root_.Geo0702 (BasedLoop BasedPath)
open _root_.Geo0702.BundleData (BundleConnection IsMetricCompatible)
open _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.BundleData
open _root_.SmoothManifolds.BundleMetricData
open Specs.Geo0702.Core.TransportData (basedTransportValue)

universe u v w

variable {V : Type w} [AddCommGroup V] [Module ℝ V]

/-- The orthogonal group of a fibre, with the composition law on linear automorphisms. -/
def fiberOrthogonalGroupValue (g : LinearMap.BilinForm ℝ V) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {A | ∀ x y, g (A x) (A y) = g x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro A D hA hD x y
    exact (hA (D x) (D y)).trans (hD x y)
  inv_mem' := by
    intro A hA x y
    change g (A.symm x) (A.symm y) = g x y
    simpa only [LinearEquiv.apply_symm_apply] using (hA (A.symm x) (A.symm y)).symm

abbrev FiberOrthogonalGroupType := type_of% (@fiberOrthogonalGroupValue)

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

def fullHolonomyValue [ConnectedSpace M] (C : BundleConnection B) (g : SmoothFiberMetric B)
    (_hC : IsMetricCompatible C g.form) (p : M) :
    Set (fiberOrthogonalGroupValue (g.form p)) :=
  {A | ∃ (a b : ℝ) (γ : BasedLoop S a b p), ∀ x : E p,
    (A : E p ≃ₗ[ℝ] E p) x = basedTransportValue C γ x}

def restrictedHolonomyValue [ConnectedSpace M] (C : BundleConnection B) (g : SmoothFiberMetric B)
    (_hC : IsMetricCompatible C g.form) (p : M) :
    Set (fiberOrthogonalGroupValue (g.form p)) :=
  {A | ∃ (a b : ℝ) (γ : BasedLoop S a b p), BasedPath.NullHomotopic γ ∧
    ∀ x : E p, (A : E p ≃ₗ[ℝ] E p) x = basedTransportValue C γ x}

abbrev FullHolonomyType := type_of% (@fullHolonomyValue)
abbrev RestrictedHolonomyType := type_of% (@restrictedHolonomyValue)

end Specs.Geo0702.Holonomy.LoopSets
