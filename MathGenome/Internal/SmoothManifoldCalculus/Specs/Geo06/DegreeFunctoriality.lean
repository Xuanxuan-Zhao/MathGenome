import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ProperMapDegree

/-! Identity, composition, and the closed-manifold formula in C06.10. -/

set_option autoImplicit false

namespace Specs.Geo06.DegreeFunctoriality

open Set
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.ExteriorDerivativeData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.LocalIntegrationData _root_.SmoothManifolds.MapClassData
open ProperMapDegree (degreeValue)

universe u

/-- The identity uses the same orientation on source and target. -/
def degree_idType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {N : Type u} [TopologicalSpace N] [ConnectedSpace N]
    (T : SmoothManifold n a N) (hT : intrinsicBoundary T = ∅) (q : Orientation T),
    ∃ (hid : IsSmoothMap T T id) (hproper : IsProper (id : N → N)),
      degreeValue hT hT q q id hid hproper = 1

/-- The orientation on the intermediate manifold is shared by the two maps. -/
def degree_compType : Prop :=
  ∀ {n : ℕ} {a b c : ModelKind} {M N P : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [ConnectedSpace N] [ConnectedSpace P]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N) (U : SmoothManifold n c P)
    (hS : intrinsicBoundary S = ∅) (hT : intrinsicBoundary T = ∅)
    (hU : intrinsicBoundary U = ∅)
    (o : Orientation S) (q : Orientation T) (r : Orientation U)
    (f : M → N) (g : N → P) (hf : IsSmoothMap S T f) (hg : IsSmoothMap T U g),
    ∀ (hpf : IsProper f) (hpg : IsProper g),
      ∃ (hgf : IsSmoothMap S U (g ∘ f)) (hpgf : IsProper (g ∘ f)),
        degreeValue hS hU o r (g ∘ f) hgf hpgf =
          degreeValue hT hU q r g hg hpg * degreeValue hS hT o q f hf hpf

/-- On closed connected manifolds, every smooth map is proper and the formula
applies to each smooth top form, given as a field without a support assumption. -/
def degree_integral_closedType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [CompactSpace M] [CompactSpace N]
    [ConnectedSpace M] [ConnectedSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (hS : intrinsicBoundary S = ∅) (hT : intrinsicBoundary T = ∅)
    (o : Orientation S) (q : Orientation T) (f : M → N) (hf : IsSmoothMap S T f),
    ∃ hpf : IsProper f,
      ∀ (A : CotangentBundle T) (η : Field T n), IsRegularField A ⊤ n η →
        ∃ (ηc : CompactTopForm T) (ξc : CompactTopForm S),
          ηc.field = η ∧ ξc.field = FormPullback.smoothPullbackValue S T f hf η ∧
          OrientedIntegration.integralValue o ξc =
            (degreeValue hS hT o q f hf hpf : ℝ) * OrientedIntegration.integralValue q ηc

end Specs.Geo06.DegreeFunctoriality
