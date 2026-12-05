import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.BundleOperations

/-! The normal quotient in D02.01 and the common normal bundle used in D02.07. -/

set_option autoImplicit false

namespace Specs.Geo06.ImmersionNormalBundle

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.BundleOperationsData
open Specs.Geo06.ManifoldMapClasses (IsImmersionValue)

universe u

/-- The common normal-bundle data on the actual quotient of the pulled-back
ambient tangent fibers by the differential image. -/
def NormalBundleType :=
  ∀ {m n : ℕ} {a b : ModelKind} {P M : Type u}
    [TopologicalSpace P] [TopologicalSpace M],
    SmoothManifold m a P → SmoothManifold n b M → (P → M) → Type u

abbrev NormalBundleValue : NormalBundleType.{u} :=
  @_root_.SmoothManifolds.BundleOperationsData.NormalBundle.{u}

/-- A smooth immersion admits the normal quotient bundle with its smooth
canonical projection. The ordinary manifold models may be chosen independently. -/
def exists_normalType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {P M : Type u}
    [TopologicalSpace P] [TopologicalSpace M]
    (T : SmoothManifold m a P) (S : SmoothManifold n b M) (i : P → M),
    IsSmoothMap T S i →
    IsImmersionValue T.smoothStructure.val S.smoothStructure.val i →
    Nonempty (NormalBundleValue T S i)

end Specs.Geo06.ImmersionNormalBundle
