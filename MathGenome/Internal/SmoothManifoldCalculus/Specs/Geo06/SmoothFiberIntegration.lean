import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberIntegral

/-! Smooth, base-first integration along the fibers in D04.05. The upstream
signed-degree operation makes degrees below the vertical rank trivial. -/

set_option autoImplicit false

namespace Specs.Geo06.SmoothFiberIntegration

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.FormPullback (smoothPullbackValue)

universe u
/-- The intrinsic pointwise integral is smooth. This formulation also
covers a non-surjective map and gives smoothness across its complement. -/
def fiber_integral_smoothType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V), IsFiberSubmersion S T p →
    ∀ {l : ℕ} (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
      ∀ C : CotangentBundle T, IsRegularField C ⊤ l (fiberIntegralInDegree o ω)

def fiber_integral_addType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V), IsFiberSubmersion S T p →
    ∀ {l : ℕ} (ω η : Field S (l + (m - n))),
      IsRegularField V.source ⊤ (l + (m - n)) ω → IsRegularField V.source ⊤ (l + (m - n)) η →
      fiberIntegralInDegree o (ω + η) = fiberIntegralInDegree o ω + fiberIntegralInDegree o η

def fiber_integral_smulType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V), IsFiberSubmersion S T p →
    ∀ {l : ℕ} (t : ℝ) (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
      fiberIntegralInDegree o (t • ω) = t • fiberIntegralInDegree o ω

def fiber_integral_supportType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V), IsFiberSubmersion S T p →
    ∀ {l : ℕ} (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
      IsClosed (p '' sectionSupport ω) ∧
      sectionSupport (fiberIntegralInDegree o ω) ⊆ p '' sectionSupport ω ∧
      (IsCompact (sectionSupport ω) → IsCompact (sectionSupport (fiberIntegralInDegree o ω)))

/-- Projection formula for a form of degree at least the fiber rank, in
base-first order. Both sides have degree j + l. -/
def fiber_integral_projectionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V), IsFiberSubmersion S T p →
    ∀ {j l : ℕ} (β : Field T j) (ω : Field S (l + (m - n))),
      IsRegularField V.target ⊤ j β → IsRegularField V.source ⊤ (l + (m - n)) ω →
      fiberIntegralInDegree o
          ((Nat.add_assoc j l (m - n)).symm ▸ fieldWedge (smoothPullbackValue S T p hp β) ω) =
        fieldWedge β (fiberIntegralInDegree o ω)

/-- Projection formula when the input degree is below rank but the total
degree is at least rank. If the total degree is below rank, both terms
already belong to the trivial negative-degree space. -/
def fiber_integral_projection_below_rankType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V), IsFiberSubmersion S T p →
    ∀ {j k l : ℕ} (β : Field T j) (ω : Field S k),
      IsRegularField V.target ⊤ j β → IsRegularField V.source ⊤ k ω →
      k < (m - n) → ∀ h : j + k = l + (m - n),
        fiberIntegralInDegree o (h ▸ fieldWedge (smoothPullbackValue S T p hp β) ω) = 0

def fiber_submersion_range_clopenType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B},
    IsSmoothMap S T p → IsFiberSubmersion S T p →
    IsOpen (Set.range p) ∧ IsClosed (Set.range p)

/-- The global smooth field is the extension by zero of its values on
the image. This includes the empty source. -/
def fiber_integral_zero_off_rangeType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V), IsFiberSubmersion S T p →
    ∀ {l : ℕ} (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
      ∀ y ∉ Set.range p, fiberIntegralInDegree o ω y = 0

end Specs.Geo06.SmoothFiberIntegration
