import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesBoundaryGeometry
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesProductCalculus

/-! The Stokes part of D04.05, in the source's base-first convention. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.FiberIntegralStokes

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BoundaryRegularLevelData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)

universe u

/-- Signed-degree operations use the same convention as the product theorem. -/
abbrev degreeZero := @Specs.Geo06.FiberStokesProductCalculus.signedZero
abbrev degreeAdd := @Specs.Geo06.FiberStokesProductCalculus.signedAdd
abbrev degreeSmul := @Specs.Geo06.FiberStokesProductCalculus.signedSmul
abbrev degreeDerivative := @Specs.Geo06.FiberStokesProductCalculus.signedDerivative

/-- The actual boundary restriction to the intrinsic boundary subtype. -/
abbrev boundaryMap := @Specs.Geo06.FiberStokesBoundaryGeometry.boundaryMap
abbrev fiberBoundaryPoint := @Specs.Geo06.FiberStokesBoundaryGeometry.fiberBoundaryPoint
abbrev IsInducedVerticalOrientation :=
  @Specs.Geo06.FiberStokesBoundaryGeometry.IsInducedVerticalOrientation

section Boundary

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

/-- The natural boundary with the restricted map and induced vertical orientation.
Surjectivity of the boundary restriction is unnecessary. -/
structure OrientedBoundary (o : VerticalOrientation V) (hr : 0 < m - n) where
  manifold : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)
  natural : IsNaturalBoundaryStructure S manifold
  smooth : IsSmoothMap manifold T (boundaryMap S p)
  submersion : IsFiberSubmersion manifold T (boundaryMap S p)
  vertical : VerticalTangentBundle manifold T (boundaryMap S p) smooth
  orientation : VerticalOrientation vertical
  induced : IsInducedVerticalOrientation o natural orientation hr

end Boundary

private theorem d_degree (k r : ℕ) :
    ((k + 1 : ℕ) : ℤ) - (r : ℤ) = (k : ℤ) - (r : ℤ) + 1 := by omega

private theorem boundary_degree {m n : ℕ} (hr : 0 < m - n) (k : ℕ) :
    (k : ℤ) - ((m - 1 - n : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) - ((m - n : ℕ) : ℤ) := by
  omega

/-- The actual boundary restriction is a proper smooth submersion with
boundaryless source, including when that source is empty. -/
def boundary_fiber_submersionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B},
    IsSmoothMap S T p → IsFiberSubmersion S T p →
    ∃ D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S),
      IsNaturalBoundaryStructure S D ∧ IsSmoothMap D T (boundaryMap S p) ∧
      IsFiberSubmersion D T (boundaryMap S p)

/-- Stokes in positive vertical rank. The boundary integral uses the same
pointwise operator on the actual boundary restriction. All inputs are smooth,
with no compact-support hypothesis. -/
def fiber_stokesType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V), IsFiberSubmersion S T p → Function.Surjective p →
    ∀ hr : 0 < m - n, ∃ D : OrientedBoundary o hr,
      ∀ {k : ℕ} (ω : Field S k), IsRegularField V.source ⊤ k ω →
        fiberIntegral o (exteriorDerivativeValue V.source k ω) =
          degreeAdd
            ((d_degree k (m - n)).symm ▸ degreeDerivative V.target (fiberIntegral o ω))
            (degreeSmul ((-1 : ℝ) ^ (((k : ℤ) - ((m - n : ℕ) : ℤ) + 1).toNat))
              (boundary_degree hr k ▸
                fiberIntegral D.orientation (smoothPullbackValue D.manifold S Subtype.val D.natural.1 ω)))

/-- Below degree r-1 the three terms individually lie in zero spaces. -/
def fiber_stokes_below_rankType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V) {hr : 0 < m - n} (D : OrientedBoundary o hr)
    {k : ℕ} (ω : Field S k), k + 1 < m - n →
    fiberIntegral o (exteriorDerivativeValue V.source k ω) = degreeZero T _ ∧
    degreeDerivative V.target (fiberIntegral o ω) = degreeZero T _ ∧
    fiberIntegral D.orientation (smoothPullbackValue D.manifold S Subtype.val D.natural.1 ω) =
      degreeZero T _

/-- In vertical rank zero the boundary is empty. -/
def rank_zero_boundary_emptyType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B},
    IsSmoothMap S T p → IsFiberSubmersion S T p → m - n = 0 → intrinsicBoundary S = ∅

/-- In rank zero the integral is a signed sum and commutes with d. -/
def fiber_stokes_rank_zeroType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V), IsFiberSubmersion S T p → Function.Surjective p →
    m - n = 0 → ∀ {k : ℕ} (ω : Field S k), IsRegularField V.source ⊤ k ω →
      fiberIntegral o (exteriorDerivativeValue V.source k ω) =
        (d_degree k (m - n)).symm ▸ degreeDerivative V.target (fiberIntegral o ω)

end Specs.Geo06.FiberIntegralStokes
