import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Orientations.Boundary

/-! Orientation conventions of TOP-02-01, in the intrinsic tangent bundle
of MathGenome. The orientation is a ray field. SignedCharts gives its local
description with transition sign given by the determinant. -/
noncomputable section
namespace JointTopology.DetData
open SmoothManifolds ModelData AtlasData TangentData TangentBundleData OrientationData
  BoundaryOrientationData
open Filter Topology
open scoped SmoothManifolds.BoundaryConeData
set_option linter.unusedVariables false
universe u v w

abbrev SmoothOrientation {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M) : Type u :=
  OrientationData.Orientation S

def SmoothOrientationType := ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M), Type u
def SmoothOrientationValue : SmoothOrientationType := @SmoothOrientation

abbrev LocalSigns {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M) : Type u :=
  OrientationData.SignedCharts S

def LocalSignsType := ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M), Type u
def LocalSignsValue : LocalSignsType := @LocalSigns

/-- The inclusion differential transports the boundary generator after the outward vector. -/
abbrev IsBoundaryOrientation {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold (n+1) a M} {B : Manifold n .euclidean (boundary S)}
    (o : Orientation S) (b : Orientation B) : Prop :=
  IsNaturalBoundary S B ∧ IsInducedOrientation o b

def IsBoundaryOrientationType := ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold (n+1) a M} {B : Manifold n .euclidean (boundary S)}
    (o : Orientation S) (b : Orientation B), Prop
def IsBoundaryOrientationValue : IsBoundaryOrientationType := @IsBoundaryOrientation

/-- On a smooth product use the first projection block followed by the second. -/
abbrev IsOrderedProduct {m n : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N} {P : Manifold (m+n) k (M × N)}
    (o : Orientation S) (q : Orientation T) (r : Orientation P) : Prop :=
  (∀ p, ∃ E, OrientationProductData.IsProductDifferential S T P p E) ∧
    OrientationProductData.IsProductOrientation o q r

def IsOrderedProductType := ∀ {m n : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N} {P : Manifold (m+n) k (M × N)}
    (o : Orientation S) (q : Orientation T) (r : Orientation P), Prop
def IsOrderedProductValue : IsOrderedProductType := @IsOrderedProduct

/-- Exact sequence rule for inverse images. Take i to be the inclusion
differential and q the composite of the map differential and normal projection.
All linear splittings are tested. Degree zero uses the whole signed scalar. -/
abbrev NormalFirst {r k m : ℕ}
    {Z : Type u} [AddCommGroup Z] [Module ℝ Z]
    {X : Type v} [AddCommGroup X] [Module ℝ X]
    {Q : Type w} [AddCommGroup Q] [Module ℝ Q]
    (i : Z →ₗ[ℝ] X) (q : X →ₗ[ℝ] Q)
    (normal : Module.Ray ℝ (⋀[ℝ]^r Q))
    (tangent : Module.Ray ℝ (⋀[ℝ]^k Z))
    (ambient : Module.Ray ℝ (⋀[ℝ]^m X)) : Prop :=
  Function.Injective i ∧ LinearMap.range i = LinearMap.ker q ∧ Function.Surjective q ∧
    ∃ h : r + k = m, ∀ (lift : Q →ₗ[ℝ] X), q.comp lift = LinearMap.id →
      ∀ ξ η, IsPositive normal ξ → IsPositive tangent η →
        IsPositive ambient (castExterior h (exteriorPower.wedge ℝ X r k
          (exteriorPower.map r lift ξ) (exteriorPower.map k i η)))

def NormalFirstType := ∀ {r k m : ℕ}
    {Z : Type u} [AddCommGroup Z] [Module ℝ Z]
    {X : Type v} [AddCommGroup X] [Module ℝ X]
    {Q : Type w} [AddCommGroup Q] [Module ℝ Q]
    (i : Z →ₗ[ℝ] X) (q : X →ₗ[ℝ] Q)
    (normal : Module.Ray ℝ (⋀[ℝ]^r Q))
    (tangent : Module.Ray ℝ (⋀[ℝ]^k Z))
    (ambient : Module.Ray ℝ (⋀[ℝ]^m X)), Prop
def NormalFirstValue : NormalFirstType := @NormalFirst

abbrev IsInclusionDifferential {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (j : M → N)
    (D : ∀ x, TangentSpace S x →ₗ[ℝ] TangentSpace T (j x)) : Prop :=
  IsSmoothEmbedding S T j ∧ ∀ x, Function.Injective (D x) ∧
    ∀ (K : FiberCoordinates S) (L : FiberCoordinates T)
      c (hc : c ∈ S.smoothStructure.val) d (hd : d ∈ T.smoothStructure.val)
      (hx : x ∈ c.source) (hy : j x ∈ d.source) v,
      L.equiv d hd (j x) hy (D x v) =
        FiniteRegularityData.chartDerivative c d j x (K.equiv c hc x hx v)

def IsInclusionDifferentialType := ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (j : M → N)
    (D : ∀ x, TangentSpace S x →ₗ[ℝ] TangentSpace T (j x)), Prop
def IsInclusionDifferentialValue : IsInclusionDifferentialType := @IsInclusionDifferential

abbrev NormalFiber {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (j : M → N)
    (D : ∀ x, TangentSpace S x →ₗ[ℝ] TangentSpace T (j x)) (x : M) : Type v :=
  TangentSpace T (j x) ⧸ LinearMap.range (D x)

def NormalFiberType := ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (j : M → N)
    (D : ∀ x, TangentSpace S x →ₗ[ℝ] TangentSpace T (j x)) (x : M), Type v
def NormalFiberValue : NormalFiberType := @NormalFiber

/-- Local smooth positive generators obtained by projecting constant ambient
multivectors in a chart. A lift at the center stays nonzero on a neighborhood.
In codimension zero the constant multivector can have either sign. -/
abbrev Coorientation {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (j : M → N)
    (D : ∀ x, TangentSpace S x →ₗ[ℝ] TangentSpace T (j x)) : Type (max u v) :=
  {o : ∀ x, Module.Ray ℝ (⋀[ℝ]^(n-m) (NormalFiber S T j D x)) //
    IsInclusionDifferential S T j D ∧ ∀ x, ∃ (L : FiberCoordinates T)
      (d : ModelChart n b N) (hd : d ∈ T.smoothStructure.val)
      (ξ : ⋀[ℝ]^(n-m) (Euclidean n)), ∀ᶠ y in 𝓝 x, ∃ hy : j y ∈ d.source,
        IsPositive (o y) (exteriorPower.map (n-m)
          ((LinearMap.range (D y)).mkQ.comp
            (L.equiv d hd (j y) hy).symm.toLinearMap) ξ)}

def CoorientationType := ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (j : M → N)
    (D : ∀ x, TangentSpace S x →ₗ[ℝ] TangentSpace T (j x)), Type (max u v)
def CoorientationValue : CoorientationType := @Coorientation

abbrev IsInducedCoorientation {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (j : M → N)
    (D : ∀ x, TangentSpace S x →ₗ[ℝ] TangentSpace T (j x))
    (s : Orientation S) (t : Orientation T) (o : Coorientation S T j D) : Prop :=
  ∀ x, NormalFirst (D x) (LinearMap.range (D x)).mkQ (o.val x) (s.val x) (t.val (j x))

def IsInducedCoorientationType := ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (j : M → N)
    (D : ∀ x, TangentSpace S x →ₗ[ℝ] TangentSpace T (j x))
    (s : Orientation S) (t : Orientation T) (o : Coorientation S T j D), Prop
def IsInducedCoorientationValue : IsInducedCoorientationType := @IsInducedCoorientation

def signed_chartsType : Prop := Specs.SmoothManifolds.Orientations.Equivalences.signed_chartsType.{u}
def signed_orientationType : Prop := Specs.SmoothManifolds.Orientations.Equivalences.signed_orientationType.{u}
def transition_jacobianType : Prop := Specs.SmoothManifolds.Orientations.Equivalences.transition_jacobianType.{u}
def zero_dimensionType : Prop := Specs.SmoothManifolds.Orientations.Equivalences.zero_dimensionType.{u}

end JointTopology.DetData
