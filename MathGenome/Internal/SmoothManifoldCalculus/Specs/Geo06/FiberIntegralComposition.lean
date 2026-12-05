import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberIntegralBaseChange
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleOperations

/-! Composition of proper oriented submersions, GEO-06 D04.05. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open scoped TensorProduct

namespace Specs.Geo06.FiberIntegralComposition

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.MapClassData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ConstantRankData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.FiberIntegralBaseChange
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.CornerFiberProduct (fiberProduct)
open _root_.SmoothManifolds.OrientationData
open Bundle

universe u

section
variable {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
  {p : E → B} {q : B → C}
  {hp : IsSmoothMap S T p} {hq : IsSmoothMap T U q} {hqp : IsSmoothMap S U (q ∘ p)}

def composite_fiber_submersionType : Prop :=
  ∀ {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
    {p : E → B} {q : B → C},
    IsSmoothMap S T p → IsSmoothMap T U q →
    IsFiberSubmersion S T p → intrinsicBoundary U = ∅ →
    IsSubmersion T U q → IsProper q → Function.Surjective p → Function.Surjective q →
    IsSmoothMap S U (q ∘ p) ∧ IsFiberSubmersion S U (q ∘ p) ∧
      Function.Surjective (q ∘ p)

/-- The arrows act on the same kernel bundles whose orientations determine the
fiber integrals. The quotient is the pullback of the given bundle for q. -/
structure CompositeVerticalSequence
    (Vp : VerticalTangentBundle S T p hp) (Vq : VerticalTangentBundle T U q hq)
    (Vqp : VerticalTangentBundle S U (q ∘ p) hqp) where
  pullback : letI := Vq.space.topology
    PullbackBundle Vq.space.bundle S p
  inclusion : letI := Vp.space.topology; letI := Vqp.space.topology
    SmoothBundleMorphism Vp.space.bundle Vqp.space.bundle
  quotient : letI := Vq.space.topology; letI := pullback.space.topology; letI := Vqp.space.topology
    SmoothBundleMorphism Vqp.space.bundle pullback.space.bundle
  inclusion_eq : letI := Vp.space.topology; letI := Vqp.space.topology
    ∀ x v, (inclusion.linearMap x v).val = v.val
  quotient_eq : letI := Vq.space.topology; letI := pullback.space.topology; letI := Vqp.space.topology
    ∀ x v, (quotient.linearMap x v).val = differentialValue S T p hp x v.val
  exact : letI := Vq.space.topology; letI := pullback.space.topology
    letI := Vp.space.topology; letI := Vqp.space.topology
    ∀ x, Function.Injective (inclusion.linearMap x) ∧
      LinearMap.range (inclusion.linearMap x) = LinearMap.ker (quotient.linearMap x) ∧
      Function.Surjective (quotient.linearMap x)

def composite_vertical_sequenceType : Prop :=
  ∀ {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
    {p : E → B} {q : B → C}
    {hp : IsSmoothMap S T p} {hq : IsSmoothMap T U q} {hqp : IsSmoothMap S U (q ∘ p)}
    (Vp : VerticalTangentBundle S T p hp) (Vq : VerticalTangentBundle T U q hq)
    (Vqp : VerticalTangentBundle S U (q ∘ p) hqp),
    Nonempty (CompositeVerticalSequence Vp Vq Vqp)

/-- Lift every quotient vector, then wedge the kernel vectors after it.
The equation for all lifts specifies a single linear map on the tensor product. -/
def IsOrderedDeterminant {K L Q : Type u}
    [AddCommGroup K] [Module ℝ K] [AddCommGroup L] [Module ℝ L]
    [AddCommGroup Q] [Module ℝ Q] {r s : ℕ}
    (i : K →ₗ[ℝ] L) (proj : L →ₗ[ℝ] Q)
    (D : ((⋀[ℝ]^s Q) ⊗[ℝ] (⋀[ℝ]^r K)) ≃ₗ[ℝ] (⋀[ℝ]^(s + r) L)) : Prop :=
  ∀ (v : Fin s → Q) (w : Fin r → K) (lift : Fin s → L),
    (∀ j, proj (lift j) = v j) →
    D (exteriorPower.ιMulti ℝ s v ⊗ₜ[ℝ] exteriorPower.ιMulti ℝ r w) =
      exteriorPower.ιMulti ℝ (s + r) (Fin.append lift (fun j => i (w j)))

def ordered_determinantType : Prop :=
  ∀ {K L Q : Type u}
    [AddCommGroup K] [Module ℝ K] [AddCommGroup L] [Module ℝ L]
    [AddCommGroup Q] [Module ℝ Q] [Module.Finite ℝ K] [Module.Finite ℝ Q]
    {r s : ℕ} (i : K →ₗ[ℝ] L) (proj : L →ₗ[ℝ] Q),
    Module.finrank ℝ K = r → Module.finrank ℝ Q = s →
    Function.Injective i → LinearMap.range i = LinearMap.ker proj → Function.Surjective proj →
    ∃! D, IsOrderedDeterminant i proj (r := r) (s := s) D

/-- The smooth orientation on the actual composite vertical bundle is the
positive ray of the ordered determinant map, on full determinant generators.
In degree zero these generators are signed scalars in the zeroth exterior power. -/
def HasCompositeOrientation
    {Vp : VerticalTangentBundle S T p hp} {Vq : VerticalTangentBundle T U q hq}
    {Vqp : VerticalTangentBundle S U (q ∘ p) hqp}
    (A : CompositeVerticalSequence Vp Vq Vqp)
    (op : VerticalOrientation Vp) (oq : VerticalOrientation Vq)
    (oqp : VerticalOrientation Vqp) : Prop :=
  letI := Vp.space.topology
  letI := Vq.space.topology
  letI := Vqp.space.topology
  letI := A.pullback.space.topology
  ∀ x : E, ∃ (h : (n - d) + (m - n) = m - d)
    (D : ((⋀[ℝ]^(n - d) ↥(verticalSpace T U q hq (p x))) ⊗[ℝ]
      (⋀[ℝ]^(m - n) ↥(verticalSpace S T p hp x))) ≃ₗ[ℝ]
        (⋀[ℝ]^((n - d) + (m - n)) ↥(verticalSpace S U (q ∘ p) hqp x))),
    IsOrderedDeterminant (A.inclusion.linearMap x) (A.quotient.linearMap x) D ∧
    ∀ v w, IsPositive (oq.val (p x)) v → IsPositive (op.val x) w →
      IsPositive (oqp.val x) (cast (congrArg
        (fun j => ↥(⋀[ℝ]^j ↥(verticalSpace S U (q ∘ p) hqp x))) h) (D (v ⊗ₜ[ℝ] w)))

def composite_orientationType : Prop :=
  ∀ {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
    {p : E → B} {q : B → C}
    {hp : IsSmoothMap S T p} {hq : IsSmoothMap T U q} {hqp : IsSmoothMap S U (q ∘ p)}
    {Vp : VerticalTangentBundle S T p hp} {Vq : VerticalTangentBundle T U q hq}
    {Vqp : VerticalTangentBundle S U (q ∘ p) hqp}
    (A : CompositeVerticalSequence Vp Vq Vqp)
    (op : VerticalOrientation Vp) (oq : VerticalOrientation Vq),
    ∃ oqp : VerticalOrientation Vqp, HasCompositeOrientation A op oq oqp

/-- All nonnegative output degrees, with no support hypothesis. The statement
is pointwise so the empty target needs no numerical dimension comparison. -/
def fiber_integral_compositionType : Prop :=
  ∀ {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
    {p : E → B} {q : B → C}
    {hp : IsSmoothMap S T p} {hq : IsSmoothMap T U q} {hqp : IsSmoothMap S U (q ∘ p)}
    {Vp : VerticalTangentBundle S T p hp} {Vq : VerticalTangentBundle T U q hq}
    {Vqp : VerticalTangentBundle S U (q ∘ p) hqp}
    {op : VerticalOrientation Vp} {oq : VerticalOrientation Vq} {oqp : VerticalOrientation Vqp}
    (A : CompositeVerticalSequence Vp Vq Vqp),
    HasCompositeOrientation A op oq oqp →
    IsFiberSubmersion S T p → intrinsicBoundary U = ∅ →
    IsSubmersion T U q → IsProper q → Function.Surjective p → Function.Surjective q →
    ∀ {l : ℕ} (ω : Field S ((l + (n - d)) + (m - n))),
      IsRegularField Vp.source ⊤ ((l + (n - d)) + (m - n)) ω →
      ∀ y : C, ∃ h : (l + (n - d)) + (m - n) = l + (m - d),
        fiberIntegralInDegree oqp (l := l) (castFieldDegree h ω) y =
          fiberIntegralInDegree oq (l := l) (fiberIntegralInDegree op ω) y

/-- Signed negative degrees carry exactly the zero element. This covers both
ways of falling below the combined rank, even when the first pushforward is
already in a negative degree. -/
def fiber_integral_composition_below_rankType : Prop :=
  ∀ {d : ℕ} {c : ModelKind} {C : Type u} [TopologicalSpace C]
    (U : SmoothManifold d c C) {k r s : ℕ}, k < r + s →
    Subsingleton (DegreeField U ((k : ℤ) - (r : ℤ) - (s : ℤ)))


/-- The whole composite fiber is the pullback over the intermediate fiber. -/
def compositeFiberEquiv (p : E → B) (q : B → C) (y : C) :
    fiber (q ∘ p) y ≃ fiberProduct (Subtype.val : fiber q y → B) p where
  toFun x := ⟨(⟨p x.val, x.property⟩, x.val), rfl⟩
  invFun z := ⟨z.val.2, show q (p z.val.2) = y from z.property ▸ z.val.1.property⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (Subtype.ext z.property.symm) rfl)

def composite_fiber_pullbackType : Prop :=
  ∀ {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
    {p : E → B} {q : B → C}
    {hp : IsSmoothMap S T p} {hq : IsSmoothMap T U q} {hqp : IsSmoothMap S U (q ∘ p)}
    {Vp : VerticalTangentBundle S T p hp} {Vq : VerticalTangentBundle T U q hq}
    {Vqp : VerticalTangentBundle S U (q ∘ p) hqp}
    (op : VerticalOrientation Vp), IsFiberSubmersion S T p →
    Function.Surjective p →
    ∀ (y : C) (Gq : FiberGeometry Vq y) (Gqp : FiberGeometry Vqp y),
      intrinsicBoundary T = ∅ →
      ∃ P : OrientedPullback (T' := Gq.manifold) (Subtype.val : fiber q y → B) op,
        IsSharedCornerPullback S T Gq.manifold Subtype.val p P.manifold ∧
        RespectsVerticalOrientation (V := Vp) P ∧
        IsSmoothMap Gqp.manifold P.manifold (compositeFiberEquiv p q y) ∧
        IsSmoothMap P.manifold Gqp.manifold (compositeFiberEquiv p q y).symm

end

end Specs.Geo06.FiberIntegralComposition
