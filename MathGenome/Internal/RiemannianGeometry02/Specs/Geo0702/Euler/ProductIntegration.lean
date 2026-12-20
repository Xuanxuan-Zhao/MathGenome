import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Base
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.ExteriorCalculus
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ClosedFiberIntegration

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace Specs.Geo0702.Euler.ProductIntegration

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.OrientationProductData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.BoundaryOrientationData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.VerticalBundle (VerticalTangentBundle)
open Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.ClosedFiberIntegration (IsClosedFiberSubmersion IsBaseFirstOrientation)
open Specs.Geo06.FiberIntegralStokes (degreeZero)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo0702.Core.Base (closedValue)
open Specs.Geo0702.Euler.ExteriorCalculus
open Set

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

variable {d : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold d a M} {P : SmoothManifold (d + d) b (M × M)}

theorem projectionRank (d : ℕ) : (d + d) - d = d := by omega

/-- The actual first projection satisfies the geometric hypotheses of closed fiber integration. -/
def ProperSubmersion : Prop :=
  ∀ {d : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold d a M} {P : SmoothManifold (d + d) b (M × M)},
    closedValue S → IsOrdinaryProduct S S P → IsClosedFiberSubmersion P S Prod.fst

/-- The canonical fiber is identified with the second factor by the two displayed maps. -/
def FiberIdentification : Prop :=
  ∀ {d : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold d a M} {P : SmoothManifold (d + d) b (M × M)}
    (hP : IsOrdinaryProduct S S P)
    {V : VerticalTangentBundle P S Prod.fst hP.1.1}
    (y : M) (G : FiberGeometry V y),
    IsSmoothMap S G.manifold (fun z => (⟨(y,z), rfl⟩ : fiber Prod.fst y)) ∧
      IsSmoothMap G.manifold S (fun z => z.val.2)

section

variable (hP : IsOrdinaryProduct S S P)

abbrev Vertical := VerticalTangentBundle P S Prod.fst hP.1.1

/-- The comparison uses the actual derivative of the canonical identification of a fiber
with the second factor. -/
def CarriesFiberOrientation {V : Vertical hP} (oV : VerticalOrientation V)
    (o : Orientation S) : Prop :=
  ∀ (y : M) (G : FiberGeometry V y),
    ∃ hf : IsSmoothMap G.manifold S (fun z => z.val.2),
    ∀ (z : fiber Prod.fst y)
      (w : SmoothManifolds.OrientationData.DeterminantLine G.manifold z),
      IsPositive (fiberRay G oV z) w →
      IsPositive (o.val z.val.2)
        (castExterior (projectionRank d)
          (exteriorPower.map ((d+d)-d) (differentialValue G.manifold S _ hf z) w))

def regrade {n k l : ℕ} {c : ModelKind} {X : Type u} [TopologicalSpace X]
    {R : SmoothManifold n c X} (h : k = l) (ω : smoothFormValue R k) : smoothFormValue R l :=
  cast (congrArg (smoothFormValue R) h) ω

/-- Integration in degree l+d has output degree l. Both the smooth complex and
its quotient use the original exterior-calculus realization. -/
structure ProjectionIntegration (o : Orientation S) where
  vertical : Vertical hP
  orientation : VerticalOrientation vertical
  forms : ∀ l : ℕ, smoothFormValue P (l + d) →ₗ[ℝ] smoothFormValue S l
  classes : ∀ l : ℕ, deRhamValue P (Int.ofNat (l+d)) →ₗ[ℝ] deRhamValue S (Int.ofNat l)

namespace ProjectionIntegration

variable {hP} {o : Orientation S} (I : ProjectionIntegration hP o)

def fiber_orientation : Prop := CarriesFiberOrientation hP I.orientation o

def base_first : Prop := IsBaseFirstOrientation I.orientation o (productOrientationValue hP o o).val

def evaluation : Prop := ∀ l (ω : smoothFormValue P (l+d)), IsFiberIntegralInDegree I.orientation (l := l)
    (cast (congrArg (Field P) (congrArg (l + ·) (projectionRank d)).symm) ω.val) (I.forms l ω).val

def commutes : Prop := ∀ l (ω : smoothFormValue P (l+d)), I.forms (l+1)
    (regrade (R := P) (Nat.add_right_comm l d 1) ((exteriorDerivativeValue P (l+d)).toFun ω)) =
    (exteriorDerivativeValue S l).toFun (I.forms l ω)

def edge : Prop := ∀ k : ℕ, ∀ h : k+1 = 0+d, ∀ ω : smoothFormValue P k,
    I.forms 0 (regrade (R := P) h ((exteriorDerivativeValue P k).toFun ω)) = 0

def projection : Prop := ∀ j l (β : smoothFormValue S j) (ω : smoothFormValue P (l+d)),
    I.forms (j+l) (regrade (R := P) (Nat.add_assoc j l d).symm
      (wedgeValue (S := P) ((pullbackValue (S := P) (T := S) Prod.fst hP.1.1 j).toFun β) ω)) = wedgeValue (S := S) β (I.forms l ω)

def projection_below : Prop := ∀ j k l, k < d → ∀ h : j+k = l+d,
    ∀ (β : smoothFormValue S j) (ω : smoothFormValue P k),
    I.forms l (regrade (R := P) h (wedgeValue (S := P) ((pullbackValue (S := P) (T := S) Prod.fst hP.1.1 j).toFun β) ω)) = 0

def exterior_top : Prop := ∀ k (α : smoothFormValue S k) (β : smoothFormValue S d) hβ,
    I.forms k (exteriorProductValue hP α β) = (integrateValue o β hβ) • α

def exterior_other : Prop := ∀ j k l, k ≠ d → ∀ h : j+k = l+d,
    ∀ (α : smoothFormValue S j) (β : smoothFormValue S k),
    I.forms l (regrade (R := P) h (exteriorProductValue hP α β)) = 0

def top : Prop := ∀ (ω : smoothFormValue P (d+d)) hω hβ,
    integrateValue (productOrientationValue hP o o).val ω hω =
      integrateValue o (I.forms d ω) hβ

def class_apply : Prop := ∀ l (ω : (canonicalCalculusValue P).val.closed (l+d))
    (hclosed : I.forms l ω.val ∈ (canonicalCalculusValue S).val.closed l),
    I.classes l (deRhamClassValue P (l+d) ω) = deRhamClassValue S l ⟨I.forms l ω.val, hclosed⟩

end ProjectionIntegration

/-- In negative output degree the intrinsic field and class operations take their
values in zero spaces. The at-rank output in the structure above is degree zero. -/
def BelowRank (o : Orientation S) (I : ProjectionIntegration hP o) : Prop :=
  ∀ k : ℕ, k < d →
    (∀ ω : smoothFormValue P k,
      fiberIntegral I.orientation ω.val = degreeZero S _) ∧
    ∀ x : deRhamValue P (Int.ofNat k), ∃ F :
      deRhamValue P (Int.ofNat k) →ₗ[ℝ] deRhamValue S ((k : ℤ) - (d : ℤ)), F x = 0

end

def ProductPushforward : Prop :=
  ∀ {d : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold d a M} {P : SmoothManifold (d + d) b (M × M)},
    0 < d → Even d → closedValue S →
    ∀ (hP : IsOrdinaryProduct S S P) (o : Orientation S),
      ∃ I : ProjectionIntegration hP o,
        I.fiber_orientation ∧ I.base_first ∧ I.evaluation ∧ I.commutes ∧ I.edge ∧
        I.projection ∧ I.projection_below ∧ I.exterior_top ∧ I.exterior_other ∧ I.top ∧
        I.class_apply ∧ BelowRank hP o I

end Specs.Geo0702.Euler.ProductIntegration
