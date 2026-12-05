import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberIntegralBaseChange
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedSubmersionFubini

/-! The contracted top forms on the two fibers in GEO-06 D04.05. -/

set_option autoImplicit false

namespace Specs.Geo06.CompositeFiberContraction

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.DifferentialData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.LocalIntegrationData
open Specs.Geo06.CornerFiberProduct Specs.Geo06.FiberIntegralBaseChange
  Specs.Geo06.OrientedFiberIntegral Specs.Geo06.OrientedSubmersionFubini
  Specs.Geo06.VerticalBundle
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.OrientedIntegration (integralValue)

universe u

/-- The composite fiber and the pullback over the intermediate fiber have these
canonical mutually inverse maps on their exact underlying sets. -/
def compositeFiberEquiv {E B C : Type u} (p : E → B) (q : B → C) (y : C) :
    fiber (q ∘ p) y ≃ fiberProduct (Subtype.val : fiber q y → B) p where
  toFun x := ⟨(⟨p x.val, x.property⟩, x.val), rfl⟩
  invFun z := ⟨z.val.2, show q (p z.val.2) = y from z.property ▸ z.val.1.property⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (Subtype.ext z.property.symm) rfl)

/-- On the actual pullback over a fixed intermediate fiber, the transported
contraction has the base-first orientation and pushes forward to the
contraction of the first fiber integral. -/
def composite_fiber_contractionType : Prop :=
  ∀ {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
    {p : E → B} {q : B → C}
    {hp : IsSmoothMap S T p} {hq : IsSmoothMap T U q} {hqp : IsSmoothMap S U (q ∘ p)}
    {Vp : VerticalTangentBundle S T p hp} {Vq : VerticalTangentBundle T U q hq}
    {Vqp : VerticalTangentBundle S U (q ∘ p) hqp}
    {op : VerticalOrientation Vp} {oq : VerticalOrientation Vq} {oqp : VerticalOrientation Vqp},
    IsFiberSubmersion S T p → IsFiberSubmersion T U q → IsFiberSubmersion S U (q ∘ p) →
    Function.Surjective p → Function.Surjective q →
    ∀ (y : C) (Gq : FiberGeometry Vq y) (Gqp : FiberGeometry Vqp y)
      (P : OrientedPullback (T' := Gq.manifold) (V := Vp) Subtype.val op),
      RespectsVerticalOrientation P →
    ∀ (_ : IsSmoothMap Gqp.manifold P.manifold (compositeFiberEquiv p q y))
      (hf : IsSmoothMap P.manifold Gqp.manifold (compositeFiberEquiv p q y).symm)
      (i : ∀ x, verticalSpace S T p hp x →ₗ[ℝ] verticalSpace S U (q ∘ p) hqp x)
      (j : ∀ x, verticalSpace S U (q ∘ p) hqp x →ₗ[ℝ] verticalSpace T U q hq (p x)),
      (∀ x w, (i x w).val = w.val) →
      (∀ x w, (j x w).val = differentialValue S T p hp x w.val) →
      (∀ x, Function.Injective (i x) ∧ LinearMap.range (i x) = LinearMap.ker (j x) ∧
        Function.Surjective (j x)) →
    ∀ (h : (n - d) + (m - n) = m - d),
      (∀ x, RespectsOrderedWedgeRays (i x) (j x) h (op.val x) (oq.val (p x)) (oqp.val x)) →
    ∀ {l : ℕ} (ω : Field S ((l + (n - d)) + (m - n))),
      IsRegularField Vp.source ⊤ _ ω →
    ∀ (v : Fin l → TangentSpace U y)
      (aq : Orientation Gq.manifold) (α : CompactTopForm Gq.manifold)
      (aqp : Orientation Gqp.manifold) (η : CompactTopForm Gqp.manifold),
      aq.val = fiberRay Gq oq → aqp.val = fiberRay Gqp oqp →
      IsFiberForm Gq (fiberIntegralInDegree op (l := l + (n - d)) ω) v α.field →
      IsFiberForm Gqp
        (castFieldDegree ((Nat.add_assoc _ _ _).trans (congrArg (l + ·) h)) ω) v η.field →
    ∃ (hDim : m - d = (n - d) + m - n)
      (hTop : (n - d) + (((n - d) + m - n) - (n - d)) = (n - d) + m - n)
      (t : Orientation P.manifold) (η' : CompactTopForm P.manifold)
      (D : ∀ z, TangentSpace P.manifold z ≃ₗ[ℝ]
        TangentSpace Gqp.manifold ((compositeFiberEquiv p q y).symm z)),
      (∀ z, (D z).toLinearMap =
        differentialValue P.manifold Gqp.manifold (compositeFiberEquiv p q y).symm hf z) ∧
      (∀ z, RaysMatch hDim.symm (D z) (t.val z)
        (aqp.val ((compositeFiberEquiv p q y).symm z))) ∧
      CompactSpace (fiber q y) ∧ CompactSpace (fiberProduct (Subtype.val : fiber q y → B) p) ∧
      η'.field = castFieldDegree hDim
        (smoothPullbackValue P.manifold Gqp.manifold (compositeFiberEquiv p q y).symm hf η.field) ∧
      IsRegularField P.vertical.source ⊤ _ η'.field ∧
      integralValue t η' = integralValue aqp η ∧
      HasBaseFirstFiberOrientation hTop t aq P.orientation ∧
      α.field = fiberIntegralInDegree P.orientation (l := n - d) (hTop.symm ▸ η'.field)

end Specs.Geo06.CompositeFiberContraction
