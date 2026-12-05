import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts

/-! The joint coordinate coefficient of a transported fiber contraction. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.FiberContractionCoefficients

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.MapClassData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.DifferentialData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.LocalIntegrationData _root_.SmoothManifolds.FormPullbackData
  _root_.SmoothManifolds.ExteriorDerivativeData
open Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.VerticalBundle (VerticalTangentBundle)
open Set

universe u

/-- Evaluate the pulled-back contracted top form on the ordered central chart
frame. The extension is smooth in the full ambient product, with agreement
required at all actual chart points in its domain. -/
def transported_contraction_local_extensionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp},
    IsFiberSubmersion S T p → ∀ (y : B) (G : FiberGeometry V y)
      (U : Set B) (hU : IsOpen U) (R : SmoothManifold n b U),
    R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas T.smoothStructure.val U hU) →
    ∀ {k : ModelKind} (P : SmoothManifold (n + (m - n)) k (U × fiber p y))
      (f : U × fiber p y → E),
    ProductMapProperty.{u,u,u} R G.manifold P → IsSmoothMap P S f →
    (∀ q : U × fiber p y, p (f q) = q.1.val) →
    ∀ (G' : (t : U) → FiberGeometry V t.val)
      (e : (t : U) → Diffeomorph G.manifold.smoothStructure.val (G' t).manifold.smoothStructure.val),
    (∀ t z, f (t, z) = ((e t).toEquiv z).val) →
    ∀ (A : ∀ (t : U) z,
      TangentSpace G.manifold z ≃ₗ[ℝ] TangentSpace (G' t).manifold ((e t).toEquiv z)),
    (∀ t z, IsDifferential G.manifold (G' t).manifold (e t).toEquiv z (A t z).toLinearMap) →
    ∀ {l : ℕ} (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
    ∀ (C : CotangentBundle T) (c : ModelChart n b B) (hc : c ∈ T.smoothStructure.val)
      (I : Index n l)
      (η : (t : U) → t.val ∈ c.source → CompactTopForm (G' t).manifold),
    (∀ t ht, IsFiberForm (G' t) ω
      (fun i => (C.tangent.fiberCoordinates.equiv c hc t.val ht).symm
        (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I i) 1)) (η t ht).field) →
    ∀ (d : ModelChart (m - n) a (fiber p y)) (hd : d ∈ G.manifold.smoothStructure.val)
      (K : FiberCoordinates G.manifold) (t : U) (_ : t.val ∈ c.source)
      (z : fiber p y) (_ : z ∈ d.source),
    ∃ (W : Set (Euclidean n × Euclidean (m - n))) (F : Euclidean n × Euclidean (m - n) → ℝ),
      IsOpen W ∧ ((c t.val).val, (d z).val) ∈ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) F W ∧
      ∀ (s : U) (hs : s.val ∈ c.source) (w : fiber p y) (hw : w ∈ d.source),
        ((c s.val).val, (d w).val) ∈ W →
        F ((c s.val).val, (d w).val) =
          topCoefficient K d hd w hw
            (pullbackField G.manifold (G' s).manifold (e s).toEquiv
              (fun v => (A s v).toLinearMap) (η s hs).field)

end Specs.Geo06.FiberContractionCoefficients
