import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OutwardFirstOrientation

/-! Paired charts, horizontal slice vectors and ambient form representatives
for the product calculation of D04.05. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Specs.Geo06.FiberStokesProductCharts

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.ProductData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BoundaryOrientationData
  _root_.SmoothManifolds.OrientationProductData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.ExteriorDerivativeData
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open Set
open scoped Topology

universe u v

section Product

variable {n r : ℕ} {a b c : ModelKind} {U K : Type u}
  [TopologicalSpace U] [TopologicalSpace K]
  {S : SmoothManifold n a U} {T : SmoothManifold r b K}
  {P : SmoothManifold (n + r) c (U × K)}

/-- A paired atlas on the same topological product, with the same fiber
structure and identity comparisons to the given base and total space. -/
structure ProductPresentation (S : SmoothManifold n a U) (T : SmoothManifold r b K)
    (P : SmoothManifold (n + r) c (U × K)) where
  base : SmoothManifold n .euclidean U
  coords : ProductCoordinates n .euclidean r b (productKind n .euclidean r b)
  product : SmoothManifold (n + r) (productKind n .euclidean r b) (U × K)
  baseToChart : IsSmoothMap S base id
  chartToBase : IsSmoothMap base S id
  toChart : IsSmoothMap P product id
  fromChart : IsSmoothMap product P id
  maps : ProductMapProperty.{u,u,u} base T product
  maximal_atlas : product.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
    (productAtlas coords base.smoothStructure.val T.smoothStructure.val)
  chart_mem : ∀ e ∈ base.smoothStructure.val, ∀ f ∈ T.smoothStructure.val,
    productChart coords e f ∈ product.smoothStructure.val

/-- The intrinsic splitting selected from the genuine product property. -/
def productTangentEquiv (hP : IsSmoothProduct S T P) (z : U × K) :
    TangentSpace P z ≃ₗ[ℝ] (TangentSpace S z.1 × TangentSpace T z.2) :=
  Classical.choose (hP.2.2.2 z)

end Product

def productTangentEquiv_specType : Prop :=
  ∀ {n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold (n + r) c (U × K)}
    (hP : IsSmoothProduct S T P) (z : U × K),
    IsProductDifferential S T P z (productTangentEquiv hP z)

/-- Convert a model tangent vector to the intrinsic tangent space. -/
def modelTangent {m : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {S : SmoothManifold m a X} (C : FiberCoordinates S)
    (e : ModelChart m a X) (he : e ∈ S.smoothStructure.val) (x : X) (hx : x ∈ e.source) :
    Euclidean m ≃ₗ[ℝ] TangentSpace S x :=
  (C.equiv e he x hx).symm

section Presentation

variable {n r : ℕ} {a b c : ModelKind} {U K : Type u}
  [TopologicalSpace U] [TopologicalSpace K]
  {S : SmoothManifold n a U} {T : SmoothManifold r b K}
  {P : SmoothManifold (n + r) c (U × K)}

/-- A paired model vector, transported to the original product by the actual
differential of the identity comparison. -/
def pairedTangent (M : ProductPresentation S T P) (C : FiberCoordinates M.product)
    (e : ModelChart n .euclidean U) (f : ModelChart r b K)
    (he : e ∈ M.base.smoothStructure.val) (hf : f ∈ T.smoothStructure.val)
    (z : U × K) (hz : z ∈ (productChart M.coords e f).source)
    (v : Euclidean n × Euclidean r) : TangentSpace P z :=
  differentialValue M.product P id M.fromChart z
    (modelTangent C (productChart M.coords e f) (M.chart_mem e he f hf) z hz
      (M.coords.linearEquiv v))

/-- The horizontal lift along a slice, intrinsically defined by the two
projection differentials and a fixed base chart vector. -/
def horizontalLift (M : ProductPresentation S T P) (hP : IsSmoothProduct S T P)
    (C : FiberCoordinates M.base) (e : ModelChart n .euclidean U)
    (he : e ∈ M.base.smoothStructure.val) (x : U) (hx : x ∈ e.source)
    (v : Euclidean n) (t : K) : TangentSpace P (x, t) :=
  (productTangentEquiv hP (x, t)).symm
    (differentialValue M.base S id M.chartToBase x (modelTangent C e he x hx v), 0)

end Presentation

def exists_product_chart_presentationType : Prop :=
  ∀ {n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    (S : SmoothManifold n a U) (T : SmoothManifold r b K)
    (P : SmoothManifold (n + r) c (U × K)),
    IsSmoothProduct S T P → intrinsicBoundary S = ∅ →
      Nonempty (ProductPresentation S T P)

def differential_eq_of_comp_eqType : Prop :=
  ∀ {n m r s : ℕ} {a b c d : ModelKind} {U X Y Z : Type u}
    [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S : SmoothManifold n a U} {P : SmoothManifold m b X}
    {Q : SmoothManifold r c Y} {R : SmoothManifold s d Z}
    {f : U → X} {g : X → Z} {f' : U → Y} {g' : Y → Z}
    (hf : IsSmoothMap S P f) (hg : IsSmoothMap P R g)
    (hf' : IsSmoothMap S Q f') (hg' : IsSmoothMap Q R g')
    (_h : g ∘ f = g' ∘ f') (z : U) (v : TangentSpace S z)
    (hz : g (f z) = g' (f' z)),
    cast (congrArg (TangentSpace R) hz)
        (differentialValue P R g hg (f z) (differentialValue S P f hf z v)) =
      differentialValue Q R g' hg' (f' z) (differentialValue S Q f' hf' z v)

def product_projection_coordinatesType : Prop :=
  ∀ {n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold (n + r) c (U × K)}
    (hP : IsSmoothProduct S T P) (z : U × K)
    (E : TangentSpace P z ≃ₗ[ℝ] (TangentSpace S z.1 × TangentSpace T z.2))
    (_hE : IsProductDifferential S T P z E) (v : TangentSpace P z),
    (E v).1 = differentialValue P S Prod.fst hP.1 z v ∧
    (E v).2 = differentialValue P T Prod.snd hP.2.1 z v

def productBoundary_differential_coordinatesType : Prop :=
  ∀ {n r : ℕ} {a b c d : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold (r + 1) b K}
    {D : SmoothManifold r .euclidean (intrinsicBoundary T)}
    (hD : IsNaturalBoundary T D)
    {P : SmoothManifold (n + (r + 1)) c (U × K)}
    {Q : SmoothManifold (n + r) d (U × intrinsicBoundary T)}
    (_hP : IsSmoothProduct S T P) (_hQ : IsSmoothProduct S D Q)
    (hι : IsSmoothMap Q P (fun z : U × intrinsicBoundary T => (z.1, z.2.val))) (z : U × intrinsicBoundary T)
    (E : TangentSpace P (z.1, z.2.val) ≃ₗ[ℝ] (TangentSpace S z.1 × TangentSpace T z.2.val))
    (E' : TangentSpace Q z ≃ₗ[ℝ] (TangentSpace S z.1 × TangentSpace D z.2))
    (_hE : IsProductDifferential S T P (z.1, z.2.val) E)
    (_hE' : IsProductDifferential S D Q z E') (v : TangentSpace Q z),
    E (differentialValue Q P (fun z => (z.1, z.2.val)) hι z v) =
      ((E' v).1, differentialValue D T Subtype.val hD.1 z.2 (E' v).2)

def productChart_projection_coordinatesType : Prop :=
  ∀ {n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold (n + r) c (U × K)}
    (hfst : IsSmoothMap P S Prod.fst) (hsnd : IsSmoothMap P T Prod.snd)
    (A : ProductCoordinates n a r b c)
    (e : ModelChart n a U) (f : ModelChart r b K)
    (he : e ∈ S.smoothStructure.val) (hf : f ∈ T.smoothStructure.val)
    (hef : productChart A e f ∈ P.smoothStructure.val)
    (C : FiberCoordinates S) (D : FiberCoordinates T) (J : FiberCoordinates P)
    (z : U × K) (hz₁ : z.1 ∈ e.source) (hz₂ : z.2 ∈ f.source)
    (hz : z ∈ (productChart A e f).source)
    (v : TangentSpace P z),
    ((C.equiv e he z.1 hz₁) (differentialValue P S Prod.fst hfst z v),
     (D.equiv f hf z.2 hz₂) (differentialValue P T Prod.snd hsnd z v)) =
      A.linearEquiv.symm ((J.equiv (productChart A e f) hef z hz) v)

def exteriorDerivative_evaluate_chart_linearType : Prop :=
  ∀ {m k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold m a M} (C : CotangentBundle S)
    (c : ModelChart m a M) (hc : c ∈ S.smoothStructure.val)
    (ω : Field S k) (_hω : IsRegularField C 1 k ω) {p : M} (hp : p ∈ c.source)
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] Euclidean m) (x : X) (_hx : L x = (c p).val)
    (U : Set (Euclidean m)) (_hU : IsOpen U) (_hpU : (c p).val ∈ U)
    (F : Euclidean m → Index m k → ℝ) (_hF : ContDiffOn ℝ 1 F U)
    (_heF : ∀ q : c.source, (c q.val).val ∈ U → F (c q.val).val =
      fun I => coefficients C k c hc ω q I)
    (E : (Index m k → ℝ) ≃L[ℝ] (Euclidean m [⋀^Fin k]→L[ℝ] ℝ))
    (_hE : ∀ (a : Index m k → ℝ) (w : Fin k → Euclidean m),
      E a w = evaluate (Euclidean m) k
        (((Pi.basisFun ℝ (Fin m)).dualBasis.exteriorPower k).equivFun.symm a) w)
    (v : Fin (k + 1) → X),
    evaluate (TangentSpace S p) (k + 1) (exteriorDerivativeValue C k ω p)
      (fun i => (C.tangent.fiberCoordinates.equiv c hc p hp).symm (L (v i))) =
    extDeriv (fun z => ContinuousAlternatingMap.compContinuousLinearMap
      (E (F (L z))) L) x v

/-- The original splitting on a transported chart vector gives the base
chart vector transported back to the given base, and the original fiber vector. -/
def pairedTangent_projection_coordinatesType : Prop :=
  ∀ {n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold (n + r) c (U × K)}
    (M : ProductPresentation S T P) (hP : IsSmoothProduct S T P)
    (C : FiberCoordinates M.product) (B : FiberCoordinates M.base) (D : FiberCoordinates T)
    (e : ModelChart n .euclidean U) (f : ModelChart r b K)
    (he : e ∈ M.base.smoothStructure.val) (hf : f ∈ T.smoothStructure.val)
    (z : U × K) (hz₁ : z.1 ∈ e.source) (hz₂ : z.2 ∈ f.source)
    (hz : z ∈ (productChart M.coords e f).source) (v : Euclidean n × Euclidean r),
    productTangentEquiv hP z (pairedTangent M C e f he hf z hz v) =
      (differentialValue M.base S id M.chartToBase z.1 (modelTangent B e he z.1 hz₁ v.1),
        modelTangent D f hf z.2 hz₂ v.2)

/-- The global fixed-slice horizontal lift is smooth in the original total
tangent realization. The slice inherits all of the given fiber charts. -/
def horizontalLift_smoothType : Prop :=
  ∀ {n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold (n + r) c (U × K)}
    (M : ProductPresentation S T P) (hP : IsSmoothProduct S T P)
    (A : CotangentBundle P) (B : FiberCoordinates M.base)
    (e : ModelChart n .euclidean U) (he : e ∈ M.base.smoothStructure.val)
    (x : U) (hx : x ∈ e.source) (v : Euclidean n),
    letI := A.realization.space.topology
    IsSmoothMap T A.realization.space.bundle.totalManifold
      (fun t => ⟨(x, t), horizontalLift M hP B e he x hx v t⟩)

/-- The slice inclusion has zero base differential and identity fiber
differential. -/
def product_slice_differentialType : Prop :=
  ∀ {n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold (n + r) c (U × K)}
    (hP : IsSmoothProduct S T P) (x : U),
    ∃ h : IsSmoothMap T P (fun t => (x, t)),
      ∀ (t : K) (w : TangentSpace T t),
        productTangentEquiv hP (x, t) (differentialValue T P (fun t => (x, t)) h t w) =
          (0, w)

/-- A local ambient representative in paired variables computes both the
original form on every actual nearby chart point and its derivative at the
specified point. All tangent arguments are transported to the original total. -/
def exists_paired_form_extensionType : Prop :=
  ∀ {n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold (n + r) c (U × K)}
    (M : ProductPresentation S T P) (A : CotangentBundle P) (C : CotangentBundle M.product)
    (k : ℕ) (ω : Field P k), IsRegularField A ⊤ k ω →
    ∀ (e : ModelChart n .euclidean U) (f : ModelChart r b K)
      (he : e ∈ M.base.smoothStructure.val) (hf : f ∈ T.smoothStructure.val)
      (p : U × K) (hp : p ∈ (productChart M.coords e f).source),
    ∃ (W : Set (Euclidean n × Euclidean r))
      (F : (Euclidean n × Euclidean r) → (Euclidean n × Euclidean r) [⋀^Fin k]→L[ℝ] ℝ),
      IsOpen W ∧ ((e p.1).val, (f p.2).val) ∈ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) F W ∧
      (∀ (q : U × K) (hq : q ∈ (productChart M.coords e f).source),
        ((e q.1).val, (f q.2).val) ∈ W → ∀ v : Fin k → Euclidean n × Euclidean r,
        F ((e q.1).val, (f q.2).val) v = evaluate (TangentSpace P q) k (ω q)
          (fun i => pairedTangent M C.tangent.fiberCoordinates e f he hf q hq (v i))) ∧
      ∀ v : Fin (k + 1) → Euclidean n × Euclidean r,
        extDeriv F ((e p.1).val, (f p.2).val) v =
          evaluate (TangentSpace P p) (k + 1) (exteriorDerivativeValue A k ω p)
            (fun i => pairedTangent M C.tangent.fiberCoordinates e f he hf p hp (v i))

abbrev ProductPresentationType := type_of% @ProductPresentation
def ProductPresentationValue : ProductPresentationType.{u} := @ProductPresentation.{u}

abbrev productTangentEquivType := type_of% @productTangentEquiv
abbrev modelTangentType := type_of% @modelTangent
abbrev pairedTangentType := type_of% @pairedTangent
abbrev horizontalLiftType := type_of% @horizontalLift

end Specs.Geo06.FiberStokesProductCharts
