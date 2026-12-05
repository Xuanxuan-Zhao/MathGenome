import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesProductCharts
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrdinaryStokes

/-! Fixed-slice integration and the vertical Stokes application in D04.05. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.FiberStokesSliceIntegrals

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BoundaryOrientationData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.LocalIntegrationData
open Specs.Geo06.OrientedFiberIntegral Specs.Geo06.VerticalBundle
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.OrientedIntegration (integralValue)
open Specs.Geo06.FiberStokesProductCharts (productTangentEquiv)

universe u

/-- The positive ray on the second factor is the image of the vertical ray
under the actual second projection differential. -/
def IsSecondFactorOrientation
    {m n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold m c (U × K)}
    {hf : IsSmoothMap P S Prod.fst} {hg : IsSmoothMap P T Prod.snd}
    {V : VerticalTangentBundle P S Prod.fst hf}
    (hr : m - n = r) (o : Orientation T) (q : VerticalOrientation V) : Prop :=
  ∀ z : U × K, ∃ A : ↥(verticalSpace P S Prod.fst hf z) ≃ₗ[ℝ] TangentSpace T z.2,
    (∀ w, A w = differentialValue P T Prod.snd hg z w.val) ∧
    Module.Ray.map (exteriorEquiv r A)
      (cast (congrArg (fun j => Module.Ray ℝ (⋀[ℝ]^j ↥(verticalSpace P S Prod.fst hf z))) hr)
        (q.val z)) = o.val z.2

/-- Contract a tuple in the first slots, using the actual differential of
the fixed slice for the remaining slots. -/
def IsSliceContraction
    {m r l d : ℕ} {b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {T : SmoothManifold r b K} {P : SmoothManifold m c (U × K)}
    {y : U} (hSlice : IsSmoothMap T P (fun z => (y, z)))
    (ω : Field P (l + d)) (L : ∀ z : K, Fin l → TangentSpace P (y, z))
    (η : Field T d) : Prop :=
  ∀ (z : K) (w : Fin d → TangentSpace T z),
    evaluate (TangentSpace T z) d (η z) w =
      evaluate (TangentSpace P (y, z)) (l + d) (ω (y, z))
        (Fin.append (L z) (fun j => differentialValue T P (fun z => (y, z)) hSlice z (w j)))

def smooth_product_sliceType : Prop :=
  ∀ {n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold (n + r) c (U × K)},
    IsSmoothProduct S T P → ∀ y : U, IsSmoothMap T P (fun z => (y, z))

/-- The intrinsic base-first coefficient is the oriented integral on the
genuine fixed second factor. This includes rank zero and the empty slice. -/
def product_integral_evaluationType : Prop :=
  ∀ {m n r l : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold m c (U × K)}
    {hf : IsSmoothMap P S Prod.fst} {hg : IsSmoothMap P T Prod.snd}
    {V : VerticalTangentBundle P S Prod.fst hf}
    (hr : m - n = r) (H : IsFiberSubmersion P S Prod.fst)
    (q : VerticalOrientation V) (o : Orientation T),
    IsSecondFactorOrientation (hg := hg) hr o q →
    ∀ (y : U) (hSlice : IsSmoothMap T P (fun z => (y, z)))
      (ω : Field P (l + r)), IsRegularField V.source ⊤ (l + r) ω →
    ∀ (v : Fin l → TangentSpace S y) (L : ∀ z : K, Fin l → TangentSpace P (y, z)),
    (∀ z i, differentialValue P S Prod.fst hf (y, z) (L z i) = v i) →
    ∃ ξ : CompactTopForm T, IsSliceContraction hSlice ω L ξ.field ∧
      evaluate (TangentSpace S y) l
        (fiberIntegralInDegree q (cast (congrArg (Field P) (congrArg (l + ·) hr.symm)) ω) y) v =
      integralValue o ξ

/-- Smooth lifts give a smooth contraction on the genuine second factor,
in any vertical degree. -/
def exists_regular_contracted_fiber_formType : Prop :=
  ∀ {m n r l d : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold m c (U × K)}
    {hf : IsSmoothMap P S Prod.fst} {hg : IsSmoothMap P T Prod.snd}
    {V : VerticalTangentBundle P S Prod.fst hf}
    (H : IsFiberSubmersion P S Prod.fst)
    (y : U) (hSlice : IsSmoothMap T P (fun z => (y, z)))
    (ω : Field P (l + d)), IsRegularField V.source ⊤ (l + d) ω →
    ∀ (L : ∀ z : K, Fin l → TangentSpace P (y, z)),
    (letI := V.source.realization.space.topology
      ∀ i, IsSmoothMap T V.source.realization.space.bundle.totalManifold
        (fun z => ⟨(y, z), L z i⟩)) →
    ∃ η : Field T d, IsSliceContraction hSlice ω L η ∧
      ∀ C : CotangentBundle T, IsRegularField C ⊤ d η

/-- Ordinary Stokes on the compact slice identifies the integral of the
vertical derivative with the actual boundary pushforward coefficient. -/
def fixed_slice_stokesType : Prop :=
  ∀ {n r l : ℕ} {a b c d : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K] [CompactSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold (r + 1) b K}
    {D : SmoothManifold r .euclidean (intrinsicBoundary T)}
    (hD : IsNaturalBoundary T D) (o : Orientation T) (oD : Orientation D),
    IsInducedOrientation o oD →
    ∀ {P : SmoothManifold (n + (r + 1)) c (U × K)}
      {Q : SmoothManifold (n + r) d (U × intrinsicBoundary T)}
      (hP : IsSmoothProduct S T P) (hQ : IsSmoothProduct S D Q)
      (hι : IsSmoothMap Q P (fun z => (z.1, z.2.val))),
    IsFiberSubmersion P S Prod.fst → IsFiberSubmersion Q S Prod.fst →
    ∀ {V : VerticalTangentBundle P S Prod.fst hP.1}
      {VD : VerticalTangentBundle Q S Prod.fst hQ.1}
      (qD : VerticalOrientation VD),
    IsSecondFactorOrientation (hg := hQ.2.1) (Nat.add_sub_cancel_left n r) oD qD →
    ∀ (C : CotangentBundle T) (y : U) (hSlice : IsSmoothMap T P (fun z => (y, z)))
      (ω : Field P (l + r)), IsRegularField V.source ⊤ (l + r) ω →
    ∀ (v : Fin l → TangentSpace S y) (L : ∀ z : K, Fin l → TangentSpace P (y, z)),
    (∀ z i, productTangentEquiv hP (y, z) (L z i) = (v i, 0)) →
    (letI := V.source.realization.space.topology
      ∀ i, IsSmoothMap T V.source.realization.space.bundle.totalManifold
        (fun z => ⟨(y, z), L z i⟩)) →
    ∃ (η : Field T r) (β : CompactTopForm T),
      IsSliceContraction hSlice ω L η ∧
      (∀ C' : CotangentBundle T, IsRegularField C' ⊤ r η) ∧
      β.field = exteriorDerivativeValue C r η ∧
      integralValue o β =
        evaluate (TangentSpace S y) l
          (fiberIntegralInDegree qD
            (cast (congrArg (Field Q) (congrArg (l + ·) (Nat.add_sub_cancel_left n r).symm))
              (smoothPullbackValue Q P (fun z => (z.1, z.2.val)) hι ω)) y) v

end Specs.Geo06.FiberStokesSliceIntegrals
