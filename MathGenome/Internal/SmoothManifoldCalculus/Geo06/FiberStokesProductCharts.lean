import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesProductCharts
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivative

/-! The product chart geometry used in D04.05. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
noncomputable section

namespace Geo06.FiberStokesProductCharts

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.ProductData SmoothManifolds.BoundaryData SmoothManifolds.BoundaryOrientationData
  SmoothManifolds.OrientationProductData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData SmoothManifolds.TangentBundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.ExteriorDerivativeResults
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open Specs.Geo06.FiberStokesProductCharts hiding
  ProductPresentation productTangentEquiv modelTangent pairedTangent horizontalLift
open Set Filter
open scoped Topology

universe u v

abbrev ProductPresentation : ProductPresentationType.{u} :=
  @Specs.Geo06.FiberStokesProductCharts.ProductPresentation.{u}

abbrev productTangentEquiv : productTangentEquivType.{u} :=
  @Specs.Geo06.FiberStokesProductCharts.productTangentEquiv.{u}

abbrev modelTangent : modelTangentType.{u} := @Specs.Geo06.FiberStokesProductCharts.modelTangent.{u}

abbrev pairedTangent : pairedTangentType.{u} := @Specs.Geo06.FiberStokesProductCharts.pairedTangent.{u}

abbrev horizontalLift : horizontalLiftType.{u} :=
  @Specs.Geo06.FiberStokesProductCharts.horizontalLift.{u}

theorem productTangentEquiv_spec : productTangentEquiv_specType.{u} := by
  intro n r a b c U K _ _ S T P hP z
  exact Classical.choose_spec (hP.2.2.2 z)

theorem differential_eq_of_comp_eq : differential_eq_of_comp_eqType.{u} := by
  intro n m r s a b c d U X Y Z _ _ _ _ S P Q R f g f' g' hf hg hf' hg' h z v hz
  obtain ⟨hs, hdiff⟩ := Geo06.TangentDifferential.differential_comp_eq S P R f g hf hg z
  obtain ⟨hs', hdiff'⟩ := Geo06.TangentDifferential.differential_comp_eq S Q R f' g' hf' hg' z
  have hcomp (α β : U → Z) (hα : IsSmoothMap S R α) (hβ : IsSmoothMap S R β)
      (heq : α = β) (he : α z = β z) :
      cast (congrArg (TangentSpace R) he) (differentialValue S R α hα z v) =
        differentialValue S R β hβ z v := by
    subst β
    have hh : he = rfl := Subsingleton.elim _ _
    rw [hh]
    rfl
  have h' := hcomp (g ∘ f) (g' ∘ f') hs hs' h hz
  rw [hdiff, hdiff'] at h'
  exact h'

theorem product_projection_coordinates : product_projection_coordinatesType.{u} := by
  intro n r a b c U K _ _ S T P hP z E hE v
  constructor
  · exact LinearMap.congr_fun
      ((SmoothManifolds.differential_exists P S Prod.fst hP.1 z).unique hE.1
        (Geo06.TangentDifferential.differential_spec P S Prod.fst hP.1 z)) v
  · exact LinearMap.congr_fun
      ((SmoothManifolds.differential_exists P T Prod.snd hP.2.1 z).unique hE.2
        (Geo06.TangentDifferential.differential_spec P T Prod.snd hP.2.1 z)) v

theorem productBoundary_differential_coordinates : productBoundary_differential_coordinatesType.{u} := by
  intro n r a b c d U K _ _ S T D hD P Q hP hQ hι z E E' hE hE' v
  let ι := fun z : U × intrinsicBoundary T => (z.1, z.2.val)
  have hId : IsSmoothMap S S id :=
    SmoothManifolds.manifoldContDiff_id _ _ S.smoothStructure.property.1
  obtain ⟨hI, hIeq⟩ := Geo06.TangentDifferential.differential_id_eq S z.1
  have hBase := differential_eq_of_comp_eq hι hP.1 hQ.1 hId rfl z v rfl
  have hFiber := differential_eq_of_comp_eq hι hP.2.1 hQ.2.1 hD.1 rfl z v rfl
  obtain ⟨h₁, h₂⟩ := product_projection_coordinates hP (ι z) E hE
    (differentialValue Q P ι hι z v)
  obtain ⟨h₁', h₂'⟩ := product_projection_coordinates hQ z E' hE' v
  apply Prod.ext
  · change _ = (E' v).1
    rw [h₁, h₁']
    change _ = _ at hBase
    exact hBase.trans (LinearMap.congr_fun hIeq _)
  · change _ = differentialValue D T Subtype.val hD.1 z.2 (E' v).2
    rw [h₂, h₂']
    exact hFiber

theorem productChart_projection_coordinates : productChart_projection_coordinatesType.{u} := by
  intro n r a b c U K _ _ S T P hfst hsnd A e f he hf hef C D J z hz₁ hz₂ hz v
  let L : Euclidean (n + r) ≃L[ℝ] (Euclidean n × Euclidean r) :=
    A.linearEquiv.symm
  let L₁ : Euclidean (n + r) →L[ℝ] Euclidean n :=
    (ContinuousLinearMap.fst ℝ _ _).comp L.toContinuousLinearMap
  let L₂ : Euclidean (n + r) →L[ℝ] Euclidean r :=
    (ContinuousLinearMap.snd ℝ _ _).comp L.toContinuousLinearMap
  have hchart (p : U × K) :
      L (productChart A e f p).val = ((e p.1).val, (f p.2).val) :=
    A.linearEquiv.symm_apply_apply _
  have h₁ : (fun y => L₁ (productChart A e f y).val) =ᶠ[nhds z] fun y => (e y.1).val :=
    Filter.Eventually.of_forall fun y => congrArg Prod.fst (hchart y)
  have h₂ : (fun y => L₂ (productChart A e f y).val) =ᶠ[nhds z] fun y => (f y.2).val :=
    Filter.Eventually.of_forall fun y => congrArg Prod.snd (hchart y)
  have hj₁ := Geo06.TangentDifferential.differential_jacobian P S Prod.fst hfst z
    _ (Geo06.TangentDifferential.differential_spec P S Prod.fst hfst z)
    (productChart A e f) e hef he hz hz₁ _ _
    (J.isCoordinates (productChart A e f) hef z hz) (C.isCoordinates e he z.1 hz₁)
    univ L₁ isOpen_univ (mem_univ _) L₁.contDiff.contDiffOn h₁ v
  have hj₂ := Geo06.TangentDifferential.differential_jacobian P T Prod.snd hsnd z
    _ (Geo06.TangentDifferential.differential_spec P T Prod.snd hsnd z)
    (productChart A e f) f hef hf hz hz₂ _ _
    (J.isCoordinates (productChart A e f) hef z hz) (D.isCoordinates f hf z.2 hz₂)
    univ L₂ isOpen_univ (mem_univ _) L₂.contDiff.contDiffOn h₂ v
  rw [L₁.fderiv] at hj₁
  rw [L₂.fderiv] at hj₂
  exact Prod.ext hj₁ hj₂

theorem exteriorDerivative_evaluate_chart_linear : exteriorDerivative_evaluate_chart_linearType.{u,v} := by
  intro m k a M _ S C c hc ω hω p hp X _ _ L x hx U hU hpU F hF heF E hE v
  have hEq : E = Euclidean.coefficientAlternatingEquiv m k := by
    ext a w
    exact hE a w
  subst E
  rw [Geo06.ExteriorDerivative.chart_formula C k ω hω c hc p hp,
    coordinateDerivative_evaluate_extension C k c hc ω p hp U hU hpU F hF heF]
  let G := fun z => Euclidean.coefficientAlternatingEquiv m k (F z)
  have hG : DifferentiableAt ℝ G (L x) := by
    rw [hx]
    exact (Euclidean.coefficientAlternatingEquiv m k).differentiableAt.comp _
      ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by decide))
  have hL : ContDiffAt ℝ 2 L x := L.contDiff.contDiffAt
  have h := extDeriv_pullback (ω := G) hG hL (by simp)
  simp only [ContinuousLinearMap.fderiv] at h
  change extDeriv G (c p).val (fun i => L (v i)) =
      extDeriv (fun z => (G (L z)).compContinuousLinearMap L) x v
  rw [← hx]
  have hEval := congrArg (fun A : X [⋀^Fin (k + 1)]→L[ℝ] ℝ => A v) h
  exact hEval.symm

open private productMapProperty from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts

theorem exists_product_chart_presentation : exists_product_chart_presentationType.{u} := by
  intro n r a b c U K _ _ S T P hP hS
  obtain ⟨R, hSR, hRS, A, P₀, _, hmax⟩ := SmoothManifolds.exists_product_leftBoundaryless S T hS
  have h₀ : ProductMapProperty.{u,u,u} R T P₀ := productMapProperty R T A P₀ hmax
  have hfst : IsSmoothMap P R Prod.fst := fun z =>
    SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1 (hP.1 z) (hSR z.1)
  have hfst₀ : IsSmoothMap P₀ S Prod.fst := fun z =>
    SmoothManifolds.manifoldContDiffAt_comp R.smoothStructure.property.1.1 (h₀.1 z) (hRS z.1)
  have hid : IsSmoothMap P P₀ id := (h₀.2.2 P id).mpr ⟨hfst, hP.2.1⟩
  have hid₀ : IsSmoothMap P₀ P id := hP.2.2.1 P₀ Prod.fst Prod.snd hfst₀ h₀.2.1
  refine ⟨⟨R, A, P₀, hSR, hRS, hid, hid₀, h₀, hmax, ?_⟩⟩
  intro e he f hf
  rw [hmax]
  exact SmoothManifolds.subset_maximalExtension
    (SmoothManifolds.productAtlas_isContDiffAtlas A ⊤ _ _
      R.smoothStructure.property.1 T.smoothStructure.property.1) ⟨e, he, f, hf, rfl⟩

section PairedFormulas

variable {n r : ℕ} {a b c : ModelKind} {U K : Type u}
  [TopologicalSpace U] [TopologicalSpace K]
  {S : SmoothManifold n a U} {T : SmoothManifold r b K}
  {P : SmoothManifold (n + r) c (U × K)}

theorem pairedTangent_projection_coordinates :
    pairedTangent_projection_coordinatesType.{u} := by
  intro n r a b c U K _ _ S T P M hP C B D e f he hf z hz₁ hz₂ hz v
  let w := modelTangent C (productChart M.coords e f) (M.chart_mem e he f hf) z hz
    (M.coords.linearEquiv v)
  have hcoords := productChart_projection_coordinates M.maps.1 M.maps.2.1 M.coords
    e f he hf (M.chart_mem e he f hf) B D C z hz₁ hz₂ hz w
  have hv :
      (B.equiv e he z.1 hz₁ (differentialValue M.product M.base Prod.fst M.maps.1 z w),
        D.equiv f hf z.2 hz₂ (differentialValue M.product T Prod.snd M.maps.2.1 z w)) = v :=
    hcoords.trans (congrArg M.coords.linearEquiv.symm
      ((C.equiv (productChart M.coords e f) (M.chart_mem e he f hf) z hz).apply_symm_apply
        (M.coords.linearEquiv v)) |>.trans (M.coords.linearEquiv.symm_apply_apply v))
  have hb : differentialValue M.product M.base Prod.fst M.maps.1 z w =
      modelTangent B e he z.1 hz₁ v.1 :=
    (B.equiv e he z.1 hz₁).injective <| (congrArg Prod.fst hv).trans
      ((B.equiv e he z.1 hz₁).apply_symm_apply v.1).symm
  have hfiber : differentialValue M.product T Prod.snd M.maps.2.1 z w =
      modelTangent D f hf z.2 hz₂ v.2 :=
    (D.equiv f hf z.2 hz₂).injective <| (congrArg Prod.snd hv).trans
      ((D.equiv f hf z.2 hz₂).apply_symm_apply v.2).symm
  obtain ⟨h₁, h₂⟩ := product_projection_coordinates hP z (productTangentEquiv hP z)
    (productTangentEquiv_spec hP z) (pairedTangent M C e f he hf z hz v)
  have hBase := differential_eq_of_comp_eq M.fromChart hP.1 M.maps.1 M.chartToBase rfl z w rfl
  have hid : IsSmoothMap T T id :=
    SmoothManifolds.manifoldContDiff_id _ _ T.smoothStructure.property.1
  have hFiber := differential_eq_of_comp_eq M.fromChart hP.2.1 M.maps.2.1 hid rfl z w rfl
  obtain ⟨hi, hi_eq⟩ := Geo06.TangentDifferential.differential_id_eq T z.2
  apply Prod.ext
  · exact h₁.trans (hBase.trans (congrArg (differentialValue M.base S id M.chartToBase z.1) hb))
  · exact h₂.trans (hFiber.trans ((LinearMap.congr_fun hi_eq _).trans hfiber))

private theorem smooth_const
    {m n : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (M : SmoothManifold m a X) (N : SmoothManifold n b Y) (y : Y) :
    IsSmoothMap M N (fun _ => y) := by
  intro x
  refine ⟨continuousAt_const, ?_⟩
  intro e he d hd hx hy
  exact ⟨univ, isOpen_univ, mem_univ _, fun _ => (d y).val,
    contDiff_const.contDiffOn, Filter.Eventually.of_forall (fun _ => rfl)⟩

private theorem differential_const
    {m n : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (M : SmoothManifold m a X) (N : SmoothManifold n b Y) (x : X) (y : Y)
    (w : TangentSpace M x) :
    differentialValue M N (fun _ => y) (smooth_const M N y) x w = 0 := by
  obtain ⟨B⟩ := Geo06.CotangentBundles.exists_cotangent M
  obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent N
  obtain ⟨e, he, hx⟩ := M.smoothStructure.property.1.1 x
  obtain ⟨f, hf, hy⟩ := N.smoothStructure.property.1.1 y
  let E := B.tangent.fiberCoordinates
  let G := C.tangent.fiberCoordinates
  have h := Geo06.TangentDifferential.differential_jacobian M N (fun _ => y)
    (smooth_const M N y) x (differentialValue M N (fun _ => y) (smooth_const M N y) x)
    (Geo06.TangentDifferential.differential_spec M N (fun _ => y) (smooth_const M N y) x)
    e f he hf hx hy _ _ (E.isCoordinates e he x hx) (G.isCoordinates f hf y hy)
    univ (fun _ => (f y).val) isOpen_univ (mem_univ _) contDiff_const.contDiffOn
    (Filter.Eventually.of_forall fun _ => rfl) w
  apply (G.equiv f hf y hy).injective
  rw [map_zero, h, fderiv_const_apply, zero_apply]

theorem product_slice_differential :
    product_slice_differentialType.{u} := by
  intro n r a b c U K _ _ S T P hP x
  have hId : IsSmoothMap T T id :=
    SmoothManifolds.manifoldContDiff_id _ _ T.smoothStructure.property.1
  let j : K → U × K := fun t => (x, t)
  have hj : IsSmoothMap T P j := hP.2.2.1 T (fun _ => x) id (smooth_const T S x) hId
  refine ⟨hj, ?_⟩
  intro t w
  obtain ⟨h₁, h₂⟩ := product_projection_coordinates hP (x, t) (productTangentEquiv hP (x, t))
    (productTangentEquiv_spec hP (x, t)) (differentialValue T P j hj t w)
  have hbase := differential_eq_of_comp_eq hj hP.1 hId (smooth_const T S x) rfl t w rfl
  have hfiber := differential_eq_of_comp_eq hj hP.2.1 hId hId rfl t w rfl
  obtain ⟨hi, hi_eq⟩ := Geo06.TangentDifferential.differential_id_eq T t
  have hw : differentialValue T T id hId t w = w := LinearMap.congr_fun hi_eq w
  have hb :
      differentialValue P S Prod.fst hP.1 (x, t) (differentialValue T P j hj t w) =
        differentialValue T S (fun _ => x) (smooth_const T S x) t
          (differentialValue T T id hId t w) := hbase
  have hf :
      differentialValue P T Prod.snd hP.2.1 (x, t) (differentialValue T P j hj t w) =
        differentialValue T T id hId t (differentialValue T T id hId t w) := hfiber
  rw [hw] at hb hf
  exact Prod.ext (h₁.trans (hb.trans (differential_const T S t x w))) (h₂.trans (hf.trans hw))

private theorem differential_id_roundtrip
    {m : ℕ} {a b : ModelKind} {X : Type u} [TopologicalSpace X]
    {A : SmoothManifold m a X} {B : SmoothManifold m b X}
    (h : IsSmoothMap A B id) (h' : IsSmoothMap B A id)
    (x : X) (v : TangentSpace A x) :
    differentialValue B A id h' x (differentialValue A B id h x v) = v := by
  obtain ⟨hi, hi_eq⟩ := Geo06.TangentDifferential.differential_id_eq A x
  have heq : differentialValue B A id h' x (differentialValue A B id h x v) =
      differentialValue A A id hi x (differentialValue A A id hi x v) :=
    differential_eq_of_comp_eq h h' hi hi rfl x v rfl
  have hId (w : TangentSpace A x) : differentialValue A A id hi x w = w :=
    LinearMap.congr_fun hi_eq w
  exact heq.trans ((hId _).trans (hId _))

open private tangent_map_smooth from MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle

theorem horizontalLift_smooth : horizontalLift_smoothType.{u} := by
  intro n r a b c U K _ _ S T P M hP A B e he x hx v
  obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent M.product
  obtain ⟨D⟩ := Geo06.CotangentBundles.exists_cotangent T
  letI := A.realization.space.topology
  letI := C.realization.space.topology
  letI := C.tangent.topology
  let s : K → U × K := fun t => (x, t)
  have hid : IsSmoothMap T T id :=
    SmoothManifolds.manifoldContDiff_id _ _ T.smoothStructure.property.1
  have hs : IsSmoothMap T M.product s :=
    (M.maps.2.2 T s).mpr ⟨smooth_const T M.base x, hid⟩
  let η : (t : K) → TangentSpace M.product (s t) := fun t =>
    differentialValue P M.product id M.toChart (s t) (horizontalLift M hP B e he x hx v t)
  let lift : K → TotalSpace M.product := fun t => ⟨s t, η t⟩
  have hlift : IsSmoothMap T C.tangent.manifold lift := by
    intro t
    obtain ⟨f, hf, ht⟩ := T.smoothStructure.property.1.1 t
    let d := productChart M.coords e f
    have hd : d ∈ M.product.smoothStructure.val := M.chart_mem e he f hf
    have hsourced (q : K) (hq : q ∈ f.source) : s q ∈ d.source := by
      rw [(SmoothManifolds.productChart_source_apply M.coords e f).1]
      exact ⟨hx, hq⟩
    let w : Euclidean (n + r) := M.coords.linearEquiv (v, 0)
    have hconst : ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) T.smoothStructure.val (fun _ => w) t := by
      refine ⟨continuousAt_const, ?_⟩
      intro f' hf' ht'
      exact ⟨univ, isOpen_univ, mem_univ _, fun _ => w, contDiff_const.contDiffOn,
        Filter.Eventually.of_forall fun _ => rfl⟩
    apply Geo06.TangentBundleStructure.lift_smoothAt_of_coeff M.product C.tangent T lift t
      d hd (hsourced t ht) (fun _ => w) (hs t) hconst
    filter_upwards [f.open_source.mem_nhds ht] with q hq
    refine ⟨hsourced q hq, ?_⟩
    have hpair := pairedTangent_projection_coordinates M hP C.tangent.fiberCoordinates
      B D.tangent.fiberCoordinates e f he hf (s q) hx hq (hsourced q hq) (v, 0)
    have htransport : pairedTangent M C.tangent.fiberCoordinates e f he hf (s q)
        (hsourced q hq) (v, 0) = horizontalLift M hP B e he x hx v q := by
      apply (productTangentEquiv hP (s q)).injective
      change _ = productTangentEquiv hP (s q) ((productTangentEquiv hP (s q)).symm _)
      rw [LinearEquiv.apply_symm_apply, hpair]
      exact Prod.ext rfl (map_zero (modelTangent D.tangent.fiberCoordinates f hf q hq))
    have hη : η q = modelTangent C.tangent.fiberCoordinates d hd (s q) (hsourced q hq) w := by
      dsimp only [η]
      rw [← htransport]
      exact differential_id_roundtrip M.fromChart M.toChart (s q) _
    change w = C.tangent.fiberCoordinates.equiv d hd (s q) (hsourced q hq) (η q)
    rw [hη]
    exact (C.tangent.fiberCoordinates.equiv d hd (s q) (hsourced q hq)).apply_symm_apply w |>.symm
  have hmap := tangent_map_smooth C.realization A.realization id M.fromChart
  have hlift' (t : K) := SmoothManifolds.manifoldContDiffAt_comp
    C.tangent.manifold.smoothStructure.property.1.1 (hlift t)
      (C.realization.smooth_from_original (lift t))
  intro t
  have hcomp := SmoothManifolds.manifoldContDiffAt_comp
    C.realization.space.bundle.totalManifold.smoothStructure.property.1.1 (hlift' t)
      (hmap ⟨s t, η t⟩)
  apply SmoothManifolds.manifoldContDiffAt_congr hcomp
  apply Filter.Eventually.of_forall
  intro q
  change (⟨s q, differentialValue M.product P id M.fromChart (s q) (η q)⟩ :
    Bundle.TotalSpace (Euclidean (n + r)) (TangentSpace P)) =
      ⟨s q, horizontalLift M hP B e he x hx v q⟩
  exact congrArg (fun w : TangentSpace P (s q) =>
    (⟨s q, w⟩ : Bundle.TotalSpace (Euclidean (n + r)) (TangentSpace P)))
    (differential_id_roundtrip M.toChart M.fromChart (s q) (horizontalLift M hP B e he x hx v q))

private theorem evaluate_pullback_chart
    (M : ProductPresentation S T P) (C : FiberCoordinates M.product)
    (e : ModelChart n .euclidean U) (f : ModelChart r b K)
    (he : e ∈ M.base.smoothStructure.val) (hf : f ∈ T.smoothStructure.val)
    (q : U × K) (hq : q ∈ (productChart M.coords e f).source)
    (j : ℕ) (ω : Field P j) (v : Fin j → Euclidean n × Euclidean r) :
    evaluate (TangentSpace M.product q) j (smoothPullbackValue M.product P id M.fromChart ω q)
      (fun i => modelTangent C (productChart M.coords e f) (M.chart_mem e he f hf) q hq
        (M.coords.linearEquiv (v i))) =
      evaluate (TangentSpace P q) j (ω q)
        (fun i => pairedTangent M C e f he hf q hq (v i)) :=
  Geo06.FormPullback.pullback_apply M.product P id
    (differentialValue M.product P id M.fromChart) j ω q _

private theorem regular_to_c1 {m k : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {S : SmoothManifold m a X} (C : CotangentBundle S) (ω : Field S k)
    (h : IsRegularField C ⊤ k ω) : IsRegularField C 1 k ω := by
  intro d hd p
  obtain ⟨W, hW, hpW, F, hF, hMatch⟩ := h d hd p
  exact ⟨W, hW, hpW, F, hF.of_le (WithTop.coe_le_coe.mpr le_top), hMatch⟩

private theorem chart_coefficients_evaluate {m k : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] {S : SmoothManifold m a X} (C : CotangentBundle S)
    (d : ModelChart m a X) (hd : d ∈ S.smoothStructure.val) (ω : Field S k)
    (q : X) (hq : q ∈ d.source) (v : Fin k → Euclidean m) :
    Euclidean.coefficientAlternatingEquiv m k (fun I => coefficients C k d hd ω ⟨q, hq⟩ I) v =
      evaluate (TangentSpace S q) k (ω q)
        (fun i => modelTangent C.tangent.fiberCoordinates d hd q hq (v i)) := by
  let E := C.tangent.fiberCoordinates.equiv d hd q hq
  change Euclidean.coefficientAlternatingEquiv m k
    ((((Pi.basisFun ℝ (Fin m)).map E.symm).dualBasis.exteriorPower k).equivFun (ω q)) v =
    evaluate (TangentSpace S q) k (ω q) (fun i => E.symm (v i))
  with_reducible exact @coefficientAlternating_evaluate.{u} (TangentSpace S q) _ _ m k E (ω q) v

private theorem evaluate_derivative_pullback_chart
    (M : ProductPresentation S T P) (A : CotangentBundle P) (C : CotangentBundle M.product)
    (e : ModelChart n .euclidean U) (f : ModelChart r b K)
    (he : e ∈ M.base.smoothStructure.val) (hf : f ∈ T.smoothStructure.val)
    (p : U × K) (hp : p ∈ (productChart M.coords e f).source)
    (k : ℕ) (ω : Field P k) (hω : IsRegularField A 1 k ω)
    (v : Fin (k + 1) → Euclidean n × Euclidean r) :
    evaluate (TangentSpace M.product p) (k + 1)
      (exteriorDerivativeValue C k (smoothPullbackValue M.product P id M.fromChart ω) p)
      (fun i => modelTangent C.tangent.fiberCoordinates (productChart M.coords e f)
        (M.chart_mem e he f hf) p hp (M.coords.linearEquiv (v i))) =
      evaluate (TangentSpace P p) (k + 1) (exteriorDerivativeValue A k ω p)
        (fun i => pairedTangent M C.tangent.fiberCoordinates e f he hf p hp (v i)) := by
  rw [← (Geo06.ExteriorDerivative.c1_naturality C A id M.fromChart k ω hω).2]
  exact evaluate_pullback_chart M C.tangent.fiberCoordinates e f he hf p hp
    (k + 1) (exteriorDerivativeValue A k ω) v

theorem exists_paired_form_extension :
    exists_paired_form_extensionType.{u} := by
  intro n r a b c U K _ _ S T P M A C k ω hω e f he hf p hp
  let η : Field M.product k := smoothPullbackValue M.product P id M.fromChart ω
  have hη : IsRegularField C ⊤ k η :=
    Geo06.FormPullback.pullback_regular M.product P C A id M.fromChart
      (differentialValue M.product P id M.fromChart)
      (Geo06.TangentDifferential.differential_spec M.product P id M.fromChart) k ⊤ ω hω
  let d := productChart M.coords e f
  have hd : d ∈ M.product.smoothStructure.val := M.chart_mem e he f hf
  obtain ⟨V, hV, hpV, g, hg, hMatch⟩ := hη d hd ⟨p, hp⟩
  let L : (Euclidean n × Euclidean r) →L[ℝ] Euclidean (n + r) := M.coords.linearEquiv
  let E := Euclidean.coefficientAlternatingEquiv (n + r) k
  let F : (Euclidean n × Euclidean r) → (Euclidean n × Euclidean r) [⋀^Fin k]→L[ℝ] ℝ :=
    fun z => (E (g (L z))).compContinuousLinearMap L
  have hL (q : U × K) : L ((e q.1).val, (f q.2).val) = (d q).val :=
    ((SmoothManifolds.productChart_source_apply M.coords e f).2 q).symm
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F (L ⁻¹' V) := by
    have hgL := hg.comp L.contDiff.contDiffOn (show MapsTo L (L ⁻¹' V) V from fun _ h => h)
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM L).contDiff.comp_contDiffOn
      (E.contDiff.comp_contDiffOn hgL)
  refine ⟨L ⁻¹' V, F, hV.preimage L.continuous, ?_, hF, ?_, ?_⟩
  · change L ((e p.1).val, (f p.2).val) ∈ V
    rw [hL p]
    exact hpV
  · intro q hq hqW v
    have hqV : (d q).val ∈ V := by
      rw [← hL q]
      exact hqW
    have hcoeff : g (d q).val = fun I => coefficients C k d hd η ⟨q, hq⟩ I :=
      hMatch ⟨q, hq⟩ hqV
    change E (g (L ((e q.1).val, (f q.2).val))) (fun i => L (v i)) = _
    rw [hL q, hcoeff]
    exact (chart_coefficients_evaluate C d hd η q hq (fun i => L (v i))).trans
      (evaluate_pullback_chart M C.tangent.fiberCoordinates e f he hf q hq k ω v)
  · intro v
    have hη1 := regular_to_c1 C η hη
    have hω1 := regular_to_c1 A ω hω
    have hD := exteriorDerivative_evaluate_chart_linear C d hd η hη1 hp
      L ((e p.1).val, (f p.2).val) (hL p) V hV hpV g (hg.of_le (WithTop.coe_le_coe.mpr le_top)) hMatch
      E (fun _ _ => rfl) v
    exact hD.symm.trans (evaluate_derivative_pullback_chart M A C e f he hf p hp k ω hω1 v)

end PairedFormulas

end Geo06.FiberStokesProductCharts
