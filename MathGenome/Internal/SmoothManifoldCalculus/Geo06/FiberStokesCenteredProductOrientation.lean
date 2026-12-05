import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesCenteredProductOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.Finiteness.Prod
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Tensors

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace Geo06.FiberStokesCenteredProductOrientation

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.ProductData SmoothManifolds.TangentData SmoothManifolds.BundleData
  SmoothManifolds.ConstantRankData SmoothManifolds.OrientationData
  SmoothManifolds.FrameData SmoothManifolds.TangentBundleData
  SmoothManifolds.FiniteRegularityData SmoothManifolds.BundleOperationsData
open Specs.Geo06.FiberStokesCenteredProductOrientation
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.VerticalBundle (VerticalTangentBundle verticalSpace)
open Specs.Geo06.OrientedFiberIntegral
  (IsFiberSubmersion FiberGeometry VerticalOrientation fiberRay exteriorEquiv)
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.TangentDifferential (differentialValue)
open Set Filter Bundle Module Classical
open scoped Topology

universe u

open private smooth_open_inclusion smooth_comp from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
open private smooth_into_open from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SubmersionCoordinateTransport
open private smoothConstant differentialConstant differentialComp projectionDifferential_surjective
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces
open private differential_unique from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
open private exterior_ray_map_trans modelLine eventually_eq_ray_of_positive continuousAt_modelLine_map
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral

/-- A solution of a locally smooth linear equation varies smoothly when
the operator at the center is injective. -/
private theorem smooth_of_injective_equation
    {d : ℕ} {a : ModelKind} {X F J : Type*} [TopologicalSpace X]
    {A : Set (ModelChart d a X)} {x : X}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    {M : X → F →L[ℝ] J} {v : X → F} {w : X → J}
    (hM : VectorSmoothAt A M x) (hinj : Function.Injective (M x))
    (hw : VectorSmoothAt A w x) (hEq : ∀ᶠ y in 𝓝 x, M y (v y) = w y) :
    VectorSmoothAt A v x := by
  obtain ⟨Q, hQ⟩ := (M x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let Q₀ : J →L[ℝ] F := Q.toContinuousLinearMap
  let N : X → F →L[ℝ] F := fun y => Q₀.comp (M y)
  have hN : VectorSmoothAt A N x :=
    hM.postcomp (contDiff_const.clm_comp contDiff_id)
  have hn : N x = ContinuousLinearMap.id ℝ F :=
    ContinuousLinearMap.ext (LinearMap.congr_fun hQ)
  have hNx : (N x).IsInvertible := by
    rw [hn]
    exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  apply ((hN.inverse hNx).clm_apply (hw.postcomp Q₀.contDiff)).congr
  filter_upwards [hEq, hN.1.preimage_mem_nhds hNx.eventually_nhds] with y hy hNy
  exact hNy.inverse_apply_eq.mpr (congrArg Q₀ hy.symm)

private theorem chartDifferential_apply
    {d e : ℕ} {a c : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {A : SmoothManifold d a X} {B : SmoothManifold e c Y}
    (C : FiberCoordinates A) (D : FiberCoordinates B)
    (f : X → Y) (hf : IsSmoothMap A B f)
    {s : ModelChart d a X} {t : ModelChart e c Y}
    (hs : s ∈ A.smoothStructure.val) (ht : t ∈ B.smoothStructure.val)
    (x : X) (hx : x ∈ s.source) (hy : f x ∈ t.source)
    (v : TangentSpace A x) :
    D.equiv t ht (f x) hy (differentialValue A B f hf x v) =
      chartDerivative s t f x (C.equiv s hs x hx v) :=
  SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative A B f hf x _
    (Geo06.TangentDifferential.differential_spec A B f hf x)
    s t hs ht hx hy _ _ (C.isCoordinates s hs x hx) (D.isCoordinates t ht (f x) hy) v

section Slices

variable {m n : ℕ} {a k l : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n k B}
  {p : E → B} {hp : IsSmoothMap S T p}
  {V : VerticalTangentBundle S T p hp} {b : B}
  (G : FiberGeometry V b)
  {U : Set B} {hW : IsOpen (p ⁻¹' U)}
  {U₀ : SmoothManifold n k U} {W₀ : SmoothManifold m a (p ⁻¹' U)}
  {P : SmoothManifold (n + (m - n)) l (U × fiber p b)}
  (hP : ProductMapProperty.{u,u,u} U₀ G.manifold P)
  (Φ : Diffeomorph P.smoothStructure.val W₀.smoothStructure.val)

include hP in
private theorem smooth_slice (hW₀ : W₀.smoothStructure.val =
    maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW))
    (x : U) : IsSmoothMap G.manifold S (fun z => (Φ.toEquiv (x,z)).val) :=
  smooth_comp (smooth_comp
    ((hP.2.2 G.manifold (fun z => (x,z))).mpr
      ⟨smoothConstant G.manifold U₀ x,
        SmoothManifolds.manifoldContDiff_id _ _ G.manifold.smoothStructure.property.1⟩)
    Φ.contDiff_toFun) (smooth_open_inclusion hW₀)

private theorem slice_tangent
    (hW₀ : W₀.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW))
    (hΦ : ∀ z, p (Φ.toEquiv z).val = z.1.val)
    (H : IsFiberSubmersion S T p) (x : U) :
    ∀ z : fiber p b,
      ∃ L : TangentSpace G.manifold z ≃ₗ[ℝ]
          verticalSpace S T p hp (Φ.toEquiv (x,z)).val,
        ∀ w, (L w).val =
          differentialValue G.manifold S (fun z => (Φ.toEquiv (x,z)).val)
            (smooth_slice G hP Φ hW₀ x) z w := by
  obtain ⟨R⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hp H V x.val
  let emb : fiber p x.val → p ⁻¹' U := fun z => ⟨z.val, by
    change p z.val ∈ U
    rw [z.property]
    exact x.property⟩
  have hembed (z : fiber p x.val) : (Φ.toEquiv.symm (emb z)).1 = x := by
    apply Subtype.ext
    have he := hΦ (Φ.toEquiv.symm (emb z))
    rw [Equiv.apply_symm_apply] at he
    exact he.symm.trans z.property
  let d : fiber p b ≃ fiber p x.val := {
    toFun := fun z => ⟨(Φ.toEquiv (x,z)).val, hΦ (x,z)⟩
    invFun := fun z => (Φ.toEquiv.symm (emb z)).2
    left_inv := fun z => by
      change (Φ.toEquiv.symm (Φ.toEquiv (x,z))).2 = z
      rw [Equiv.symm_apply_apply]
    right_inv := fun z => by
      have he : Φ.toEquiv.symm (emb z) = (x, (Φ.toEquiv.symm (emb z)).2) :=
        Prod.ext (hembed z) rfl
      have hv := congrArg (fun q => (Φ.toEquiv q).val) he
      rw [Equiv.apply_symm_apply] at hv
      exact Subtype.ext hv.symm }
  have hd : IsSmoothMap G.manifold R.manifold d :=
    (R.smoothness G.manifold d).mpr (smooth_slice G hP Φ hW₀ x)
  have hd' : IsSmoothMap R.manifold G.manifold d.symm :=
    smooth_comp (f := Φ.toEquiv.symm ∘ emb) (g := Prod.snd)
      (smooth_comp (f := emb) (g := Φ.toEquiv.symm)
        (smooth_into_open hW₀ emb R.tangent.inclusion_smooth) Φ.contDiff_invFun) hP.2.1
  let D : Diffeomorph G.manifold.smoothStructure.val R.manifold.smoothStructure.val :=
    ⟨d, hd, hd'⟩
  intro z
  obtain ⟨A, hA⟩ := Geo06.TangentDifferential.differential_diffeomorph G.manifold R.manifold D z
  have hA' : A.toLinearMap = differentialValue G.manifold R.manifold d hd z :=
    differential_unique Geo06.TangentDerivations.mem_smoothGermAlgebra_iff
      G.manifold R.manifold d hd z _ _ hA
      (Geo06.TangentDifferential.differential_spec G.manifold R.manifold d hd z)
  refine ⟨A.trans (R.tangent.equiv (d z)), fun w => ?_⟩
  change (R.tangent.equiv (d z) (A w)).val = _
  rw [R.tangent.equiv_eq]
  have hw := LinearMap.congr_fun hA' w
  change A w = _ at hw
  rw [hw]
  exact LinearMap.congr_fun (differentialComp Geo06.TangentDifferential.differential_comp_eq
    G.manifold R.manifold S d Subtype.val hd R.tangent.inclusion_smooth
    (smooth_slice G hP Φ hW₀ x) z) w

/-- The projection derivatives identify the product tangent space, using only
the two projection and smooth pairing laws. -/
private theorem projectionDifferential_injective (q : U × fiber p b) :
    Function.Injective
      ((differentialValue P U₀ Prod.fst hP.1 q).prod
        (differentialValue P G.manifold Prod.snd hP.2.1 q)) := by
  have hsurj := projectionDifferential_surjective
    Geo06.TangentDifferential.differential_comp_eq
    Geo06.TangentDifferential.differential_id_eq
    Geo06.TangentDifferential.differential_germ_formula U₀ G.manifold P hP q
  obtain ⟨fP, hPdim⟩ := SmoothManifolds.tangent_dimension P q
  obtain ⟨fU, hUdim⟩ := SmoothManifolds.tangent_dimension U₀ q.1
  obtain ⟨fG, hGdim⟩ := SmoothManifolds.tangent_dimension G.manifold q.2
  letI : FiniteDimensional ℝ (TangentSpace P q) := fP
  letI : FiniteDimensional ℝ (TangentSpace U₀ q.1) := fU
  letI : FiniteDimensional ℝ (TangentSpace G.manifold q.2) := fG
  letI : Module.Free ℝ (TangentSpace U₀ q.1) := Module.Free.of_divisionRing ℝ (TangentSpace U₀ q.1)
  letI : Module.Free ℝ (TangentSpace G.manifold q.2) :=
    Module.Free.of_divisionRing ℝ (TangentSpace G.manifold q.2)
  have hdim : Module.finrank ℝ (TangentSpace P q) =
      Module.finrank ℝ (TangentSpace U₀ q.1 × TangentSpace G.manifold q.2) := by
    rw [Module.finrank_prod]
    exact hPdim.trans (congrArg₂ (· + ·) hUdim hGdim).symm
  let L : TangentSpace P q →ₗ[ℝ] TangentSpace U₀ q.1 × TangentSpace G.manifold q.2 :=
    (differentialValue P U₀ Prod.fst hP.1 q).prod
      (differentialValue P G.manifold Prod.snd hP.2.1 q)
  let fprod : FiniteDimensional ℝ (TangentSpace U₀ q.1 × TangentSpace G.manifold q.2) :=
    Module.Finite.prod
  have hiff : Function.Injective L ↔ Function.Surjective L :=
    @LinearMap.injective_iff_surjective_of_finrank_eq_finrank ℝ
      (TangentSpace P q) inferInstance inferInstance inferInstance
      (TangentSpace U₀ q.1 × TangentSpace G.manifold q.2) inferInstance inferInstance
      fP fprod hdim L
  exact hiff.mpr hsurj

include hP in
private theorem smooth_pairSlice (y : U) :
    IsSmoothMap G.manifold P (fun z => (y,z)) :=
  (hP.2.2 G.manifold _).mpr ⟨smoothConstant G.manifold U₀ y,
    SmoothManifolds.manifoldContDiff_id _ _ G.manifold.smoothStructure.property.1⟩

include hP in
private theorem smooth_baseSlice (z : fiber p b) :
    IsSmoothMap U₀ P (fun y => (y,z)) :=
  (hP.2.2 U₀ _).mpr ⟨SmoothManifolds.manifoldContDiff_id _ _ U₀.smoothStructure.property.1,
    smoothConstant U₀ G.manifold z⟩

set_option maxHeartbeats 600000 in
private theorem product_slice_coordinates
    (K : FiberCoordinates P) (F : FiberCoordinates G.manifold)
    (z : fiber p b) (x : U) (w : TangentSpace G.manifold z)
    (c : ModelChart (n + (m - n)) l (U × fiber p b)) (hc : c ∈ P.smoothStructure.val)
    (hx : (x,z) ∈ c.source) :
    VectorSmoothAt U₀.smoothStructure.val (fun y =>
      if hy : (y,z) ∈ c.source then
        K.equiv c hc (y,z) hy
          (differentialValue G.manifold P (fun q => (y,q)) (smooth_pairSlice G hP y) z w)
      else 0) x := by
  classical
  obtain ⟨J⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists U₀
  obtain ⟨s, hs, hxs⟩ := U₀.smoothStructure.property.1.1 x
  obtain ⟨t, ht, hzt⟩ := G.manifold.smoothStructure.property.1.1 z
  let C y := chartDerivative c s Prod.fst (y,z)
  let D y := chartDerivative c t Prod.snd (y,z)
  let M y := (C y).prod (D y)
  have hbase := smooth_baseSlice G hP z x
  have hC : VectorSmoothAt U₀.smoothStructure.val C x :=
    (SmoothManifolds.Tensors.chartDerivative_smoothAt P U₀ Prod.fst hP.1 c s
      hc hs (x,z) hx hxs).comp P.smoothStructure.property.1.1 hbase
  have hD : VectorSmoothAt U₀.smoothStructure.val D x :=
    (SmoothManifolds.Tensors.chartDerivative_smoothAt P G.manifold Prod.snd hP.2.1 c t
      hc ht (x,z) hx hzt).comp P.smoothStructure.property.1.1 hbase
  let prodOp :
      ((Euclidean (n + (m - n)) →L[ℝ] Euclidean n) ×
        (Euclidean (n + (m - n)) →L[ℝ] Euclidean (m - n))) ≃L[ℝ]
          (Euclidean (n + (m - n)) →L[ℝ] Euclidean n × Euclidean (m - n)) :=
    ContinuousLinearMap.prodL ℝ
  have hM : VectorSmoothAt U₀.smoothStructure.val M x :=
    (hC.prod hD).postcomp (h := prodOp) prodOp.contDiff
  have hMx : Function.Injective (M x) := by
    intro v v' he
    let k := K.equiv c hc (x,z) hx
    apply k.symm.injective
    apply projectionDifferential_injective G hP (x,z)
    have hf (v : Euclidean (n + (m - n))) :
        J.equiv s hs x hxs (differentialValue P U₀ Prod.fst hP.1 (x,z) (k.symm v)) = C x v := by
      simpa only [k, LinearEquiv.apply_symm_apply] using
        chartDifferential_apply K J Prod.fst hP.1 hc hs (x,z) hx hxs (k.symm v)
    have hg (v : Euclidean (n + (m - n))) :
        F.equiv t ht z hzt (differentialValue P G.manifold Prod.snd hP.2.1 (x,z) (k.symm v)) = D x v := by
      simpa only [k, LinearEquiv.apply_symm_apply] using
        chartDifferential_apply K F Prod.snd hP.2.1 hc ht (x,z) hx hzt (k.symm v)
    apply Prod.ext
    · apply (J.equiv s hs x hxs).injective
      change J.equiv s hs x hxs (differentialValue P U₀ Prod.fst hP.1 (x,z) (k.symm v)) =
        J.equiv s hs x hxs (differentialValue P U₀ Prod.fst hP.1 (x,z) (k.symm v'))
      exact (hf v).trans ((congrArg Prod.fst he).trans (hf v').symm)
    · apply (F.equiv t ht z hzt).injective
      change F.equiv t ht z hzt (differentialValue P G.manifold Prod.snd hP.2.1 (x,z) (k.symm v)) =
        F.equiv t ht z hzt (differentialValue P G.manifold Prod.snd hP.2.1 (x,z) (k.symm v'))
      exact (hg v).trans ((congrArg Prod.snd he).trans (hg v').symm)
  apply smooth_of_injective_equation hM hMx (w := fun _ => (0, F.equiv t ht z hzt w))
    (VectorSmoothAt.const _ _ x)
  filter_upwards [hbase.1.preimage_mem_nhds (c.open_source.mem_nhds hx),
    s.open_source.mem_nhds hxs] with y hy hys
  change (y,z) ∈ c.source at hy
  rw [dite_eq_left hy]
  let j : fiber p b → U × fiber p b := fun q => (y,q)
  let dj := differentialValue G.manifold P j (smooth_pairSlice G hP y) z w
  have hf := differentialComp Geo06.TangentDifferential.differential_comp_eq
    G.manifold P U₀ j Prod.fst (smooth_pairSlice G hP y) hP.1
    (smoothConstant G.manifold U₀ y) z
  have hg := differentialComp Geo06.TangentDifferential.differential_comp_eq
    G.manifold P G.manifold j Prod.snd (smooth_pairSlice G hP y) hP.2.1
    (SmoothManifolds.manifoldContDiff_id _ _ G.manifold.smoothStructure.property.1) z
  have hf₀ : differentialValue P U₀ Prod.fst hP.1 (y,z) dj = 0 :=
    (LinearMap.congr_fun hf w).trans (LinearMap.congr_fun
      (differentialConstant Geo06.TangentDifferential.differential_germ_formula
        G.manifold U₀ y z (smoothConstant G.manifold U₀ y)) w)
  have hg₀ : differentialValue P G.manifold Prod.snd hP.2.1 (y,z) dj = w :=
    (LinearMap.congr_fun hg w).trans (LinearMap.congr_fun
      (Geo06.TangentDifferential.differential_id_eq G.manifold z).choose_spec w)
  apply Prod.ext
  · change C y (K.equiv c hc (y,z) hy dj) = 0
    rw [← chartDifferential_apply K J Prod.fst hP.1 hc hs (y,z) hy hys dj, hf₀, map_zero]
  · change D y (K.equiv c hc (y,z) hy dj) = _
    rw [← chartDifferential_apply K F Prod.snd hP.2.1 hc ht (y,z) hy hzt dj, hg₀]

variable {hW : IsOpen (p ⁻¹' U)}

set_option maxHeartbeats 800000 in
private theorem vertical_slice_coordinates
    (hW₀ : W₀.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW))
    (L : ∀ (y : U) (z : fiber p b), TangentSpace G.manifold z ≃ₗ[ℝ]
      verticalSpace S T p hp (Φ.toEquiv (y,z)).val)
    (hL : ∀ y z w, (L y z w).val =
      differentialValue G.manifold S (fun q => (Φ.toEquiv (y,q)).val)
        (smooth_slice G hP Φ hW₀ y) z w)
    (z : fiber p b) (x : U) (w : TangentSpace G.manifold z) (i : E)
    (hx : letI := V.space.topology; (Φ.toEquiv (x,z)).val ∈ V.space.bundle.baseSet i) :
    letI := V.space.topology
    VectorSmoothAt U₀.smoothStructure.val (fun y =>
      if hy : (Φ.toEquiv (y,z)).val ∈ V.space.bundle.baseSet i then
        V.space.bundle.fiberCoordinates i (Φ.toEquiv (y,z)).val hy (L y z w)
      else 0) x := by
  classical
  letI := V.space.topology
  letI := V.source.realization.space.topology
  let A := V.space.bundle
  let B := V.source.realization.space.bundle
  let f : U × fiber p b → E := fun q => (Φ.toEquiv q).val
  let g : U → E := fun y => f (y,z)
  have hf : IsSmoothMap P S f := smooth_comp Φ.contDiff_toFun (smooth_open_inclusion hW₀)
  have hg : IsSmoothMap U₀ S g :=
    smooth_comp (f := fun y => (y,z)) (g := f) (smooth_baseSlice G hP z) hf
  obtain ⟨c, hc, hxc⟩ := P.smoothStructure.property.1.1 (x,z)
  obtain ⟨t, ht, hxt⟩ := S.smoothStructure.property.1.1 (g x)
  obtain ⟨K⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists P
  let j : TangentIndex S := ⟨t, ht⟩
  have hj : g x ∈ B.baseSet j := (V.source.realization.baseSet j).symm ▸ hxt
  let M y := SmoothManifolds.ConstantRankBundles.morphismMatrix A B V.inclusion i j (g y)
  have hM : VectorSmoothAt U₀.smoothStructure.val M x :=
    (SmoothManifolds.ConstantRankBundles.morphismMatrix_smoothAt
      A B V.inclusion i j (g x) hx hj).comp S.smoothStructure.property.1.1 (hg x)
  have hMx : Function.Injective (M x) := by
    intro v v' e
    change _ = _ at e
    have eq₁ := SmoothManifolds.ConstantRankBundles.morphismMatrix_apply
      A B V.inclusion i j (g x) hx hj v
    have eq₂ := SmoothManifolds.ConstantRankBundles.morphismMatrix_apply
      A B V.inclusion i j (g x) hx hj v'
    exact (A.fiberCoordinates i (g x) hx).symm.injective
      ((V.exact (g x)).1 ((B.fiberCoordinates j (g x) hj).injective
        (eq₁.symm.trans (e.trans eq₂))))
  let d y :=
    if hy : (y,z) ∈ c.source then K.equiv c hc (y,z) hy
      (differentialValue G.manifold P (fun q => (y,q)) (smooth_pairSlice G hP y) z w)
    else 0
  have hd : VectorSmoothAt U₀.smoothStructure.val d x :=
    product_slice_coordinates G hP K G.tangent.tangent.fiberCoordinates z x w c hc hxc
  let J y := chartDerivative c t f (y,z)
  have hJ : VectorSmoothAt U₀.smoothStructure.val J x :=
    (SmoothManifolds.Tensors.chartDerivative_smoothAt P S f hf c t
      hc ht (x,z) hxc hxt).comp P.smoothStructure.property.1.1 (smooth_baseSlice G hP z x)
  apply smooth_of_injective_equation hM hMx (w := fun y => J y (d y)) (hJ.clm_apply hd)
  have hopen : IsOpen (A.baseSet i) :=
    A.trivialization_baseSet i ▸ (A.trivialization i).open_baseSet
  filter_upwards [(hg x).1.preimage_mem_nhds (hopen.mem_nhds hx),
    (hg x).1.preimage_mem_nhds (t.open_source.mem_nhds hxt),
    (smooth_baseSlice G hP z x).1.preimage_mem_nhds (c.open_source.mem_nhds hxc)]
    with y hy hyt hyc
  change g y ∈ A.baseSet i at hy
  change g y ∈ t.source at hyt
  change (y,z) ∈ c.source at hyc
  have hyj : g y ∈ B.baseSet j := (V.source.realization.baseSet j).symm ▸ hyt
  change M y (if hy : g y ∈ A.baseSet i then A.fiberCoordinates i (g y) hy (L y z w)
    else 0) = J y (d y)
  rw [dite_eq_left hy]
  have eq₁ := SmoothManifolds.ConstantRankBundles.morphismMatrix_apply
    A B V.inclusion i j (g y) hy hyj (A.fiberCoordinates i (g y) hy (L y z w))
  change M y _ = _ at eq₁
  rw [eq₁, LinearEquiv.symm_apply_apply, V.inclusion_eq]
  change B.fiberCoordinates j (g y) hyj (L y z w).val = _
  have eq₂ := V.source.realization.coordinates j (g y) hyt (L y z w).val
  change B.fiberCoordinates j (g y) hyj (L y z w).val = _ at eq₂
  rw [eq₂, hL]
  have hchain := differentialComp Geo06.TangentDifferential.differential_comp_eq
    G.manifold P S (fun q => (y,q)) f (smooth_pairSlice G hP y) hf
    (smooth_slice G hP Φ hW₀ y) z
  let vP := differentialValue G.manifold P (fun q => (y,q)) (smooth_pairSlice G hP y) z w
  have hchain' : differentialValue P S f hf (y,z) vP =
      differentialValue G.manifold S (fun q => (Φ.toEquiv (y,q)).val)
        (smooth_slice G hP Φ hW₀ y) z w :=
    LinearMap.congr_fun hchain w
  let C := V.source.tangent.fiberCoordinates
  exact (congrArg (C.equiv t ht (g y) hyt) hchain'.symm).trans
    ((chartDifferential_apply K C f hf hc ht (y,z) hyc hyt vP).trans
      (by simp only [J, d, dite_eq_left hyc, vP]))

private theorem exterior_ray_map_inverse {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (r : ℕ) (A : X ≃ₗ[ℝ] Y)
    (ρ : Module.Ray ℝ (⋀[ℝ]^r X)) :
    Module.Ray.map (exteriorEquiv r A.symm) (Module.Ray.map (exteriorEquiv r A) ρ) = ρ := by
  rw [← exterior_ray_map_trans, LinearEquiv.self_trans_symm]
  have h : exteriorEquiv r (LinearEquiv.refl ℝ X) = LinearEquiv.refl ℝ (⋀[ℝ]^r X) := by
    apply LinearEquiv.ext
    intro v
    exact LinearMap.congr_fun exteriorPower.map_id v
  rw [h, Module.Ray.map_refl, Equiv.refl_apply]

open Geo06.SmoothBundleOperations (columnOperator columnOperator_smooth columnOperator_single)

/-- In a fixed determinant line, a smoothly varying nonzero representative
has a locally constant positive ray. -/
private theorem model_ray_eventually_constant
    {d r : ℕ} {a : ModelKind} {X : Type*} [TopologicalSpace X]
    {A : Set (ModelChart d a X)} {x : X} {D : Set X}
    (hD : D ∈ 𝓝 x)
    (K : ∀ y ∈ D, Euclidean r ≃ₗ[ℝ] Euclidean r)
    (ρ : Module.Ray ℝ (⋀[ℝ]^r (Euclidean r)))
    (M : X → Euclidean r →L[ℝ] Euclidean r)
    (hM : VectorSmoothAt A M x)
    (hK : ∀ y (hy : y ∈ D), (M y).toLinearMap = (K y hy).toLinearMap) :
    let τ (y : X) := if hy : y ∈ D then
      Module.Ray.map (exteriorEquiv r (K y hy)) ρ else ρ
    ∀ᶠ y in 𝓝 x, τ y = τ x := by
  let τ (y : X) := if hy : y ∈ D then
    Module.Ray.map (exteriorEquiv r (K y hy)) ρ else ρ
  let v := ρ.someVector
  let F y := exteriorPower.map r (M y).toLinearMap v
  change ∀ᶠ y in 𝓝 x, τ y = τ x
  apply eventually_eq_ray_of_positive (modelLine r) F τ (continuousAt_modelLine_map hM v)
  filter_upwards [hD] with y hy
  have he : F y = exteriorEquiv r (K y hy) v := by
    change exteriorPower.map r (M y).toLinearMap v =
      exteriorPower.map r (K y hy).toLinearMap v
    rw [hK y hy]
  have hn : F y ≠ 0 := by
    rw [he]
    exact (exteriorEquiv r (K y hy)).map_ne_zero_iff.mpr ρ.someVector_ne_zero
  refine ⟨hn, ?_⟩
  rw [show τ y = Module.Ray.map (exteriorEquiv r (K y hy)) ρ from dite_eq_left hy]
  calc
    rayOfNeZero ℝ (F y) hn =
        rayOfNeZero ℝ (exteriorEquiv r (K y hy) v)
          ((exteriorEquiv r (K y hy)).map_ne_zero_iff.mpr ρ.someVector_ne_zero) :=
      (ray_eq_iff _ _).mpr (by rw [he])
    _ = Module.Ray.map (exteriorEquiv r (K y hy)) ρ := by
      rw [← Module.Ray.map_apply (exteriorEquiv r (K y hy)) v ρ.someVector_ne_zero,
        Module.Ray.someVector_ray]

private theorem exterior_ray_compare {X Y D : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup D] [Module ℝ D] (r : ℕ)
    (C₀ : X ≃ₗ[ℝ] D) (L : X ≃ₗ[ℝ] Y) (C : Y ≃ₗ[ℝ] D)
    (ρ : Module.Ray ℝ (⋀[ℝ]^r X)) (σ : Module.Ray ℝ (⋀[ℝ]^r Y)) :
    Module.Ray.map (exteriorEquiv r L) ρ = σ ↔
      Module.Ray.map (exteriorEquiv r ((C₀.symm.trans L).trans C))
        (Module.Ray.map (exteriorEquiv r C₀) ρ) =
          Module.Ray.map (exteriorEquiv r C) σ := by
  rw [exterior_ray_map_trans, exterior_ray_map_trans, exterior_ray_map_inverse]
  exact (Module.Ray.map (exteriorEquiv r C)).injective.eq_iff.symm

set_option maxHeartbeats 900000 in
private theorem slice_orientation_locallyConstant
    (hW₀ : W₀.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW))
    (o : VerticalOrientation V)
    (L : ∀ (y : U) (z : fiber p b), TangentSpace G.manifold z ≃ₗ[ℝ]
      verticalSpace S T p hp (Φ.toEquiv (y,z)).val)
    (hL : ∀ y z w, (L y z w).val =
      differentialValue G.manifold S (fun q => (Φ.toEquiv (y,q)).val)
        (smooth_slice G hP Φ hW₀ y) z w)
    (z : fiber p b) :
    IsLocallyConstant (fun y : U =>
      Module.Ray.map (exteriorEquiv (m - n) (L y z)) (fiberRay G o z) =
        o.val (Φ.toEquiv (y,z)).val) := by
  classical
  let r := m - n
  letI := V.space.topology
  let A := V.space.bundle
  let f : U × fiber p b → E := fun q => (Φ.toEquiv q).val
  let g : U → E := fun y => f (y,z)
  have hf : IsSmoothMap P S f := smooth_comp Φ.contDiff_toFun (smooth_open_inclusion hW₀)
  have hg : IsSmoothMap U₀ S g :=
    smooth_comp (f := fun y => (y,z)) (g := f) (smooth_baseSlice G hP z) hf
  let test (y : U) : Prop :=
    Module.Ray.map (exteriorEquiv r (L y z)) (fiberRay G o z) = o.val (g y)
  change IsLocallyConstant test
  refine (IsLocallyConstant.iff_eventually_eq test).mpr (fun x => ?_)
  obtain ⟨i, hi⟩ := A.covers (g x)
  obtain ⟨t, ht, hzt⟩ := G.manifold.smoothStructure.property.1.1 z
  let C₀ := G.tangent.tangent.fiberCoordinates.equiv t ht z hzt
  let ρ := Module.Ray.map (exteriorEquiv r C₀) (fiberRay G o z)
  let K (y : U) (hy : g y ∈ A.baseSet i) : Euclidean r ≃ₗ[ℝ] Euclidean r :=
    (C₀.symm.trans (L y z)).trans (A.fiberCoordinates i (g y) hy)
  let col (y : U) (j : Fin r) :=
    if hy : g y ∈ A.baseSet i then K y hy (Pi.single j 1) else 0
  let M y := columnOperator (col y)
  have hcol (j : Fin r) : VectorSmoothAt U₀.smoothStructure.val (fun y => col y j) x := by
    let w : TangentSpace G.manifold z := C₀.symm (Pi.single j 1)
    have hw := vertical_slice_coordinates (hW := hW) G hP Φ hW₀ L hL z x w i hi
    apply hw.congr
    filter_upwards [] with y
    by_cases hy : g y ∈ A.baseSet i
    · change (if h : g y ∈ A.baseSet i then
        A.fiberCoordinates i (g y) h (L y z w) else 0) = col y j
      simp only [col, dite_eq_left hy]
      rfl
    · change (if h : g y ∈ A.baseSet i then
        A.fiberCoordinates i (g y) h (L y z w) else 0) = col y j
      simp only [col, dite_eq_right hy]
  have hM : VectorSmoothAt U₀.smoothStructure.val M x :=
    columnOperator_smooth hcol
  have hMk (y : U) (hy : g y ∈ A.baseSet i) : (M y).toLinearMap = (K y hy).toLinearMap := by
    apply (Pi.basisFun ℝ (Fin r)).ext
    intro j
    rw [Pi.basisFun_apply]
    change M y (Pi.single j 1) = K y hy (Pi.single j 1)
    simp only [M, columnOperator_single, col, dite_eq_left hy]
  let τ (y : U) := if hy : g y ∈ A.baseSet i then
    Module.Ray.map (exteriorEquiv r (K y hy)) ρ else ρ
  have hopen : IsOpen (A.baseSet i) :=
    A.trivialization_baseSet i ▸ (A.trivialization i).open_baseSet
  have hnear : {y : U | g y ∈ A.baseSet i} ∈ 𝓝 x :=
    (hg x).1.preimage_mem_nhds (hopen.mem_nhds hi)
  have htau : ∀ᶠ y in 𝓝 x, τ y = τ x :=
    model_ray_eventually_constant hnear K ρ M hM hMk
  let σ (q : A.baseSet i) :=
    Module.Ray.map (exteriorEquiv r (A.fiberCoordinates i q.val q.property)) (o.val q.val)
  have hσ : IsLocallyConstant σ := o.property i
  let q₀ : A.baseSet i := ⟨g x, hi⟩
  have hΩ := hopen.isOpenMap_subtype_val _ (hσ.isOpen_fiber (σ q₀))
  have hxΩ : g x ∈ Subtype.val '' {q : A.baseSet i | σ q = σ q₀} := ⟨q₀, rfl, rfl⟩
  have hσnear : ∀ᶠ y in 𝓝 x, ∃ hy : g y ∈ A.baseSet i, σ ⟨g y, hy⟩ = σ q₀ := by
    filter_upwards [(hg x).1.preimage_mem_nhds (hΩ.mem_nhds hxΩ)] with y hy
    obtain ⟨q, hq, hq'⟩ := hy
    exact ⟨hq' ▸ q.property, (congrArg σ (Subtype.ext hq')).symm.trans hq⟩
  have hcompare (y : U) (hy : g y ∈ A.baseSet i) :
      (Module.Ray.map (exteriorEquiv r (L y z)) (fiberRay G o z) = o.val (g y)) ↔
        τ y = σ ⟨g y, hy⟩ := by
    have h := exterior_ray_compare r C₀ (L y z) (A.fiberCoordinates i (g y) hy)
      (fiberRay G o z) (o.val (g y))
    simpa only [τ, dite_eq_left hy, K, ρ, σ] using h
  filter_upwards [htau, hσnear] with y hτ hy
  obtain ⟨hi', hσ'⟩ := hy
  apply propext
  exact (hcompare y hi').trans
    ((⟨fun h => hτ.symm.trans (h.trans hσ'), fun h => hτ.trans (h.trans hσ'.symm)⟩ :
        (τ y = σ ⟨g y, hi'⟩) ↔ τ x = σ q₀).trans (hcompare x hi).symm)

set_option maxHeartbeats 250000 in
set_option backward.isDefEq.respectTransparency false in
private theorem inclusion_carries_vertical_ray
    {f : fiber p b → E} (hf : IsSmoothMap G.manifold S f)
    (he : f = Subtype.val) (o : VerticalOrientation V)
    (L : ∀ z : fiber p b, TangentSpace G.manifold z ≃ₗ[ℝ] verticalSpace S T p hp (f z))
    (hL : ∀ z w, (L z w).val = differentialValue G.manifold S f hf z w) (z : fiber p b) :
    Module.Ray.map (exteriorEquiv (m - n) (L z)) (fiberRay G o z) = o.val (f z) := by
  subst f
  have hl : L z = G.tangent.equiv z := by
    apply LinearEquiv.ext
    intro w
    exact Subtype.ext ((hL z w).trans (G.tangent.equiv_eq z w).symm)
  let e : TangentSpace G.manifold z ≃ₗ[ℝ] verticalSpace S T p hp z.val := G.tangent.equiv z
  let ρ := o.val z.val
  let F (J : TangentSpace G.manifold z ≃ₗ[ℝ] verticalSpace S T p hp z.val) :=
    Module.Ray.map (@exteriorEquiv (TangentSpace G.manifold z)
      (verticalSpace S T p hp z.val) _ _ _ _ (m - n) J)
      (Module.Ray.map (@exteriorEquiv (verticalSpace S T p hp z.val)
        (TangentSpace G.manifold z) _ _ _ _ (m - n) e.symm) ρ)
  change F (L z) = ρ
  have h₁ : F (L z) = F e := congrArg F hl
  have h₂ : F e = ρ := by
    have hi := @exterior_ray_map_inverse
      (verticalSpace S T p hp z.val) (TangentSpace G.manifold z) _ _ _ _ (m - n) e.symm ρ
    simp only [LinearEquiv.symm_symm] at hi
    exact hi
  exact h₁.trans h₂

end Slices

theorem oriented_slices : oriented_slicesType.{u} := by
  classical
  intro m n a k l E B _ _ S T p hp V b G o H U _hU hb hW U₀ W₀ hconn _hU₀ hW₀
    P hP Φ hΦ hcenter
  let f (x : U) (z : fiber p b) : E := (Φ.toEquiv (x,z)).val
  have hf (x : U) : IsSmoothMap G.manifold S (f x) := smooth_slice G hP Φ hW₀ x
  have hex := slice_tangent G hP Φ hW₀ hΦ H
  let L (x : U) (z : fiber p b) : TangentSpace G.manifold z ≃ₗ[ℝ] verticalSpace S T p hp (f x z) :=
    Classical.choose (hex x z)
  have hL (x : U) (z : fiber p b) (w : TangentSpace G.manifold z) :
      (L x z w).val = differentialValue G.manifold S (f x) (hf x) z w :=
    Classical.choose_spec (hex x z) w
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hconn.2
  let x₀ : U := ⟨b, hb⟩
  have center : f x₀ = Subtype.val := funext fun z => hcenter (x₀,z) rfl
  intro x
  refine ⟨hf x, fun z => ⟨L x z, hL x z, ?_⟩⟩
  let test (y : U) : Prop :=
    Module.Ray.map (exteriorEquiv (m - n) (L y z)) (fiberRay G o z) = o.val (f y z)
  have htest : IsLocallyConstant test :=
    slice_orientation_locallyConstant G hP Φ hW₀ o L hL z
  have he : test x = test x₀ :=
    htest.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ x₀)
  have hc : test x₀ := inclusion_carries_vertical_ray G (hf x₀) center o (L x₀) (hL x₀) z
  exact he.mpr hc

end Geo06.FiberStokesCenteredProductOrientation
