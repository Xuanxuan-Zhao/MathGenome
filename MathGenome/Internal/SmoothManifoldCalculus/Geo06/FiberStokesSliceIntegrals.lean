import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesSliceIntegrals
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormPullback
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrdinaryStokes
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesProductCharts
/-! Intrinsic fixed-slice evaluation and Stokes for the product calculation of D04.05. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace Geo06.FiberStokesSliceIntegrals

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.BoundaryOrientationData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.OrientationData
  SmoothManifolds.OrientationProductData SmoothManifolds.LocalIntegrationData
open Specs.Geo06.FiberStokesSliceIntegrals
open Specs.Geo06.FiberStokesProductCharts
open Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.VerticalBundle
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Set

universe u

open private exterior_ray_map_trans from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral

section ProductSlices

variable {m n r : ℕ} {a b c : ModelKind} {U K : Type u}
  [TopologicalSpace U] [TopologicalSpace K]
  {S : SmoothManifold n a U} {T : SmoothManifold r b K}
  {P : SmoothManifold m c (U × K)}
  {hf : IsSmoothMap P S Prod.fst} {hg : IsSmoothMap P T Prod.snd}
  {V : VerticalTangentBundle P S Prod.fst hf}

private abbrev sliceEquiv (y : U) : K ≃ fiber (Prod.fst : U × K → U) y where
  toFun z := ⟨(y, z), rfl⟩
  invFun x := x.val.2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext x.property.symm rfl)

private def sliceDiffeomorph (y : U) (G : FiberGeometry V y)
    (hSlice : IsSmoothMap T P (fun z => (y, z))) :
    Diffeomorph T.smoothStructure.val G.manifold.smoothStructure.val where
  toEquiv := sliceEquiv y
  contDiff_toFun := (G.smoothness T (sliceEquiv y)).2 hSlice
  contDiff_invFun := by
    intro x
    exact SmoothManifolds.manifoldContDiffAt_comp P.smoothStructure.property.1.1
      (G.tangent.inclusion_smooth x) (hg x.val)

/-- Passing from the smooth slice to the canonical fiber sends its tangent
vectors to vertical vectors whose second projection is the original vector. -/
private theorem slice_differential_snd (y : U) (G : FiberGeometry V y)
    (hSlice : IsSmoothMap T P (fun z => (y, z)))
    (A : ∀ z, TangentSpace T z ≃ₗ[ℝ] TangentSpace G.manifold (sliceEquiv y z))
    (hA : ∀ z, IsDifferential T G.manifold (sliceEquiv y) z (A z).toLinearMap)
    (z : K) (w : TangentSpace T z) :
    differentialValue P T Prod.snd hg (y, z)
        ((G.tangent.equiv (sliceEquiv y z) (A z w)).val) = w := by
  let f := sliceDiffeomorph (hg := hg) y G hSlice
  obtain ⟨hcomp, hchain⟩ := Geo06.TangentDifferential.differential_comp_eq T G.manifold P
    f.toEquiv Subtype.val f.contDiff_toFun G.tangent.inclusion_smooth z
  obtain ⟨hsnd, hsndeq⟩ := Geo06.TangentDifferential.differential_comp_eq T P T
    (Subtype.val ∘ f.toEquiv) Prod.snd hcomp hg z
  obtain ⟨hid, hidd⟩ := Geo06.TangentDifferential.differential_id_eq T z
  have hdiff : differentialValue T G.manifold f.toEquiv f.contDiff_toFun z =
      (A z).toLinearMap :=
    (SmoothManifolds.differential_exists T G.manifold f.toEquiv f.contDiff_toFun z).unique
      (Geo06.TangentDifferential.differential_spec T G.manifold f.toEquiv f.contDiff_toFun z)
      (hA z)
  have hresult := LinearMap.congr_fun hidd w
  change differentialValue T T (Prod.snd ∘ (Subtype.val ∘ f.toEquiv)) hsnd z w = w
    at hresult
  rw [hsndeq, hchain, hdiff] at hresult
  rw [G.tangent.equiv_eq]
  exact hresult

private theorem slice_differential_eq (y : U) (G : FiberGeometry V y)
    (hSlice : IsSmoothMap T P (fun z => (y, z)))
    (A : ∀ z, TangentSpace T z →ₗ[ℝ] TangentSpace G.manifold (sliceEquiv y z))
    (hA : ∀ z, IsDifferential T G.manifold (sliceEquiv y) z (A z))
    (z : K) (w : TangentSpace T z) :
    differentialValue T P (fun z => (y, z)) hSlice z w =
      (G.tangent.equiv (sliceEquiv y z) (A z w)).val := by
  let hF := (G.smoothness T (sliceEquiv y)).2 hSlice
  obtain ⟨hcomp, hchain⟩ := Geo06.TangentDifferential.differential_comp_eq T G.manifold P
    (sliceEquiv y) Subtype.val hF G.tangent.inclusion_smooth z
  have hdiff : differentialValue T G.manifold (sliceEquiv y) hF z =
      A z :=
    (SmoothManifolds.differential_exists T G.manifold (sliceEquiv y) hF z).unique
      (Geo06.TangentDifferential.differential_spec T G.manifold (sliceEquiv y) hF z)
      (hA z)
  rw [G.tangent.equiv_eq]
  exact LinearMap.congr_fun (hchain.trans (congrArg _ hdiff)) w

private theorem exterior_ray_transport_back {X Y Z : Type u}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (k : ℕ) (E : X ≃ₗ[ℝ] Y) (G : Z ≃ₗ[ℝ] X) (A : Y ≃ₗ[ℝ] Z)
    (h : ∀ w, E (G (A w)) = w) (ρ : Module.Ray ℝ (⋀[ℝ]^k X)) :
    Module.Ray.map (exteriorEquiv k A) (Module.Ray.map (exteriorEquiv k E) ρ) =
      Module.Ray.map (exteriorEquiv k G.symm) ρ := by
  have he : E.trans A = G.symm := by
    apply LinearEquiv.ext
    intro v
    apply G.injective
    apply E.injective
    change E (G (A (E v))) = E (G (G.symm v))
    rw [h, G.apply_symm_apply]
  rw [← exterior_ray_map_trans, he]

set_option maxHeartbeats 750000 in
private theorem slice_orientation_sign
    {R : SmoothManifold (m - n) b K} {hsnd : IsSmoothMap P R Prod.snd}
    (q : VerticalOrientation V) (o : Orientation R)
    (hOri : ∀ z : U × K,
      ∃ E : ↥(verticalSpace P S Prod.fst hf z) ≃ₗ[ℝ] TangentSpace R z.2,
        (∀ w, E w = differentialValue P R Prod.snd hsnd z w.val) ∧
        Module.Ray.map (exteriorEquiv (m - n) E) (q.val z) = o.val z.2)
    (y : U) (G : FiberGeometry V y) (hSlice : IsSmoothMap R P (fun z => (y, z)))
    (A : ∀ z, TangentSpace R z ≃ₗ[ℝ] TangentSpace G.manifold (sliceEquiv y z))
    (hA : ∀ z, IsDifferential R G.manifold (sliceEquiv y) z (A z).toLinearMap)
    (oG : Orientation G.manifold) (hoG : oG.val = fiberRay G q)
    (z : K) : orientationSign (f := sliceEquiv y) o oG A z = true := by
  let x := sliceEquiv y z
  obtain ⟨E, hE, hRay⟩ := hOri x.val
  let E' : ↥(verticalSpace P S Prod.fst hf x.val) ≃ₗ[ℝ] TangentSpace R z := E
  let A' : TangentSpace R z ≃ₗ[ℝ] TangentSpace G.manifold x := A z
  have hProj (w : TangentSpace R z) : E' (G.tangent.equiv x (A' w)) = w := by
    change E (G.tangent.equiv x (A' w)) = w
    rw [hE]
    exact slice_differential_snd (hg := hsnd) y G hSlice A hA z w
  have hTransport := exterior_ray_transport_back
    (X := ↥(verticalSpace P S Prod.fst hf x.val)) (Y := TangentSpace R z)
    (Z := TangentSpace G.manifold x) (m - n) E' (G.tangent.equiv x) A' hProj (q.val x.val)
  have hRay' : Module.Ray.map (exteriorEquiv (m - n) E') (q.val x.val) = o.val z := hRay
  have hRight : Module.Ray.map (exteriorEquiv (m - n) (G.tangent.equiv x).symm) (q.val x.val) =
      oG.val x := by
    change fiberRay G q x = oG.val x
    rw [hoG]
  have he : Module.Ray.map (exteriorEquiv (m - n) A') (o.val z) = oG.val x := by
    rw [← hRay', hTransport]
    exact hRight
  unfold orientationSign
  have hDet : Module.Ray.map (determinantMap (m - n) (A z)) (o.val z) =
      oG.val (sliceEquiv y z) := by
    change Module.Ray.map (exteriorEquiv (m - n) A') (o.val z) = oG.val x
    exact he
  rw [ite_eq_left hDet]

/-- The intrinsic pushforward on a product is evaluation in base-first order
on the fixed second factor, integrated with its own orientation. The map
on vertical arguments is the tangent map of the slice inclusion. -/
private theorem product_integral_evaluation_at_rank
    {R : SmoothManifold (m - n) b K} {hsnd : IsSmoothMap P R Prod.snd}
    (H : IsFiberSubmersion P S Prod.fst) (q : VerticalOrientation V) (o : Orientation R)
    (hOri : ∀ z : U × K,
      ∃ E : ↥(verticalSpace P S Prod.fst hf z) ≃ₗ[ℝ] TangentSpace R z.2,
        (∀ w, E w = differentialValue P R Prod.snd hsnd z w.val) ∧
        Module.Ray.map (exteriorEquiv (m - n) E) (q.val z) = o.val z.2)
    (y : U) (hSlice : IsSmoothMap R P (fun z => (y, z)))
    {l : ℕ} (ω : Field P (l + (m - n))) (hω : IsRegularField V.source ⊤ _ ω)
    (v : Fin l → TangentSpace S y) (L : ∀ z : K, Fin l → TangentSpace P (y, z))
    (hL : ∀ z i, differentialValue P S Prod.fst hf (y, z) (L z i) = v i) :
    ∃ ξ : CompactTopForm R,
      (∀ (z : K) (w : Fin (m - n) → TangentSpace R z),
        evaluate (TangentSpace R z) (m - n) (ξ.field z) w =
          evaluate (TangentSpace P (y, z)) (l + (m - n)) (ω (y, z))
            (Fin.append (L z) (fun j => differentialValue R P (fun z => (y, z)) hSlice z (w j)))) ∧
      evaluate (TangentSpace S y) l (fiberIntegralInDegree q ω y) v =
        Specs.Geo06.OrientedIntegration.integralValue o ξ := by
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hf H V y
  obtain ⟨oG, η, hoG, hη, _⟩ :=
    (Geo06.OrientedFiberIntegral.fiber_integral_spec q H ω hω).1 y G v
  let f := sliceDiffeomorph (hg := hsnd) y G hSlice
  obtain ⟨A, hA, _⟩ := Geo06.OrientedIntegration.diffeomorphism_differential R G.manifold f
  have hSign : ∀ z, orientationSign o oG A z = true := fun z =>
    slice_orientation_sign q o hOri y G hSlice A hA oG hoG z
  obtain ⟨ξ, hξ, hInt⟩ := Geo06.OrientedFiberIntegral.fiber_integral_substitution q H ω hω
    y G v oG η hoG hη R f o A hA hSign
  refine ⟨ξ, ?_, hInt⟩
  intro z w
  rw [hξ]
  let x := sliceEquiv y z
  let df := fun z => (A z).toLinearMap
  refine (Geo06.FormPullback.pullback_apply R G.manifold f.toEquiv df (m - n)
    η.field z w).trans ?_
  have hlift (i : Fin l) : fiberDifferential (hp := hf) x (L z i) = v i := hL z i
  refine (hη x (L z) (fun j => A z (w j)) hlift).trans ?_
  congr 1
  funext j
  refine Fin.addCases (m := l) (n := m - n) (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]
    exact (slice_differential_eq y G hSlice (fun z => (A z).toLinearMap) hA z (w i)).symm

end ProductSlices

theorem product_integral_evaluation_conditional : product_integral_evaluationType.{u} := by
  intro m n r l a b c U K _ _ S T P hf hg V hr H q o hOri y hSlice ω hω v L hL
  subst r
  exact product_integral_evaluation_at_rank H q o hOri y hSlice ω hω v L hL

section ContractedForms

open SmoothManifolds.ModelData SmoothManifolds.TangentBundleData
  SmoothManifolds.BundleData SmoothManifolds.ExteriorDerivativeResults Filter
open scoped Topology

open private insertHorizontal fiber_frame_smooth_at evaluation_smooth_along from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral

set_option linter.style.haveILetI false in
/-- Contract with a specified smooth tuple along the slice, then restrict
the remaining slots to the intrinsic fiber. The degree can be one below
the fiber dimension, as needed to apply ordinary Stokes to its derivative. -/
private theorem exists_regular_contracted_intrinsic_fiber_form
    {m n l d : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    {y : B} (G : FiberGeometry V y)
    (ω : Field S (l + d)) (hω : IsRegularField V.source ⊤ _ ω)
    (L : ∀ x : fiber p y, Fin l → TangentSpace S x.val)
    (hL : letI := V.source.realization.space.topology
      ∀ i, IsSmoothMap G.manifold V.source.realization.space.bundle.totalManifold
        (fun x => ⟨x.val, L x i⟩)) :
    ∃ η : Field G.manifold d,
      (∀ (x : fiber p y) (w : Fin d → TangentSpace G.manifold x),
        evaluate (TangentSpace G.manifold x) d (η x) w =
          evaluate (TangentSpace S x.val) (l + d) (ω x.val)
            (Fin.append (L x) (fun j => (G.tangent.equiv x (w j)).val))) ∧
      ∀ C : CotangentBundle G.manifold, IsRegularField C ⊤ d η := by
  classical
  letI := V.source.realization.space.topology
  obtain ⟨C₀, _, _⟩ := Geo06.ExteriorDerivative.exists_smooth_calculus G.manifold
  let M (x : fiber p y) : TangentSpace G.manifold x →ₗ[ℝ] TangentSpace S x.val :=
    (verticalSpace S T p hp x.val).subtype.comp (G.tangent.equiv x).toLinearMap
  let A (x : fiber p y) : AlternatingMap ℝ (TangentSpace G.manifold x) ℝ (Fin d) :=
    (insertHorizontal (evaluate (TangentSpace S x.val) (l + d) (ω x.val)) (L x)).compLinearMap (M x)
  choose η hη using fun x => (Geo06.DifferentialForms.fiber_evaluation_bijective C₀ x d).surjective (A x)
  have hval (x : fiber p y) (w : Fin d → TangentSpace G.manifold x) :
      evaluate (TangentSpace G.manifold x) d (η x) w =
        evaluate (TangentSpace S x.val) (l + d) (ω x.val)
          (Fin.append (L x) (fun j => (G.tangent.equiv x (w j)).val)) :=
    DFunLike.congr_fun (hη x) w
  refine ⟨η, hval, ?_⟩
  intro C c hc
  apply (locallySmoothAlong_chart_iff c hc _).mpr
  intro x
  apply Geo06.SmoothBundleOperations.VectorSmoothAt.pi
  intro I
  let r := m - n
  let vI (i : Fin d) : Euclidean r := Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I i) 1
  choose w hw hwsm using fun i => fiber_frame_smooth_at G C c hc x (vI i)
  let W (z : fiber p y) := Fin.append (L z) (fun j => (G.tangent.equiv z (w j z)).val)
  have hW : ∀ i, ManifoldSmoothAt G.manifold.smoothStructure.val
      V.source.realization.space.bundle.totalManifold.smoothStructure.val
      (fun z => ⟨z.val, W z i⟩) x.val := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [W, Fin.append_left] using hL j x.val
    · simpa only [W, Fin.append_right] using hwsm j
  have hv := evaluation_smooth_along G.manifold Subtype.val G.tangent.inclusion_smooth
    V.source ω hω x.val W hW
  have hv' := vectorSmoothAt_restrict G.manifold.smoothStructure.val c.source c.open_source _ x hv
  apply Geo06.SmoothBundleOperations.VectorSmoothAt.congr hv'
  apply Eventually.of_forall
  intro z
  change evaluate (TangentSpace S z.val.val) (l + d) (ω z.val.val) (W z.val) =
    coefficients C d c hc η z I
  rw [Geo06.DifferentialForms.coefficients_evaluate]
  unfold W
  rw [← hval z.val (fun j => w j z.val)]
  simp only [hw _ z.val z.property, vI, r]

end ContractedForms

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

private theorem smooth_product_slice_aux
    {m n : ℕ} {a b c : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {M : SmoothManifold m a X} {N : SmoothManifold n b Y}
    {P : SmoothManifold (m + n) c (X × Y)}
    (hP : IsSmoothProduct M N P) (x : X) :
    IsSmoothMap N P (fun y => (x, y)) :=
  hP.2.2.1 N (fun _ => x) id (smooth_const N M x)
    (SmoothManifolds.manifoldContDiff_id _ _ N.smoothStructure.property.1)

theorem smooth_product_slice_conditional : smooth_product_sliceType.{u} :=
  @smooth_product_slice_aux

set_option linter.style.haveILetI false in
theorem exists_regular_contracted_fiber_form_conditional :
    exists_regular_contracted_fiber_formType.{u} := by
  intro m n r l d a b c U K _ _ S T P hf hg V H y hSlice ω hω L hL
  letI := V.source.realization.space.topology
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hf H V y
  let f := sliceDiffeomorph (hg := hg) y G hSlice
  let L₀ (x : fiber (Prod.fst : U × K → U) y) (i : Fin l) : TangentSpace P x.val :=
    let hx : (y, x.val.2) = x.val := Prod.ext x.property.symm rfl
    cast (congrArg (TangentSpace P) hx) (L x.val.2 i)
  have hL₀ (i : Fin l) : IsSmoothMap G.manifold V.source.realization.space.bundle.totalManifold
      (fun x => ⟨x.val, L₀ x i⟩) := by
    have hcomp : IsSmoothMap G.manifold V.source.realization.space.bundle.totalManifold
        ((fun z => ⟨(y, z), L z i⟩) ∘ f.toEquiv.symm) := fun x =>
      SmoothManifolds.manifoldContDiffAt_comp T.smoothStructure.property.1.1
        (f.contDiff_invFun x) (hL i (f.toEquiv.symm x))
    have heq : ((fun z => (⟨(y, z), L z i⟩ :
        Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean m) (TangentSpace P))) ∘ f.toEquiv.symm) =
        (fun x => ⟨x.val, L₀ x i⟩) := by
      funext x
      obtain ⟨⟨u, z⟩, hu⟩ := x
      change u = y at hu
      subst u
      rfl
    exact heq ▸ hcomp
  obtain ⟨η₀, hη₀, hreg⟩ :=
    exists_regular_contracted_intrinsic_fiber_form G ω hω L₀ hL₀
  obtain ⟨C₀, _, _⟩ := Geo06.ExteriorDerivative.exists_smooth_calculus G.manifold
  let η := smoothPullbackValue T G.manifold f.toEquiv f.contDiff_toFun η₀
  refine ⟨η, ?_, ?_⟩
  · intro z w
    let df := differentialValue T G.manifold f.toEquiv f.contDiff_toFun
    have hDiff := Geo06.TangentDifferential.differential_spec T G.manifold f.toEquiv f.contDiff_toFun
    unfold η smoothPullbackValue
    rw [Geo06.FormPullback.pullback_apply]
    refine (hη₀ (sliceEquiv y z) (fun i => df z (w i))).trans ?_
    have hVertical (j : Fin d) :=
      slice_differential_eq y G hSlice df hDiff z (w j)
    congr 1
    funext j
    refine Fin.addCases (m := l) (n := d) (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]
      rfl
    · simp only [Fin.append_right]
      exact (hVertical i).symm
  · intro C
    exact Geo06.FormPullback.pullback_regular T G.manifold C C₀ f.toEquiv f.contDiff_toFun _
      (Geo06.TangentDifferential.differential_spec T G.manifold f.toEquiv f.contDiff_toFun)
      d ⊤ η₀ (hreg C₀)

section Boundary

variable {n r l : ℕ} {a b c d : ModelKind} {U K : Type u}
  [TopologicalSpace U] [TopologicalSpace K]
  {S : SmoothManifold n a U} {T : SmoothManifold (r + 1) b K}
  {D : SmoothManifold r .euclidean (intrinsicBoundary T)}
  {P : SmoothManifold (n + (r + 1)) c (U × K)}
  {Q : SmoothManifold (n + r) d (U × intrinsicBoundary T)}

private theorem boundary_contraction
    (productSpec : productTangentEquiv_specType.{u})
    (boundaryDiff : productBoundary_differential_coordinatesType.{u})
    (sliceDiff : product_slice_differentialType.{u})
    (hD : IsNaturalBoundary T D) (hP : IsSmoothProduct S T P)
    (hQ : IsSmoothProduct S D Q)
    (hι : IsSmoothMap Q P (fun z => (z.1, z.2.val))) (y : U)
    (hSlice : IsSmoothMap T P (fun z => (y, z)))
    (hSliceD : IsSmoothMap D Q (fun z => (y, z)))
    (ω : Field P (l + r)) (v : Fin l → TangentSpace S y)
    (L : ∀ z : K, Fin l → TangentSpace P (y, z))
    (hL : ∀ z i, productTangentEquiv hP (y, z) (L z i) = (v i, 0))
    (η : Field T r) (hη : IsSliceContraction hSlice ω L η) :
    IsSliceContraction hSliceD (smoothPullbackValue Q P (fun z => (z.1, z.2.val)) hι ω)
      (fun z i => (productTangentEquiv hQ (y, z)).symm (v i, 0))
      (smoothPullbackValue D T Subtype.val hD.1 η) := by
  obtain ⟨_, hVert⟩ := sliceDiff hP y
  obtain ⟨_, hVertD⟩ := sliceDiff hQ y
  intro z w
  let E := productTangentEquiv hP (y, z.val)
  let ED := productTangentEquiv hQ (y, z)
  let I := differentialValue Q P (fun z => (z.1, z.2.val)) hι (y, z)
  let J := differentialValue D T Subtype.val hD.1 z
  let A := differentialValue T P (fun z => (y, z)) hSlice z.val
  let AD := differentialValue D Q (fun z => (y, z)) hSliceD z
  have hSquare (a : TangentSpace Q (y, z)) :
      E (I a) = ((ED a).1, J (ED a).2) :=
    boundaryDiff hD hP hQ hι (y, z) E ED
      (productSpec hP (y, z.val)) (productSpec hQ (y, z)) a
  have hHorizontal (i : Fin l) : L z.val i = I (ED.symm (v i, 0)) := by
    apply E.injective
    rw [hSquare, ED.apply_symm_apply]
    simpa only [map_zero] using hL z.val i
  have hVertical (j : Fin r) : A (J (w j)) = I (AD (w j)) := by
    apply E.injective
    have hl : E (A (J (w j))) = (0, J (w j)) := hVert z.val (J (w j))
    have hr : ED (AD (w j)) = (0, w j) := hVertD z (w j)
    rw [hl, hSquare, hr]
  unfold smoothPullbackValue
  rw [Geo06.FormPullback.pullback_apply D T, Geo06.FormPullback.pullback_apply Q P]
  refine (hη z.val (fun j => J (w j))).trans ?_
  change evaluate _ _ _
      (Fin.append (L z.val) (fun j => A (J (w j)))) =
    evaluate _ _ _ (fun i => I (Fin.append (fun i => ED.symm (v i, 0))
      (fun j => AD (w j)) i))
  congr 1
  funext i
  refine Fin.addCases (m := l) (n := r) (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using hHorizontal j
  · simpa only [Fin.append_right] using hVertical j

end Boundary

theorem fixed_slice_stokes_conditional
    (productSpec : productTangentEquiv_specType.{u})
    (projectionCoords : product_projection_coordinatesType.{u})
    (boundaryDiff : productBoundary_differential_coordinatesType.{u})
    (sliceDiff : product_slice_differentialType.{u}) :
    fixed_slice_stokesType.{u} := by
  intro n r l a b c d U K _ _ _ S T D hD o oD hoD P Q hP hQ hι HP HQ V VD qD hqD
    C y hSlice ω hω v L hL hLs
  obtain ⟨η, hη, hηreg⟩ :=
    exists_regular_contracted_fiber_form_conditional (hg := hP.2.1) HP y hSlice ω hω L hLs
  have hη₁ : IsRegularField C 1 r η :=
    SmoothManifolds.ExteriorDerivativeResults.regularField_mono C r le_top (hηreg C)
  obtain ⟨β, βD, hβ, hβD, hStokes⟩ :=
    Geo06.OrdinaryStokes.stokes_on_natural_boundary T C o D hD oD hoD η hη₁
      (Geo06.OrdinaryStokes.compact_support T η)
  let ι : U × intrinsicBoundary T → U × K := fun z => (z.1, z.2.val)
  let hSliceD : IsSmoothMap D Q (fun z => (y, z)) := smooth_product_slice_conditional hQ y
  let LD (z : intrinsicBoundary T) (i : Fin l) : TangentSpace Q (y, z) :=
    (productTangentEquiv hQ (y, z)).symm (v i, 0)
  have hLD (z : intrinsicBoundary T) (i : Fin l) :
      differentialValue Q S Prod.fst hQ.1 (y, z) (LD z i) = v i := by
    let E := productTangentEquiv hQ (y, z)
    exact (projectionCoords hQ (y, z) E (productSpec hQ (y, z)) (LD z i)).1.symm.trans
      (congrArg Prod.fst (E.apply_symm_apply (v i, 0)))
  let ωD := smoothPullbackValue Q P ι hι ω
  have hωD : IsRegularField VD.source ⊤ (l + r) ωD :=
    Geo06.FormPullback.pullback_regular Q P VD.source V.source ι hι _
      (Geo06.TangentDifferential.differential_spec Q P ι hι) (l + r) ⊤ ω hω
  obtain ⟨ξ, hξ, hInt⟩ := product_integral_evaluation_conditional (hg := hQ.2.1)
    (Nat.add_sub_cancel_left n r) HQ qD oD hqD y hSliceD ωD hωD v LD hLD
  have hC := boundary_contraction productSpec boundaryDiff sliceDiff
    hD hP hQ hι y hSlice hSliceD ω v L hL η hη
  have hField : ξ.field = βD.field := by
    rw [hβD]
    obtain ⟨CD, _, _⟩ := Geo06.ExteriorDerivative.exists_smooth_calculus D
    funext z
    apply (Geo06.DifferentialForms.fiber_evaluation_bijective CD z r).injective
    apply AlternatingMap.ext
    intro w
    exact (hξ z w).trans (hC z w).symm
  have hEq : ξ = βD := by
    cases ξ
    cases βD
    cases hField
    rfl
  refine ⟨η, β, hη, hηreg, hβ, ?_⟩
  rw [hEq] at hInt
  exact hStokes.trans hInt.symm

end Geo06.FiberStokesSliceIntegrals

universe v8_closure_76feb3feba554cf6_u0
theorem _root_.«Geo06».«FiberStokesSliceIntegrals».«exists_regular_contracted_fiber_form» : _root_.«Specs».«Geo06».«FiberStokesSliceIntegrals».«exists_regular_contracted_fiber_formType».{v8_closure_76feb3feba554cf6_u0} :=
  @_root_.«Geo06».«FiberStokesSliceIntegrals».«exists_regular_contracted_fiber_form_conditional».{v8_closure_76feb3feba554cf6_u0}
theorem _root_.«Geo06».«FiberStokesSliceIntegrals».«fixed_slice_stokes» : _root_.«Specs».«Geo06».«FiberStokesSliceIntegrals».«fixed_slice_stokesType».{v8_closure_76feb3feba554cf6_u0} :=
  @_root_.«Geo06».«FiberStokesSliceIntegrals».«fixed_slice_stokes_conditional».{v8_closure_76feb3feba554cf6_u0} (@_root_.«Geo06».«FiberStokesProductCharts».«productTangentEquiv_spec».{v8_closure_76feb3feba554cf6_u0}) (@_root_.«Geo06».«FiberStokesProductCharts».«product_projection_coordinates».{v8_closure_76feb3feba554cf6_u0}) (@_root_.«Geo06».«FiberStokesProductCharts».«productBoundary_differential_coordinates».{v8_closure_76feb3feba554cf6_u0}) (@_root_.«Geo06».«FiberStokesProductCharts».«product_slice_differential».{v8_closure_76feb3feba554cf6_u0})
theorem _root_.«Geo06».«FiberStokesSliceIntegrals».«product_integral_evaluation» : _root_.«Specs».«Geo06».«FiberStokesSliceIntegrals».«product_integral_evaluationType».{v8_closure_76feb3feba554cf6_u0} :=
  @_root_.«Geo06».«FiberStokesSliceIntegrals».«product_integral_evaluation_conditional».{v8_closure_76feb3feba554cf6_u0}
theorem _root_.«Geo06».«FiberStokesSliceIntegrals».«smooth_product_slice» : _root_.«Specs».«Geo06».«FiberStokesSliceIntegrals».«smooth_product_sliceType».{v8_closure_76feb3feba554cf6_u0} :=
  @_root_.«Geo06».«FiberStokesSliceIntegrals».«smooth_product_slice_conditional».{v8_closure_76feb3feba554cf6_u0}
