import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberTrivializations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductOrientations
import Batteries.Tactic.OpenPrivate

/-! Orientation-compatible smooth identifications of the fibers of a proper submersion. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo06.OrientedFiberTrivializations

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.MapClassData SmoothManifolds.BoundaryData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.TangentBundleData SmoothManifolds.BundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.OrientationData
  SmoothManifolds.OrientationProductData
open Specs.Geo06.OrientedFiberTrivializations Specs.Geo06.OrientedFiberIntegral
  Specs.Geo06.VerticalBundle
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.EhresmannWithBoundary (HasLocalTrivialization)
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.TangentDifferential (differentialValue)
open Geo06.TangentDifferential (differential_spec differential_comp_eq differential_id_eq)
open Geo06.ProductOrientations (determinantMap_trans rayMap_trans
  coordinateRayTransport_locallyConstant determinantRay_eq_iff)
open Set Filter
open scoped Topology Classical

open private local_trivialization smooth_open_inclusion smooth_comp smooth_const
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
open private smooth_into_open from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SubmersionCoordinateTransport
open private continuousCoordinateDerivative eventually_eq_of_openSubtype from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductOrientations

universe u

section Family

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {y : B}

private theorem trivialization_of_geometry (H : IsFiberSubmersion S T p)
    (G : FiberGeometry V y) : HasLocalTrivialization S T p y G.manifold := by
  obtain ⟨D, hD, hsubD⟩ := H.boundary_submersion
  apply local_trivialization S T p hp H.base_boundary H.proper H.submersion D hD hsubD
    y G.manifold _ G.boundary
  refine ⟨⟨G.tangent.inclusion_smooth, fun x => ?_⟩, fun Q f hf => (G.smoothness Q f).mpr hf⟩
  intro v w he
  apply (G.tangent.equiv x).injective
  exact Subtype.ext ((G.tangent.equiv_eq x v).trans (he.trans (G.tangent.equiv_eq x w).symm))

variable {U : Set B} {R : SmoothManifold n b U} {k : ModelKind}
  {G : FiberGeometry V y} {P : SmoothManifold (n + (m - n)) k (U × fiber p y)}
  {W : SmoothManifold m a (p ⁻¹' U)}

private abbrev intoPreimage (t : U) (z : fiber p t.val) : p ⁻¹' U :=
  ⟨z.val, by
    change p z.val ∈ U
    rw [z.property]
    exact t.property⟩

private theorem intoPreimage_smooth {hW : IsOpen (p ⁻¹' U)}
    (hWs : W.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW))
    (t : U) (G' : FiberGeometry V t.val) :
    IsSmoothMap G'.manifold W (intoPreimage t) :=
  smooth_into_open hWs _ G'.tangent.inclusion_smooth

private def sliceEquiv
    (Φ : Diffeomorph P.smoothStructure.val W.smoothStructure.val)
    (hbase : ∀ w, p (Φ.toEquiv w).val = w.1.val) (t : U) :
    fiber p y ≃ fiber p t.val where
  toFun z := ⟨(Φ.toEquiv (t, z)).val, hbase (t, z)⟩
  invFun z := (Φ.toEquiv.symm (intoPreimage t z)).2
  left_inv z := by
    change (Φ.toEquiv.symm (Φ.toEquiv (t, z))).2 = z
    rw [Equiv.symm_apply_apply]
  right_inv z := by
    have hfirst : (Φ.toEquiv.symm (intoPreimage t z)).1 = t := by
      apply Subtype.ext
      have he := hbase (Φ.toEquiv.symm (intoPreimage t z))
      rw [Equiv.apply_symm_apply] at he
      exact he.symm.trans z.property
    have hpair : (t, (Φ.toEquiv.symm (intoPreimage t z)).2) =
        Φ.toEquiv.symm (intoPreimage t z) :=
      Prod.ext hfirst.symm rfl
    apply Subtype.ext
    change (Φ.toEquiv (t, (Φ.toEquiv.symm (intoPreimage t z)).2)).val = z.val
    rw [hpair, Equiv.apply_symm_apply]

private def sliceDiffeomorph (hprod : ProductMapProperty.{u,u,u} R G.manifold P)
    {hW : IsOpen (p ⁻¹' U)}
    (hWs : W.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW))
    (Φ : Diffeomorph P.smoothStructure.val W.smoothStructure.val)
    (hbase : ∀ w, p (Φ.toEquiv w).val = w.1.val) (t : U) (G' : FiberGeometry V t.val) :
    Diffeomorph G.manifold.smoothStructure.val G'.manifold.smoothStructure.val := by
  have hpair : IsSmoothMap G.manifold P (fun z => (t, z)) :=
    (hprod.2.2 G.manifold _).mpr ⟨smooth_const G.manifold R t,
      SmoothManifolds.manifoldContDiff_id _ _ G.manifold.smoothStructure.property.1⟩
  refine ⟨sliceEquiv Φ hbase t, (G'.smoothness G.manifold _).mpr ?_, ?_⟩
  · have hinc : IsSmoothMap W S Subtype.val := smooth_open_inclusion hWs
    have hΦ : IsSmoothMap G.manifold W (Φ.toEquiv ∘ fun z => (t, z)) :=
      smooth_comp hpair Φ.contDiff_toFun
    change IsSmoothMap G.manifold S (Subtype.val ∘ (Φ.toEquiv ∘ fun z => (t, z)))
    exact smooth_comp hΦ hinc
  · change IsSmoothMap G'.manifold G.manifold (Prod.snd ∘ (Φ.toEquiv.symm ∘ intoPreimage t))
    have hJ : IsSmoothMap G'.manifold W (intoPreimage t) := intoPreimage_smooth hWs t G'
    exact smooth_comp (smooth_comp hJ Φ.contDiff_invFun) hprod.2.1

private theorem composed_differential_eq
    {d₁ d₂ d₃ : ℕ} {a₁ a₂ a₃ : ModelKind} {X₁ X₂ X₃ : Type u}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
    (M₁ : SmoothManifold d₁ a₁ X₁) (M₂ : SmoothManifold d₂ a₂ X₂)
    (M₃ : SmoothManifold d₃ a₃ X₃) (f : X₁ → X₂) (g : X₂ → X₃)
    (hf : IsSmoothMap M₁ M₂ f) (hg : IsSmoothMap M₂ M₃ g)
    (hgf : IsSmoothMap M₁ M₃ (g ∘ f)) (x : X₁) (v : TangentSpace M₁ x) :
    differentialValue M₁ M₃ (g ∘ f) hgf x v =
      differentialValue M₂ M₃ g hg (f x) (differentialValue M₁ M₂ f hf x v) := by
  obtain ⟨_, h⟩ := differential_comp_eq M₁ M₂ M₃ f g hf hg x
  exact LinearMap.congr_fun h v

end Family

section OpenSubset

variable {d : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
  {S : SmoothManifold d a X} {U : Set X} {hU : IsOpen U}
  {W : SmoothManifold d a U}

/-- The derivative of the open inclusion is the identity in the matching
restricted and ambient coordinates. -/
private theorem open_inclusion_coordinates
    (hW : W.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val U hU))
    (hi : IsSmoothMap W S Subtype.val)
    (K : FiberCoordinates S) (J : FiberCoordinates W)
    (c : ModelChart d a X) (hc : c ∈ S.smoothStructure.val) (hne : Nonempty U)
    (x : U) (hx : x.val ∈ c.source)
    (v : TangentSpace W x) :
    let e := c.subtypeRestr (s := ⟨U, hU⟩) hne
    let he : e ∈ W.smoothStructure.val := by
      rw [hW]
      exact SmoothManifolds.subset_maximalExtension
        (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 U hU)
        ⟨hne, c, hc, rfl⟩
    let hxe : x ∈ e.source := by
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact hx
    K.equiv c hc x.val hx (differentialValue W S Subtype.val hi x v) =
      J.equiv e he x hxe v := by
  let e := c.subtypeRestr (s := ⟨U, hU⟩) hne
  have he : e ∈ W.smoothStructure.val := by
    rw [hW]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 U hU)
      ⟨hne, c, hc, rfl⟩
  have hxe : x ∈ e.source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hx
  have h := Geo06.TangentDifferential.differential_jacobian W S Subtype.val hi x _
    (differential_spec W S Subtype.val hi x) e c he hc hxe hx _ _
    (J.isCoordinates e he x hxe) (K.isCoordinates c hc x.val hx)
    univ id isOpen_univ (mem_univ _) contDiff_id.contDiffOn (Eventually.of_forall fun _ => rfl) v
  simpa only [fderiv_id, ContinuousLinearMap.id_apply] using h

private theorem open_inclusion_differential_bijective
    (hW : W.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val U hU))
    (hi : IsSmoothMap W S Subtype.val) (x : U) :
    Function.Bijective (differentialValue W S Subtype.val hi x) := by
  obtain ⟨K⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists S
  obtain ⟨J⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists W
  obtain ⟨c, hc, hx⟩ := S.smoothStructure.property.1.1 x.val
  have he := open_inclusion_coordinates hW hi K J c hc ⟨x⟩ x hx
  dsimp only at he
  constructor
  · intro v w hv
    have h' := (he v).symm.trans ((congrArg _ hv).trans (he w))
    exact LinearEquiv.injective _ h'
  · intro v
    let cW := c.subtypeRestr (s := ⟨U, hU⟩) ⟨x⟩
    have hcW : cW ∈ W.smoothStructure.val := by
      rw [hW]
      exact SmoothManifolds.subset_maximalExtension
        (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 U hU)
        ⟨⟨x⟩, c, hc, rfl⟩
    have hxW : x ∈ cW.source := by
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact hx
    let Q := J.equiv cW hcW x hxW
    refine ⟨Q.symm (K.equiv c hc x.val hx v), (K.equiv c hc x.val hx).injective ?_⟩
    rw [he]
    exact Q.apply_symm_apply _

end OpenSubset

section VerticalRays

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {y : B} {G : FiberGeometry V y} {D : Set E} {hD : IsOpen D}
  {W : SmoothManifold m a D}

local notation "r" => (m - n)

private def verticalOrientationSign (o : VerticalOrientation V)
    (q : Orientation G.manifold) (g : D → fiber p y)
    (L : ∀ w : D, verticalSpace S T p hp w.val ≃ₗ[ℝ] TangentSpace G.manifold (g w))
    (w : D) : Bool :=
  if Module.Ray.map (determinantMap r (L w)) (o.val w.val) = q.val (g w) then true else false

set_option maxHeartbeats 650000 in
/-- Compare the vertical ray with the ray obtained by differentiating the
fiber coordinate of the inverse trivialization. The derivative is conjugated
through the open inclusion using matching charts. -/
private theorem verticalOrientationSign_locallyConstant
    (hW : W.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val D hD))
    (hi : IsSmoothMap W S Subtype.val)
    (o : VerticalOrientation V) (q : Orientation G.manifold)
    (g : D → fiber p y) (hg : IsSmoothMap W G.manifold g)
    (I : ∀ w : D, TangentSpace W w ≃ₗ[ℝ] TangentSpace S w.val)
    (hI : ∀ w, (I w).toLinearMap = differentialValue W S Subtype.val hi w)
    (L : ∀ w : D, verticalSpace S T p hp w.val ≃ₗ[ℝ] TangentSpace G.manifold (g w))
    (hL : ∀ w v, L w v = differentialValue W G.manifold g hg w ((I w).symm v.val)) :
    IsLocallyConstant (verticalOrientationSign o q g L) := by
  classical
  letI := V.space.topology
  letI := V.source.realization.space.topology
  let A := V.space.bundle
  let C := V.source.realization.space.bundle
  let K := V.source.tangent.fiberCoordinates
  let J := G.tangent.tangent.fiberCoordinates
  obtain ⟨K'⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists W
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun w => (hg w).1
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro w
  obtain ⟨i, hiw⟩ := A.covers w.val
  obtain ⟨c, hc, hcw⟩ := S.smoothStructure.property.1.1 w.val
  obtain ⟨d, hd, hdw⟩ := G.manifold.smoothStructure.property.1.1 (g w)
  let c' := c.subtypeRestr (s := ⟨D, hD⟩) ⟨w⟩
  have hc' : c' ∈ W.smoothStructure.val := by
    rw [hW]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 D hD)
      ⟨⟨w⟩, c, hc, rfl⟩
  have hcw' : w ∈ c'.source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hcw
  obtain ⟨O, hO, hwO, hs, ht, M, hM, hM_apply⟩ :=
    continuousCoordinateDerivative W G.manifold g hg
      (differentialValue W G.manifold g hg) (differential_spec W G.manifold g hg)
      K' J c' d hc' hd w hcw' hdw
  let iC : TangentIndex S := ⟨c, hc⟩
  let F := SmoothManifolds.ConstantRankBundles.morphismMatrix A C V.inclusion i iC
  have hAi : IsOpen (A.baseSet i) :=
    A.trivialization_baseSet i ▸ (A.trivialization i).open_baseSet
  let O' := O ∩ Subtype.val ⁻¹' A.baseSet i
  have hO' : IsOpen O' := hO.inter (hAi.preimage continuous_subtype_val)
  have hwO' : w ∈ O' := ⟨hwO, hiw⟩
  let ι (x : O') : O := ⟨x.val, x.property.1⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hcX (x : O') : x.val.val ∈ c.source := by
    have hx := hs x.property.1
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hx
    exact hx
  have hF : Continuous (fun x : O' => F x.val.val) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hxC : x.val.val ∈ C.baseSet iC :=
      (V.source.realization.baseSet iC).symm ▸ hcX x
    have hιE : Continuous (fun x : O' => x.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hmatrix : ContinuousAt F x.val.val :=
      (SmoothManifolds.ConstantRankBundles.morphismMatrix_smoothAt A C V.inclusion
        i iC x.val.val x.property.2 hxC).1
    exact hmatrix.comp (f := fun x : O' => x.val.val) (x := x) hιE.continuousAt
  let U (x : O') := A.fiberCoordinates i x.val.val x.property.2
  let Z (x : O') := J.equiv d hd (g x.val) (ht x.property.1)
  let N (x : O') := (U x).symm.trans ((L x.val).trans (Z x))
  have hN (x : O') : (N x).toLinearMap = ((M (ι x)).comp (F x.val.val)).toLinearMap := by
    apply LinearMap.ext
    intro v
    let v' := (U x).symm v
    let u := (I x.val).symm v'.val
    have hincv : differentialValue W S Subtype.val hi x.val u = v'.val := by
      exact (LinearMap.congr_fun (hI x.val) u).symm.trans ((I x.val).apply_symm_apply _)
    have hco := open_inclusion_coordinates hW hi K K' c hc ⟨w⟩ x.val (hcX x) u
    have hcu : K'.equiv c' hc' x.val (hs x.property.1) u =
        K.equiv c hc x.val.val (hcX x) v'.val := by
      rw [← hincv]
      exact hco.symm
    have hxC : x.val.val ∈ C.baseSet iC :=
      (V.source.realization.baseSet iC).symm ▸ hcX x
    have hfv := SmoothManifolds.ConstantRankBundles.morphismMatrix_apply A C V.inclusion
      i iC x.val.val x.property.2 hxC v
    have hFv : F x.val.val v = K.equiv c hc x.val.val (hcX x) v'.val := by
      rw [hfv, V.inclusion_eq]
      exact V.source.realization.coordinates iC x.val.val (hcX x) v'.val
    have hM_v := hM_apply (ι x) u
    change Z x (L x.val v') = M (ι x) (F x.val.val v)
    rw [hL]
    exact hM_v.trans (congrArg (M (ι x)) (hcu.trans hFv.symm))
  have hdet : Continuous (fun x => (N x).toLinearMap.det) := by
    simp_rw [hN]
    exact ContinuousLinearMap.continuous_det.comp ((hM.comp hι).clm_comp hF)
  let ρ (x : O') := Module.Ray.map (determinantMap r (U x)) (o.val x.val.val)
  let σ (x : O') := Module.Ray.map (determinantMap r (Z x)) (q.val (g x.val))
  have hρ : IsLocallyConstant ρ :=
    (o.property i).comp_continuous
      (f := fun x : O' => (⟨x.val.val, x.property.2⟩ : A.baseSet i))
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have hσ : IsLocallyConstant σ :=
    (q.property J d hd).comp_continuous
      (f := fun x : O' => (⟨g x.val, ht x.property.1⟩ : d.source))
      ((hgc.comp continuous_subtype_val).subtype_mk _)
  have hsign := (coordinateRayTransport_locallyConstant N hdet ρ hρ).comp₂ hσ
    (fun v w => if v = w then true else false)
  have heq (x : O') : verticalOrientationSign o q g L x.val =
      (if Module.Ray.map (determinantMap r (N x)) (ρ x) = σ x then true else false) := by
    have hiff := determinantRay_eq_iff (U x) (Z x) (L x.val)
      (o.val x.val.val) (q.val (g x.val))
    simp only [verticalOrientationSign, hiff]
    rfl
  apply eventually_eq_of_openSubtype hO' hwO'
  simpa only [heq] using hsign

end VerticalRays

section SliceRays

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {y : B} {G : FiberGeometry V y} {U : Set B}
  {W : SmoothManifold m a (p ⁻¹' U)}

private def verticalDerivative (g : (p ⁻¹' U) → fiber p y)
    (hg : IsSmoothMap W G.manifold g)
    (I : ∀ w : p ⁻¹' U, TangentSpace W w ≃ₗ[ℝ] TangentSpace S w.val)
    (w : p ⁻¹' U) :
    verticalSpace S T p hp w.val →ₗ[ℝ] TangentSpace G.manifold (g w) :=
  (differentialValue W G.manifold g hg w).comp
    ((I w).symm.toLinearMap.comp (verticalSpace S T p hp w.val).subtype)

private theorem verticalDerivative_slice {hW : IsOpen (p ⁻¹' U)}
    (hWs : W.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW))
    (hi : IsSmoothMap W S Subtype.val)
    (g : (p ⁻¹' U) → fiber p y) (hg : IsSmoothMap W G.manifold g)
    (I : ∀ w : p ⁻¹' U, TangentSpace W w ≃ₗ[ℝ] TangentSpace S w.val)
    (hI : ∀ w, (I w).toLinearMap = differentialValue W S Subtype.val hi w)
    (t : U) (G' : FiberGeometry V t.val) (z : fiber p t.val)
    (v : TangentSpace G'.manifold z) :
    verticalDerivative g hg I (intoPreimage t z) (G'.tangent.equiv z v) =
      differentialValue G'.manifold G.manifold (g ∘ intoPreimage t)
        (smooth_comp (intoPreimage_smooth hWs t G') hg) z v := by
  let j := intoPreimage (p := p) t
  have hj := intoPreimage_smooth hWs t G'
  have hcomp := composed_differential_eq G'.manifold W S j Subtype.val hj hi
    G'.tangent.inclusion_smooth z v
  have hx : I (j z) (differentialValue G'.manifold W j hj z v) =
      (G'.tangent.equiv z v).val := by
    rw [G'.tangent.equiv_eq]
    exact (LinearMap.congr_fun (hI (j z)) _).trans hcomp.symm
  have hv : (I (j z)).symm (G'.tangent.equiv z v).val =
      differentialValue G'.manifold W j hj z v := (LinearEquiv.symm_apply_eq _).mpr hx.symm
  change differentialValue W G.manifold g hg (j z)
      ((I (j z)).symm (G'.tangent.equiv z v).val) = _
  rw [hv]
  exact (composed_differential_eq G'.manifold W G.manifold j g hj hg _ z v).symm

private theorem verticalDerivative_bijective_of_slice {hW : IsOpen (p ⁻¹' U)}
    (hWs : W.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW))
    (hi : IsSmoothMap W S Subtype.val)
    (g : (p ⁻¹' U) → fiber p y) (hg : IsSmoothMap W G.manifold g)
    (I : ∀ w : p ⁻¹' U, TangentSpace W w ≃ₗ[ℝ] TangentSpace S w.val)
    (hI : ∀ w, (I w).toLinearMap = differentialValue W S Subtype.val hi w)
    (t : U) (G' : FiberGeometry V t.val)
    (e : Diffeomorph G'.manifold.smoothStructure.val G.manifold.smoothStructure.val)
    (he : (⇑e.toEquiv) = g ∘ intoPreimage t) (z : fiber p t.val) :
    Function.Bijective (verticalDerivative g hg I (intoPreimage t z)) := by
  have hb : Function.Bijective (differentialValue G'.manifold G.manifold
      e.toEquiv e.contDiff_toFun z) := by
    obtain ⟨A, hA⟩ := Geo06.TangentDifferential.differential_diffeomorph G'.manifold G.manifold e z
    have heq := (Geo06.TangentDifferential.differential_exists G'.manifold G.manifold
      e.toEquiv e.contDiff_toFun z).unique hA
        (differential_spec G'.manifold G.manifold e.toEquiv e.contDiff_toFun z)
    exact heq ▸ A.bijective
  have transfer (f : fiber p t.val → fiber p y) (hf : IsSmoothMap G'.manifold G.manifold f)
      (h : f = g ∘ intoPreimage t)
      (hb : Function.Bijective (differentialValue G'.manifold G.manifold f hf z)) :
      Function.Bijective (verticalDerivative g hg I (intoPreimage t z)) := by
    subst f
    have hh : (verticalDerivative g hg I (intoPreimage t z) : _ → _) ∘
        G'.tangent.equiv z = differentialValue G'.manifold G.manifold _ hf z :=
      funext (verticalDerivative_slice hWs hi g hg I hI t G' z)
    exact (Function.Bijective.of_comp_iff _ (G'.tangent.equiv z).bijective).mp (hh.symm ▸ hb)
  exact transfer e.toEquiv e.contDiff_toFun he hb

private theorem slice_inverse_differential {hW : IsOpen (p ⁻¹' U)}
    (hWs : W.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW))
    (hi : IsSmoothMap W S Subtype.val)
    (g : (p ⁻¹' U) → fiber p y) (hg : IsSmoothMap W G.manifold g)
    (I : ∀ w : p ⁻¹' U, TangentSpace W w ≃ₗ[ℝ] TangentSpace S w.val)
    (hI : ∀ w, (I w).toLinearMap = differentialValue W S Subtype.val hi w)
    (L : ∀ w : p ⁻¹' U, verticalSpace S T p hp w.val ≃ₗ[ℝ] TangentSpace G.manifold (g w))
    (hL : ∀ w, (L w).toLinearMap = verticalDerivative g hg I w)
    (t : U) (G' : FiberGeometry V t.val) (z : fiber p t.val) :
    IsDifferential G'.manifold G.manifold (g ∘ intoPreimage t) z
      ((G'.tangent.equiv z).trans (L (intoPreimage t z))).toLinearMap := by
  have heq : ((G'.tangent.equiv z).trans (L (intoPreimage t z))).toLinearMap =
      differentialValue G'.manifold G.manifold (g ∘ intoPreimage t)
        (smooth_comp (intoPreimage_smooth hWs t G') hg) z := by
    apply LinearMap.ext
    intro v
    change L (intoPreimage t z) (G'.tangent.equiv z v) = _
    exact (LinearMap.congr_fun (hL _) _).trans (verticalDerivative_slice hWs hi g hg I hI t G' z v)
  rw [heq]
  exact differential_spec _ _ _ _ _

end SliceRays

private theorem ray_transport_comp
    {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℝ X] [Module ℝ Y] [Module ℝ Z] (r : ℕ)
    (A : X ≃ₗ[ℝ] Y) (L : Y ≃ₗ[ℝ] Z) (q : Module.Ray ℝ (⋀[ℝ]^r X)) :
    Module.Ray.map (determinantMap r (A.trans L)) q =
      Module.Ray.map (determinantMap r L) (Module.Ray.map (determinantMap r A) q) := by
  rw [determinantMap_trans, rayMap_trans]

private theorem determinantMap_refl {X : Type u} [AddCommGroup X] [Module ℝ X] (n : ℕ) :
    determinantMap n (LinearEquiv.refl ℝ X) = LinearEquiv.refl ℝ (⋀[ℝ]^n X) := by
  apply LinearEquiv.toLinearMap_injective
  exact exteriorPower.map_id

private theorem ray_transport_identity {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (Q : SmoothManifold n a X) (q : Orientation Q) (f : X → X) (hf : f = id)
    (x : X) (L : TangentSpace Q x ≃ₗ[ℝ] TangentSpace Q (f x))
    (hL : IsDifferential Q Q f x L.toLinearMap) :
    Module.Ray.map (determinantMap n L) (q.val x) = q.val (f x) := by
  subst f
  have hi : IsSmoothMap Q Q id :=
    SmoothManifolds.manifoldContDiff_id _ _ Q.smoothStructure.property.1
  have h : L = LinearEquiv.refl ℝ (TangentSpace Q x) := by
    apply LinearEquiv.toLinearMap_injective
    exact (Geo06.TangentDifferential.differential_exists Q Q id hi x).unique hL
      (Geo06.TangentDifferential.differential_id Q x)
  rw [h, determinantMap_refl, Module.Ray.map_refl]
  rfl

open private productMapProperty productMapProperty_changeFactors from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts

private theorem ray_transport_inverse
    {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
    (n : ℕ) (A : X ≃ₗ[ℝ] Y) (q : Module.Ray ℝ (⋀[ℝ]^n Y)) :
    Module.Ray.map (determinantMap n A) (Module.Ray.map (determinantMap n A.symm) q) = q := by
  rw [← ray_transport_comp, LinearEquiv.symm_trans_self, determinantMap_refl,
    Module.Ray.map_refl]
  rfl

private theorem ray_transport_fiber_inclusion
    {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    {y : B} (G : FiberGeometry V y) (o : VerticalOrientation V) (z : fiber p y) :
    Module.Ray.map (determinantMap (m - n) (G.tangent.equiv z)) (fiberRay G o z) =
      o.val z.val := by
  have h := @ray_transport_inverse (TangentSpace G.manifold z)
    (verticalSpace S T p hp z.val) _ _ _ _ (m - n) (G.tangent.equiv z) (o.val z.val)
  exact h

private theorem transport_ray_eq_of_comp
    {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℝ X] [Module ℝ Y] [Module ℝ Z] (n : ℕ)
    (A : X ≃ₗ[ℝ] Y) (L : Y ≃ₗ[ℝ] Z)
    (o : Module.Ray ℝ (⋀[ℝ]^n X)) (q : Module.Ray ℝ (⋀[ℝ]^n Y))
    (s : Module.Ray ℝ (⋀[ℝ]^n Z))
    (hcomp : Module.Ray.map (determinantMap n (A.trans L)) o = s)
    (hL : Module.Ray.map (determinantMap n L) q = s) :
    Module.Ray.map (determinantMap n A) o = q := by
  apply (Module.Ray.map (determinantMap n L)).injective
  rw [← ray_transport_comp, hcomp, hL]

set_option maxHeartbeats 450000 in
private theorem inverse_differentials_transport_identity {n : ℕ} {a b : ModelKind}
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    {f : M → N} {g : N → M} (hf : IsSmoothMap S T f) (hg : IsSmoothMap T S g)
    (hgf : g ∘ f = id) (o : Orientation S)
    (A : ∀ z, TangentSpace S z ≃ₗ[ℝ] TangentSpace T (f z)) (z : M)
    (L : TangentSpace T (f z) ≃ₗ[ℝ] TangentSpace S (g (f z)))
    (hA : IsDifferential S T f z (A z).toLinearMap)
    (hL : IsDifferential T S g (f z) L.toLinearMap)
    : Module.Ray.map (determinantMap n ((A z).trans L)) (o.val z) =
      o.val (g (f z)) := by
  have hchain := Geo06.TangentDifferential.differential_comp S T S f g hf hg z
    (A z).toLinearMap L.toLinearMap hA hL
  exact ray_transport_identity S o (g ∘ f) hgf z ((A z).trans L) hchain

private theorem orientationSign_of_ray_eq {n : ℕ} {a b : ModelKind}
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold n b N} {f : M → N}
    (o : Orientation S) (q : Orientation T)
    (A : ∀ z, TangentSpace S z ≃ₗ[ℝ] TangentSpace T (f z)) (z : M)
    (heq : Module.Ray.map (determinantMap n (A z)) (o.val z) = q.val (f z)) :
    orientationSign o q A z = true := by
  unfold orientationSign
  rw [ite_eq_left heq]

set_option maxHeartbeats 700000 in
private theorem orientationSign_of_inverse {n : ℕ} {a b : ModelKind}
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    {f : M → N} {g : N → M} (hf : IsSmoothMap S T f) (hg : IsSmoothMap T S g)
    (hgf : g ∘ f = id) (o : Orientation S) (q : Orientation T)
    (A : ∀ z, TangentSpace S z ≃ₗ[ℝ] TangentSpace T (f z)) (z : M)
    (L : TangentSpace T (f z) ≃ₗ[ℝ] TangentSpace S (g (f z)))
    (hA : IsDifferential S T f z (A z).toLinearMap)
    (hL : IsDifferential T S g (f z) L.toLinearMap)
    (hray : Module.Ray.map (determinantMap n L) (q.val (f z)) = o.val (g (f z))) :
    orientationSign o q A z = true := by
  have h : Module.Ray.map (determinantMap n ((A z).trans L)) (o.val z) =
      o.val (g (f z)) :=
    inverse_differentials_transport_identity S T hf hg hgf o A z L hA hL
  have heq := @transport_ray_eq_of_comp (TangentSpace S z) (TangentSpace T (f z))
    (TangentSpace S (g (f z)))
    (inferInstanceAs (AddCommGroup (TangentSpace S z)))
    (inferInstanceAs (AddCommGroup (TangentSpace T (f z))))
    (inferInstanceAs (AddCommGroup (TangentSpace S (g (f z)))))
    (inferInstanceAs (Module ℝ (TangentSpace S z)))
    (inferInstanceAs (Module ℝ (TangentSpace T (f z))))
    (inferInstanceAs (Module ℝ (TangentSpace S (g (f z)))))
    n (A z) L (o.val z) (q.val (f z)) (o.val (g (f z))) h hray
  exact orientationSign_of_ray_eq o q A z heq

set_option maxHeartbeats 600000 in
private theorem fiber_slice_preserves_orientation
    {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    {y : B} {G : FiberGeometry V y} {U : Set B} (t : U) (G' : FiberGeometry V t.val)
    (o : VerticalOrientation V) (q₀ : Orientation G.manifold)
    (q : Orientation G'.manifold) (hq : q.val = fiberRay G' o)
    (g : (p ⁻¹' U) → fiber p y)
    (L : ∀ w : p ⁻¹' U, verticalSpace S T p hp w.val ≃ₗ[ℝ] TangentSpace G.manifold (g w))
    (e : Diffeomorph G.manifold.smoothStructure.val G'.manifold.smoothStructure.val)
    (he : (g ∘ intoPreimage t) = e.toEquiv.symm)
    (A : ∀ z, TangentSpace G.manifold z ≃ₗ[ℝ] TangentSpace G'.manifold (e.toEquiv z))
    (z : fiber p y) (hA : IsDifferential G.manifold G'.manifold e.toEquiv z (A z).toLinearMap)
    (hL : ∀ x, IsDifferential G'.manifold G.manifold (g ∘ intoPreimage t) x
      ((G'.tangent.equiv x).trans (L (intoPreimage t x))).toLinearMap)
    (hSign : verticalOrientationSign o q₀ g L (intoPreimage t (e.toEquiv z)) = true) :
    orientationSign q₀ q A z = true := by
  classical
  let r := m - n
  let z' := e.toEquiv z
  let w := intoPreimage t z'
  let J := (G'.tangent.equiv z').trans (L w)
  have hwRay : Module.Ray.map (determinantMap r (L w)) (o.val w.val) = q₀.val (g w) := by
    by_contra hn
    have hfalse : verticalOrientationSign o q₀ g L w = false := ite_eq_right hn
    exact Bool.noConfusion (hfalse.symm.trans hSign)
  have hfactor := @ray_transport_comp (TangentSpace G'.manifold z')
    (verticalSpace S T p hp w.val) (TangentSpace G.manifold (g w))
    _ _ _ _ _ _ r (G'.tangent.equiv z') (L w) (q.val z')
  have hqVal : q.val z' = fiberRay G' o z' := congrFun hq z'
  rw [hqVal, ray_transport_fiber_inclusion] at hfactor
  have hray : Module.Ray.map (determinantMap r J) (q.val z') = q₀.val (g w) := by
    rw [hqVal]
    exact hfactor.trans hwRay
  have hgf : (g ∘ intoPreimage t) ∘ e.toEquiv = id := by
    rw [he]
    exact funext e.toEquiv.left_inv
  have hg : IsSmoothMap G'.manifold G.manifold (g ∘ intoPreimage t) := he.symm ▸ e.contDiff_invFun
  exact orientationSign_of_inverse G.manifold G'.manifold e.contDiff_toFun hg hgf
    q₀ q A z J hA (hL z') hray

set_option maxHeartbeats 800000 in
private theorem oriented_slices_over_neighborhood
    {m n : ℕ} {a b k : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V) (H : IsFiberSubmersion S T p)
    {y : B} (G : FiberGeometry V y) {U : Set B} (t₀ : U) (h₀ : t₀.val = y)
    {hW : IsOpen (p ⁻¹' U)} {R : SmoothManifold n b U}
    {W : SmoothManifold m a (p ⁻¹' U)}
    (hWs : W.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW))
    {P : SmoothManifold (n + (m - n)) k (U × fiber p y)}
    (hprod : ProductMapProperty.{u,u,u} R G.manifold P)
    (Φ : Diffeomorph P.smoothStructure.val W.smoothStructure.val)
    (hbase : ∀ w, p (Φ.toEquiv w).val = w.1.val)
    (hcenter : ∀ z, (Φ.toEquiv (t₀, z)).val = z.val) :
    ∃ (q₀ : Orientation G.manifold) (Good : Set (U × fiber p y)),
      q₀.val = fiberRay G o ∧ IsOpen Good ∧ (∀ z, (t₀, z) ∈ Good) ∧
      ∀ (t : U) (G' : FiberGeometry V t.val),
        ∃ (e : Diffeomorph G.manifold.smoothStructure.val G'.manifold.smoothStructure.val)
          (A : ∀ z, TangentSpace G.manifold z ≃ₗ[ℝ] TangentSpace G'.manifold (e.toEquiv z))
          (q : Orientation G'.manifold),
          (∀ z, (Φ.toEquiv (t, z)).val = (e.toEquiv z).val) ∧
          (∀ z, IsDifferential G.manifold G'.manifold e.toEquiv z (A z).toLinearMap) ∧
          q.val = fiberRay G' o ∧
          ∀ z, (t, z) ∈ Good → orientationSign q₀ q A z = true := by
  classical
  subst y
  have hi : IsSmoothMap W S Subtype.val := smooth_open_inclusion hWs
  let g : (p ⁻¹' U) → fiber p t₀.val := Prod.snd ∘ Φ.toEquiv.symm
  have hg : IsSmoothMap W G.manifold g := smooth_comp Φ.contDiff_invFun hprod.2.1
  let e (t : U) (G' : FiberGeometry V t.val) := sliceDiffeomorph hprod hWs Φ hbase t G'
  let I (w : p ⁻¹' U) : TangentSpace W w ≃ₗ[ℝ] TangentSpace S w.val :=
    LinearEquiv.ofBijective _ (open_inclusion_differential_bijective hWs hi w)
  have hI (w : p ⁻¹' U) :
      (I w).toLinearMap = differentialValue W S Subtype.val hi w := rfl
  have hbij (w : p ⁻¹' U) : Function.Bijective (verticalDerivative g hg I w) := by
    obtain ⟨⟨t, z⟩, rfl⟩ := Φ.toEquiv.surjective w
    obtain ⟨G'⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hp H V t.val
    let d := e t G'
    let d' : Diffeomorph G'.manifold.smoothStructure.val G.manifold.smoothStructure.val :=
      ⟨d.toEquiv.symm, d.contDiff_invFun, d.contDiff_toFun⟩
    have h := verticalDerivative_bijective_of_slice hWs hi g hg I hI t G' d' rfl (d.toEquiv z)
    exact h
  let L (w : p ⁻¹' U) := LinearEquiv.ofBijective _ (hbij w)
  have hL (w : p ⁻¹' U) : (L w).toLinearMap = verticalDerivative g hg I w := rfl
  let q₀ : Orientation G.manifold := ⟨fiberRay G o, Geo06.OrientedFiberIntegral.fiber_ray_continuous G o⟩
  let sign := verticalOrientationSign o q₀ g L
  have hsign : IsLocallyConstant sign :=
    verticalOrientationSign_locallyConstant hWs hi o q₀ g hg I hI L (fun _ _ => rfl)
  have hcenterPair (z : fiber p t₀.val) : Φ.toEquiv (t₀, z) = intoPreimage t₀ z :=
    Subtype.ext (hcenter z)
  have hcenterId : g ∘ intoPreimage t₀ = id := by
    funext z
    change (Φ.toEquiv.symm (intoPreimage t₀ z)).2 = z
    rw [← hcenterPair, Equiv.symm_apply_apply]
  have hcenterSign (z : fiber p t₀.val) : sign (Φ.toEquiv (t₀, z)) = true := by
    rw [hcenterPair]
    have h := ray_transport_identity G.manifold q₀ _ hcenterId z _
      (slice_inverse_differential hWs hi g hg I hI L hL t₀ G z)
    have hq₀ : q₀.val z = fiberRay G o z := rfl
    rw [ray_transport_comp, hq₀, ray_transport_fiber_inclusion] at h
    exact ite_eq_left h
  let Good : Set (U × fiber p t₀.val) := {w | sign (Φ.toEquiv w) = true}
  have hGood : IsOpen Good :=
    (hsign.isOpen_fiber true).preimage
      (continuous_iff_continuousAt.mpr fun w => (Φ.contDiff_toFun w).1)
  refine ⟨q₀, Good, rfl, hGood, hcenterSign, ?_⟩
  intro t G'
  let et := e t G'
  choose A hA using Geo06.TangentDifferential.differential_diffeomorph G.manifold G'.manifold et
  let q : Orientation G'.manifold :=
    ⟨fiberRay G' o, Geo06.OrientedFiberIntegral.fiber_ray_continuous G' o⟩
  refine ⟨et, A, q, fun _ => rfl, hA, rfl, ?_⟩
  intro z hz
  exact fiber_slice_preserves_orientation t G' o q₀ q rfl g L et rfl A z
    (hA z) (slice_inverse_differential hWs hi g hg I hI L hL t G') hz

set_option maxHeartbeats 700000 in
theorem exists_oriented_fiber_family : exists_oriented_fiber_familyType.{u} := by
  classical
  intro m n a b E B _ _ S T p hp V o H y G
  obtain ⟨U, hU, hy, hW, R, W, hRs, hWs, kind, P, hprod, Φ, hbase, hcenter, _⟩ :=
    trivialization_of_geometry H G
  let t₀ : U := ⟨y, hy⟩
  obtain ⟨q₀, Good, hq₀, hGood, hcenterSign, hslices⟩ :=
    oriented_slices_over_neighborhood o H G t₀ rfl hWs hprod Φ hbase
      (fun z => hcenter (t₀, z) rfl)
  have hi : IsSmoothMap W S Subtype.val := smooth_open_inclusion hWs
  letI : CompactSpace (fiber p y) := isCompact_iff_compactSpace.mp G.compact
  have hFull : ({t₀} : Set U) ×ˢ (univ : Set (fiber p y)) ⊆ Good := by
    rintro ⟨t, z⟩ ⟨ht, _⟩
    have ht' : t = t₀ := mem_singleton_iff.mp ht
    rw [ht']
    exact hcenterSign z
  obtain ⟨N, K, hN, _, hNt₀, hK, hNK⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hGood hFull
  let U' : Set B := Subtype.val '' N
  have hU' : IsOpen U' := hU.isOpenMap_subtype_val N hN
  have hy' : y ∈ U' := ⟨t₀, hNt₀ (mem_singleton _), rfl⟩
  obtain ⟨R', _, hR', hinR', hR'boundary⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold T U' hU'
  have hR'empty : intrinsicBoundary R' = ∅ := by
    rw [hR'boundary, H.base_boundary, preimage_empty]
  obtain ⟨Rₑ, hRₑ, hRₑ', C, P', _, hP'⟩ :=
    SmoothManifolds.exists_product_leftBoundaryless R' G.manifold hR'empty
  have hId : IsSmoothMap G.manifold G.manifold id :=
    SmoothManifolds.manifoldContDiff_id _ _ G.manifold.smoothStructure.property.1
  have hprod' : ProductMapProperty.{u,u,u} R' G.manifold P' :=
    productMapProperty_changeFactors hRₑ hRₑ' hId hId (productMapProperty Rₑ G.manifold C P' hP')
  let j (t : U') : U := ⟨t.val, by
    obtain ⟨x, _, hx⟩ := t.property
    rw [← hx]
    exact x.property⟩
  have hj : IsSmoothMap R' R j := smooth_into_open hRs j hinR'
  let jP (w : U' × fiber p y) : U × fiber p y := (j w.1, w.2)
  have hjP : IsSmoothMap P' P jP := by
    apply (hprod.2.2 P' jP).mpr
    have hFirst : IsSmoothMap P' R (j ∘ Prod.fst) := smooth_comp hprod'.1 hj
    exact ⟨hFirst, hprod'.2.1⟩
  let f : U' × fiber p y → E := Subtype.val ∘ Φ.toEquiv ∘ jP
  have hf : IsSmoothMap P' S f := smooth_comp (smooth_comp hjP Φ.contDiff_toFun) hi
  refine ⟨U', hU', hy', R', hR', _, P', f, q₀, hprod', hf,
    fun w => hbase (jP w), fun z => hcenter (jP (⟨y, hy'⟩, z)) rfl, hq₀, ?_⟩
  intro t G'
  obtain ⟨et, A, q, he, hA, hq, hsign⟩ := hslices (j t) G'
  refine ⟨et, A, q, he, hA, hq, ?_⟩
  have ht : j t ∈ N := by
    obtain ⟨x, hx, he⟩ := t.property
    exact (show x = j t from Subtype.ext he) ▸ hx
  exact fun z => hsign z (hNK ⟨ht, hK (mem_univ z)⟩)

end Geo06.OrientedFiberTrivializations
