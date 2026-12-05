import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesBoundaryRaySmoothness
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ConstantRankBundleMorphisms
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.FaceOrientations
import Batteries.Tactic.OpenPrivate

/-! Outward-first orientation on the vertical boundary. -/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace Geo06.FiberStokesBoundaryRaySmoothness

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.BoundaryRegularLevelData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.ConstantRankData SmoothManifolds.ConstantRankBundles
  SmoothManifolds.OrientationData SmoothManifolds.BoundaryOrientationData
open SmoothManifolds.CornerOrientationData (coordinateVolume)
open SmoothManifolds.BoundaryOrientations
  (positive_map_iff coe_castExterior coe_normalWedge exteriorMap_comp_apply
    positive_smul_iff ray_ext_positive)
open Specs.Geo06.FiberStokesBoundaryRaySmoothness
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral
open Set Filter
open scoped Topology

open private normalWedgeMap from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Boundary

universe u v w z

def castExteriorEquiv {X : Type u} [AddCommGroup X] [Module ℝ X]
    {j k : ℕ} (h : j = k) : (⋀[ℝ]^j X) ≃ₗ[ℝ] (⋀[ℝ]^k X) := by
  subst k
  exact LinearEquiv.refl ℝ _

theorem castExteriorEquiv_apply {X : Type u} [AddCommGroup X] [Module ℝ X]
    {j k : ℕ} (h : j = k) (η : ⋀[ℝ]^j X) :
    castExteriorEquiv h η = castExterior h η := by subst k; rfl

theorem map_normalWedge_cast
    {X : Type u} {Y : Type v} {R : Type w} {F : Type z} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup R] [Module ℝ R] [AddCommGroup F] [Module ℝ F]
    {i j k : ℕ} (hij : i = j) (hi : i + 1 = k) (hj : j + 1 = k)
    (L : X →ₗ[ℝ] Y) (I : F →ₗ[ℝ] R) (A : R ≃ₗ[ℝ] Y)
    (J : X →ₗ[ℝ] F) (h : A.toLinearMap.comp (I.comp J) = L)
    (v : R) (η : ⋀[ℝ]^i X) :
    exteriorEquiv k A
      (castExterior hj (normalWedge I v (castExterior hij (exteriorPower.map i J η)))) =
    castExterior hi (normalWedge L (A v) η) := by
  apply Subtype.ext
  change ((exteriorPower.map k A.toLinearMap
      (castExterior hj (normalWedge I v (castExterior hij (exteriorPower.map i J η))))) :
        ExteriorAlgebra ℝ Y) =
      (castExterior hi (normalWedge L (A v) η) : ExteriorAlgebra ℝ Y)
  simp only [exteriorPower.coe_map, coe_castExterior, coe_normalWedge, map_mul,
    ExteriorAlgebra.map_apply_ι, exteriorMap_comp_apply, h]
  rfl

theorem positive_map_exterior_symm {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (d : ℕ) (F : X ≃ₗ[ℝ] Y)
    (ρ : Module.Ray ℝ (⋀[ℝ]^d Y)) (θ : ⋀[ℝ]^d X) :
    IsPositive (Module.Ray.map (exteriorEquiv d F.symm) ρ) θ ↔
      IsPositive ρ (exteriorEquiv d F θ) := by
  have hc : exteriorEquiv d F.symm = (exteriorEquiv d F).symm := by
    apply LinearEquiv.ext
    intro v
    apply (exteriorEquiv d F).injective
    rw [LinearEquiv.apply_symm_apply]
    change exteriorPower.map d F.toLinearMap
      (exteriorPower.map d F.symm.toLinearMap v) = v
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    simp
  rw [hc, ← Module.Ray.map_symm]
  have h := positive_map_iff (exteriorEquiv d F) ((Module.Ray.map (exteriorEquiv d F)).symm ρ) θ
  rw [Equiv.apply_symm_apply] at h
  exact h.symm


private theorem normalWedge_basis {X Y : Type u} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {d : ℕ}
    (L : X →ₗ[ℝ] Y) (v : Y) (w : Fin d → X) :
    normalWedge L v (exteriorPower.ιMulti ℝ d w) =
      exteriorPower.ιMulti ℝ (d + 1) (Fin.cons v (L ∘ w)) := by
  apply Subtype.ext
  simp [coe_normalWedge, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.map_apply_ιMulti]
  rfl

private def modelVolumeCoefficient (d : ℕ) :
    (⋀[ℝ]^d (Euclidean d)) →ₗ[ℝ] ℝ :=
  exteriorPower.alternatingMapLinearEquiv ((Pi.basisFun ℝ (Fin d)).det)

private theorem modelVolumeCoefficient_basis (d : ℕ) :
    modelVolumeCoefficient d (coordinateVolume d) = 1 := by
  simp only [modelVolumeCoefficient, coordinateVolume,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Module.Basis.det_self]

private theorem modelVolumeCoefficient_injective (d : ℕ) :
    Function.Injective (modelVolumeCoefficient d) := by
  have hd : Module.finrank ℝ (⋀[ℝ]^d (Euclidean d)) = 1 := by
    simp [Euclidean, exteriorPower.finrank_eq]
  have h := (finrank_eq_one_iff_of_nonzero' (coordinateVolume d)
    (SmoothManifolds.CornerFaceOrientations.coordinateVolume_ne_zero d)).mp hd
  intro x y he
  obtain ⟨s, rfl⟩ := h x
  obtain ⟨t, rfl⟩ := h y
  simp only [map_smul, modelVolumeCoefficient_basis, smul_eq_mul, mul_one] at he
  rw [he]

theorem continuousAt_wedge_coefficient
    {X : Type u} [TopologicalSpace X] {x : X} {d k : ℕ}
    (h : d + 1 = k) (v : Euclidean k) (L : X → Euclidean d →L[ℝ] Euclidean k)
    (hL : ContinuousAt L x) :
    ContinuousAt (fun y => modelVolumeCoefficient k
      (castExterior h (normalWedge (L y).toLinearMap v (coordinateVolume d)))) x := by
  subst k
  let W (y : X) : Fin (d+1) → Euclidean (d+1) :=
    Fin.cons v (fun j => L y (Pi.basisFun ℝ (Fin d) j))
  have hW : ContinuousAt W x := by
    apply continuousAt_pi.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuousAt_const
    · simpa only [W, Fin.cons_succ] using
        hL.clm_apply (continuousAt_const (y := Pi.basisFun ℝ (Fin d) j))
  have hd : Continuous (fun w : Fin (d+1) → Euclidean (d+1) =>
      (Pi.basisFun ℝ (Fin (d+1))).det w) := by
    simp only [Module.Basis.det_apply, Matrix.det_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    fun_prop
  refine (hd.continuousAt.comp hW).congr (Filter.Eventually.of_forall fun y => ?_)
  change (Pi.basisFun ℝ (Fin (d+1))).det (W y) =
    modelVolumeCoefficient (d+1)
      (castExterior rfl (normalWedge (L y).toLinearMap v (coordinateVolume d)))
  rw [show castExterior rfl (normalWedge (L y).toLinearMap v (coordinateVolume d)) =
    normalWedge (L y).toLinearMap v (coordinateVolume d) from rfl]
  rw [coordinateVolume, normalWedge_basis]
  simp only [modelVolumeCoefficient, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem eventually_constant_ray_of_wedge
    {X : Type u} [TopologicalSpace X] {x : X} {d k : ℕ} (h : d + 1 = k)
    (ν : Euclidean k) (L : X → Euclidean d →L[ℝ] Euclidean k)
    (hL : ContinuousAt L x)
    (σ : Module.Ray ℝ (⋀[ℝ]^k (Euclidean k)))
    (ρ : X → Module.Ray ℝ (⋀[ℝ]^d (Euclidean d)))
    (hρ : ∀ᶠ y in 𝓝 x, ∀ η, IsPositive (ρ y) η ↔ IsPositive σ
      (castExterior h (normalWedge (L y).toLinearMap ν η))) :
    ∀ᶠ y in 𝓝 x, ρ y = ρ x := by
  let W (y : X) : (⋀[ℝ]^d (Euclidean d)) →ₗ[ℝ] (⋀[ℝ]^k (Euclidean k)) :=
    (castExteriorEquiv h).toLinearMap.comp (normalWedgeMap (L y).toLinearMap ν)
  have hW (y : X) (η : ⋀[ℝ]^d (Euclidean d)) :
      W y η = castExterior h (normalWedge (L y).toLinearMap ν η) :=
    castExteriorEquiv_apply h _
  let ξ := coordinateVolume d
  have hξ := SmoothManifolds.CornerFaceOrientations.coordinateVolume_ne_zero d
  have hd : Module.finrank ℝ (⋀[ℝ]^d (Euclidean d)) = 1 := by
    simp [Euclidean, exteriorPower.finrank_eq]
  have hspan := (finrank_eq_one_iff_of_nonzero' ξ hξ).mp hd
  have hWx : W x ξ ≠ 0 := by
    intro hzero
    let w := (ρ x).someVector
    have hpos : IsPositive (ρ x) w := ⟨(ρ x).someVector_ne_zero, (ρ x).someVector_ray⟩
    have hnonzero := ((hρ.self_of_nhds w).mp hpos).choose
    obtain ⟨q, hq⟩ := hspan w
    apply hnonzero
    rw [← hW, ← hq, map_smul, hzero, smul_zero]
  let scalar (y : X) := modelVolumeCoefficient k (W y ξ)
  have hscalar : ContinuousAt scalar x := by
    simpa only [scalar, hW, ξ] using continuousAt_wedge_coefficient h ν L hL
  have hne : scalar x ≠ 0 := fun hz =>
    hWx (modelVolumeCoefficient_injective k (hz.trans (map_zero _).symm))
  have hsign := (hscalar.div_const (scalar x)).eventually
    (lt_mem_nhds (show 0 < scalar x / scalar x by simp [hne]))
  filter_upwards [hρ, hsign] with y hy hpositive
  let t := scalar y / scalar x
  have hpos : 0 < t := hpositive
  have heq : W y ξ = t • W x ξ := by
    apply modelVolumeCoefficient_injective k
    rw [map_smul, smul_eq_mul]
    exact (div_mul_cancel₀ _ hne).symm
  apply ray_ext_positive
  intro η
  obtain ⟨q, rfl⟩ := hspan η
  rw [hy, hρ.self_of_nhds, ← hW, ← hW, map_smul, map_smul, heq, smul_comm q t,
    positive_smul_iff _ _ hpos]

/-- Express the outward-first positivity test in linear coordinates on both fibers. -/
theorem boundary_ray_in_coordinates
    {X : Type u} {Y : Type v} {X' : Type w} {Y' : Type z}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup X'] [Module ℝ X'] [AddCommGroup Y'] [Module ℝ Y']
    {d k : ℕ} (h : d + 1 = k)
    (C : X ≃ₗ[ℝ] X') (A : Y ≃ₗ[ℝ] Y')
    (I : X →ₗ[ℝ] Y) (L : X' →ₗ[ℝ] Y')
    (hL : A.toLinearMap.comp (I.comp C.symm.toLinearMap) = L)
    (v : Y) (ρ : Module.Ray ℝ (⋀[ℝ]^d X)) (σ : Module.Ray ℝ (⋀[ℝ]^k Y))
    (hρ : ∀ η, IsPositive ρ η ↔ IsPositive σ (castExterior h (normalWedge I v η)))
    (η : ⋀[ℝ]^d X') :
    IsPositive (Module.Ray.map (exteriorEquiv d C) ρ) η ↔
      IsPositive (Module.Ray.map (exteriorEquiv k A) σ)
        (castExterior h (normalWedge L (A v) η)) := by
  have h₁ : IsPositive (Module.Ray.map (exteriorEquiv d C) ρ) η ↔
      IsPositive ρ (exteriorEquiv d C.symm η) :=
    positive_map_exterior_symm d C.symm ρ η
  have h₂ := positive_map_iff (exteriorEquiv k A) σ
    (castExterior h (normalWedge I v (exteriorEquiv d C.symm η)))
  have hmap : exteriorEquiv k A
      (castExterior h (normalWedge I v (exteriorEquiv d C.symm η))) =
      castExterior h (normalWedge L (A v) η) :=
    map_normalWedge_cast rfl h h L I A C.symm.toLinearMap hL v η
  rw [hmap] at h₂
  exact h₁.trans ((hρ _).trans h₂.symm)

set_option maxHeartbeats 1000000 in
theorem boundary_ray_smooth : boundary_ray_smoothType.{u} := by
  unfold boundary_ray_smoothType
  intro m n b E B _ _ S T p hp V D hpD VD hD o hr
  intro P J _hJ ρ hρ
  letI := V.space.topology
  letI := VD.space.topology
  letI := P.space.topology
  letI := V.source.realization.space.topology
  refine ⟨⟨ρ, ?_⟩, rfl⟩
  let W := V.space.bundle
  let Z := VD.space.bundle
  let U := V.source.realization.space.bundle
  let d := (m + 1) - 1 - n
  let k := (m + 1) - n
  have hk : d + 1 = k := by dsimp [d, k]; omega
  intro l
  let τ (y : Z.baseSet l) := Module.Ray.map
    (exteriorEquiv d (Z.fiberCoordinates l y.val y.property)) (ρ y.val)
  change IsLocallyConstant τ
  apply (IsLocallyConstant.iff_eventually_eq τ).mpr
  intro x
  let f (y : Z.baseSet l) : E := y.val.val
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  obtain ⟨i, hi⟩ := W.covers (f x)
  obtain ⟨j, hj⟩ := U.covers (f x)
  have hUopen : IsOpen (U.baseSet j) :=
    U.trivialization_baseSet j ▸ (U.trivialization j).open_baseSet
  have hWopen : IsOpen (W.baseSet i) :=
    W.trivialization_baseSet i ▸ (W.trivialization i).open_baseSet
  let σ (z : W.baseSet i) := Module.Ray.map
    (exteriorEquiv k (W.fiberCoordinates i z.val z.property)) (o.val z.val)
  have hσ : IsLocallyConstant σ := o.property i
  let q : W.baseSet i := ⟨f x, hi⟩
  let Ω := Subtype.val '' {z : W.baseSet i | σ z = σ q}
  have hΩ : IsOpen Ω := hWopen.isOpenMap_subtype_val _ (hσ.isOpen_fiber (σ q))
  have hxΩ : f x ∈ Ω := ⟨q, rfl, rfl⟩
  have hlocal : ∀ᶠ y in 𝓝 x,
      (∃ hy : f y ∈ W.baseSet i, σ ⟨f y, hy⟩ = σ q) ∧ f y ∈ U.baseSet j := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hxΩ),
      hf.continuousAt.preimage_mem_nhds (hUopen.mem_nhds hj)] with y hy hyj
    obtain ⟨z, hz, hz'⟩ := hy
    exact ⟨⟨hz' ▸ z.property, (congrArg σ (Subtype.ext hz')).symm.trans hz⟩, hyj⟩
  have chartSource (z : E) (hz : z ∈ U.baseSet j) : z ∈ j.val.source :=
    V.source.realization.baseSet j ▸ hz
  let chartEquiv (z : E) (hz : z ∈ U.baseSet j) :=
    V.source.tangent.fiberCoordinates.equiv j.val j.property z (chartSource z hz)
  have hChart (z : E) (hz : z ∈ U.baseSet j) :
      IsChartCoordinates S z j.val (chartEquiv z hz) :=
    V.source.tangent.fiberCoordinates.isCoordinates j.val j.property z (chartSource z hz)
  obtain ⟨v, hv⟩ := (hρ x.val j.val j.property (chartSource (f x) hj)
    (chartEquiv (f x) hj) (hChart (f x) hj)).1
  let ν : Euclidean k := W.fiberCoordinates i (f x) hi v
  let N := morphismMatrix W U V.inclusion i j
  have hN : ContinuousAt N (f x) := (morphismMatrix_smoothAt W U V.inclusion i j _ hi hj).1
  have hNormal (z : E) (hzi : z ∈ W.baseSet i) (hzj : z ∈ U.baseSet j) :
      N z ν = chartEquiv z hzj ((W.fiberCoordinates i z hzi).symm ν).val := by
    have he := morphismMatrix_apply W U V.inclusion i j z hzi hzj ν
    change N z ν =
      U.fiberCoordinates j z hzj (V.inclusion.linearMap z ((W.fiberCoordinates i z hzi).symm ν)) at he
    rw [V.inclusion_eq z] at he
    exact he.trans (V.source.realization.coordinates j z (chartSource z hzj) _)
  have hnx : N (f x) ν (Fin.last m) < 0 := by
    rw [hNormal _ hi hj]
    simpa only [ν, LinearEquiv.symm_apply_apply] using hv
  have hnormal : ∀ᶠ y in 𝓝 x, N (f y) ν (Fin.last m) < 0 := by
    have hn : ContinuousAt (fun y => N (f y) ν (Fin.last m)) x :=
      (continuous_apply (Fin.last m)).continuousAt.comp
        ((hN.comp hf.continuousAt).clm_apply continuousAt_const)
    exact hn.eventually (gt_mem_nhds hnx)
  let L := morphismMatrix Z P.space.bundle J l i
  have pullbackMem (y : Z.baseSet l) (hy : f y ∈ W.baseSet i) :
      y.val ∈ P.space.bundle.baseSet i := P.baseSet i ▸ hy
  have hL : ContinuousAt (fun y : Z.baseSet l => L y.val) x := by
    have h : ContinuousAt L x.val :=
      (morphismMatrix_smoothAt Z P.space.bundle J l i _ x.property (pullbackMem x hi)).1
    exact h.comp continuous_subtype_val.continuousAt
  refine eventually_constant_ray_of_wedge hk ν (fun y : Z.baseSet l => L y.val)
    hL (σ q) τ ?_
  filter_upwards [hlocal, hnormal] with y hy hneg
  obtain ⟨⟨hyi, hσy⟩, hyj⟩ := hy
  let C := Z.fiberCoordinates l y.val y.property
  let A := W.fiberCoordinates i (f y) hyi
  let w := A.symm ν
  have hw : chartEquiv (f y) hyj w.val (Fin.last m) < 0 := by
    rw [hNormal (f y) hyi hyj] at hneg
    exact hneg
  have hJcoord :
      A.toLinearMap.comp ((J.linearMap y.val).comp C.symm.toLinearMap) = (L y.val).toLinearMap := by
    apply LinearMap.ext
    intro t
    have he := morphismMatrix_apply Z P.space.bundle J l i
      y.val y.property (pullbackMem y hyi) t
    change L y.val t = P.space.bundle.fiberCoordinates i y.val (pullbackMem y hyi)
      (J.linearMap y.val (C.symm t)) at he
    exact (he.trans (P.coordinates i y.val hyi _)).symm
  have htest := (hρ y.val j.val j.property (chartSource (f y) hyj)
    (chartEquiv (f y) hyj) (hChart (f y) hyj)).2 w hw
  intro η
  have ht := boundary_ray_in_coordinates hk C A (J.linearMap y.val) (L y.val).toLinearMap
    hJcoord w (ρ y.val) (o.val (f y)) htest η
  change IsPositive (τ y) η ↔ IsPositive (σ ⟨f y, hyi⟩)
    (castExterior hk (normalWedge (L y.val).toLinearMap (A w) η)) at ht
  simpa only [hσy, w, LinearEquiv.apply_symm_apply] using ht

end Geo06.FiberStokesBoundaryRaySmoothness
