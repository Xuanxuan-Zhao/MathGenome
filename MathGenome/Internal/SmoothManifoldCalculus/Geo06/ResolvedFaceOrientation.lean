import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ResolvedFaceOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldOrientations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OutwardFirstOrientation
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.FaceOrientations

set_option autoImplicit false

noncomputable section

namespace Geo06.ResolvedFaceOrientation

open Specs.Geo06.ResolvedFaceOrientation
open Specs.Geo06.CornerManifolds (CornerChartAt tangentFiber transitionDerivative)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BoundaryData
  SmoothManifolds.BoundaryOrientationData SmoothManifolds.CornerData
  SmoothManifolds.CornerProductData SmoothManifolds.CornerOrientationData
  SmoothManifolds.OrientationData SmoothManifolds.OrientationProductData
open SmoothManifolds.CornerFaceOrientations
  (coordinateVolume_ne_zero standardRayEquiv_positive_iff)
open SmoothManifolds.OrientationResults (standardRayEquiv)
open SmoothManifolds.OrientationProducts
  (positive_ray_eq determinantMap_trans determinantMap_symm rayMap_trans isPositive_map)
open Set

universe u

def CornerDeterminantOrientation : CornerDeterminantOrientationType.{u} :=
  @CornerDeterminantOrientationValue.{u}

theorem normal_half_line : normal_half_lineType :=
  SmoothManifolds.CornerFaceOrientations.normal_half_line

theorem normal_quotient_transport : normal_quotient_transportType :=
  SmoothManifolds.CornerFaceOrientations.normal_quotient_transport

theorem face_transition_normal_quotient : face_transition_normal_quotientType.{u} := by
  intro n M _ S c d hc hd p hp hq H i j hij
  let t := c.2.symm.trans d.2
  have ht : c.2 p ∈ t.source := by
    refine ⟨c.2.map_source hp, ?_⟩
    change c.2.symm (c.2 p) ∈ d.2.source
    rwa [c.2.left_inv hp]
  have hcompat := S.maximal.1.2 c hc d hd
  obtain ⟨E, hE, _, _⟩ := SmoothManifolds.Corners.transition_cone t
    hcompat.1 hcompat.2 (c.2 p) ht H
  obtain ⟨a, ha, hrow⟩ := SmoothManifolds.CornerFaceOrientations.chart_face_germ_normal_row
    S c d hc hd p hp hq H i j hij
  have hcoord (v : Euclidean n) : E v j.val = a * v i.val := by
    change E.toContinuousLinearMap v j.val = _
    rw [hE]
    exact hrow v
  obtain ⟨Q, hQ, hout, hin⟩ := normal_quotient_transport i.val j.val E.toLinearEquiv a ha hcoord
  refine ⟨Q, fun v => (hQ v).trans ?_, hout, hin⟩
  change Submodule.Quotient.mk (E.toContinuousLinearMap v) = _
  rw [hE]

theorem outward_independent : outward_independentType :=
  SmoothManifolds.CornerFaceOrientations.outward_independent

theorem ordinary_orientation_equiv : ordinary_orientation_equivType.{u} := by
  intro n a M _ S E R hR
  exact SmoothManifolds.CornerFaceOrientations.ordinary_orientation_equiv S E R hR

theorem resolved_orientation : resolved_orientationType.{u} := by
  intro n M _ S o
  obtain ⟨T, b, hb⟩ := SmoothManifolds.CornerFaceOrientations.resolved_orientation o
  refine ⟨T, b, ⟨hb, ?_⟩, fun b' hb' => ?_⟩
  · intro c hc i hi e he hcount hsource hcoord q hp r s hr hs v hv η
    have hsign := hb.2 c hc i hi e he hcount hsource hcoord q.val q.property hp
    obtain ⟨s', ⟨hs', hpos⟩, _⟩ := SmoothManifolds.CornerFaceOrientations.local_face_ray
      i _ (SmoothManifolds.OrientationResults.signValue_ne_zero _) r hr
    have heq := positive_ray_eq (hsign ▸ hs) hs'
    rw [heq]
    exact hpos v hv η
  · exact SmoothManifolds.CornerFaceOrientations.resolved_orientation_unique o b' b hb'.1 hb

private def chartCoordinates {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) (p : M) (c : CornerChartAt S.atlas p) :
    tangentFiber S.atlas p ≃ₗ[ℝ] Euclidean n :=
  ((Geo06.CornerManifolds.tangentFiber_coordinates
    (r := (⊤ : ℕ∞)) (by simp) S.maximal.1 p).2 c).choose

private theorem chartCoordinates_apply {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) (p : M) (c : CornerChartAt S.atlas p) :
    IsCornerTangentCoordinates S p c (chartCoordinates S p c) :=
  ((Geo06.CornerManifolds.tangentFiber_coordinates
    (r := (⊤ : ℕ∞)) (by simp) S.maximal.1 p).2 c).choose_spec.1

private theorem chartCoordinates_change {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) (p : M) (c d : CornerChartAt S.atlas p)
    (H : OrthantExtension (c.val.2.symm.trans d.val.2).source
      (c.val.2.symm.trans d.val.2) (c.val.2 p)) :
    ((chartCoordinates S p c).symm.trans (chartCoordinates S p d)).toLinearMap =
      (fderiv ℝ H.map (c.val.2 p).val).toLinearMap := by
  let t := c.val.2.symm.trans d.val.2
  have hmem : c.val.2 p ∈ t.source := by
    refine ⟨c.val.2.map_source c.property.2, ?_⟩
    change c.val.2.symm (c.val.2 p) ∈ d.val.2.source
    rw [c.val.2.left_inv c.property.2]
    exact d.property.2
  have hder : transitionDerivative c.val d.val p = fderiv ℝ H.map (c.val.2 p).val :=
    Geo06.CornerManifolds.orthantDerivative_eq_fderiv t.open_source hmem
      H.isOpen_domain H.mem_domain
      ((H.smooth.contDiffAt (H.isOpen_domain.mem_nhds H.mem_domain)).differentiableAt (by simp))
      H.agrees
  apply LinearMap.ext
  intro w
  let v := (chartCoordinates S p c).symm w
  change chartCoordinates S p d v = _
  rw [chartCoordinates_apply]
  have hc : v.val c = w := by
    rw [← chartCoordinates_apply S p c]
    exact (chartCoordinates S p c).apply_symm_apply w
  rw [← v.property c d, hc, hder]
  rfl

private theorem standard_positive {n : ℕ} (b : Bool) :
    IsPositive (standardRayEquiv n b) (signValue b • coordinateVolume n) :=
  (standardRayEquiv_positive_iff _ _).mpr ⟨1, zero_lt_one, (one_smul ℝ _).symm⟩

private theorem standard_transport_iff {n : ℕ}
    (E : Euclidean n ≃ₗ[ℝ] Euclidean n) (b c : Bool) :
    Module.Ray.map (determinantMap n E) (standardRayEquiv n b) = standardRayEquiv n c ↔
      signValue c = signValue b * Real.sign E.toLinearMap.det := by
  constructor
  · intro he
    have h := isPositive_map (determinantMap n E) (standard_positive (n := n) b)
    rw [he] at h
    have hd := standard_positive (n := n) c
    have hr := (ray_eq_iff h.1 hd.1).mp (h.2.trans hd.2.symm)
    change SameRay ℝ (exteriorPower.map n E.toLinearMap (signValue b • coordinateVolume n))
      (signValue c • coordinateVolume n) at hr
    rw [map_smul, SmoothManifolds.OrientationProducts.topExterior_map_eq_smul] at hr
    rw [SmoothManifolds.CornerFaceOrientations.real_sign_eq_signType]
    exact (SmoothManifolds.OrientationResults.signed_scalar_sameRay_iff _
      (coordinateVolume_ne_zero n) _ E.isUnit_det'.ne_zero b c).mp hr
  · intro he
    have h := SmoothManifolds.CornerFaceOrientations.coordinatePositive_linearMap_of_sign E b c he
      _ ((standardRayEquiv_positive_iff _ _).mp (standard_positive b))
    exact positive_ray_eq (isPositive_map _ (standard_positive b))
      ((standardRayEquiv_positive_iff _ _).mpr h)

private def chartRayEquiv {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) (p : M) (c : CornerChartAt S.atlas p) :=
  Module.Ray.map (determinantMap n (chartCoordinates S p c))

private theorem chartRayEquiv_change {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) (p : M) (c d : CornerChartAt S.atlas p)
    (r : Module.Ray ℝ (⋀[ℝ]^n (tangentFiber S.atlas p))) :
    Module.Ray.map
      (determinantMap n ((chartCoordinates S p c).symm.trans (chartCoordinates S p d)))
      (chartRayEquiv S p c r) = chartRayEquiv S p d r := by
  rw [determinantMap_trans, rayMap_trans, determinantMap_symm, ← Module.Ray.map_symm]
  rw [chartRayEquiv, Equiv.symm_apply_apply]
  rfl

private def chartSignAt {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold n M} (o : CornerOrientation S) (p : M)
    (c : CornerChartAt S.atlas p) :=
  o.sign c.val c.property.1 ⟨p, c.property.2⟩

private theorem cornerRayField_exists_unique {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) (p : M) (o : CornerOrientation S) :
    ∃! r : Module.Ray ℝ (⋀[ℝ]^n (tangentFiber S.atlas p)),
      ∀ c : CornerChartAt S.atlas p, chartRayEquiv S p c r = standardRayEquiv n (chartSignAt o p c) := by
  obtain ⟨a, ha, hp⟩ := S.maximal.1.1 p
  let c : CornerChartAt S.atlas p := ⟨a, ha, hp⟩
  let r := (chartRayEquiv S p c).symm (standardRayEquiv n (chartSignAt o p c))
  have hr : chartRayEquiv S p c r = standardRayEquiv n (chartSignAt o p c) :=
    Equiv.apply_symm_apply _ _
  refine ⟨r, fun d => ?_, fun s hs => (chartRayEquiv S p c).injective ((hs c).trans hr.symm)⟩
  let H := SmoothManifolds.CornerFaceOrientations.cornerTransitionExtension c.val d.val
    (S.maximal.1.2 _ c.property.1 _ d.property.1) p c.property.2 d.property.2
  rw [← chartRayEquiv_change S p c d, hr]
  apply (standard_transport_iff _ _ _).mpr
  rw [chartCoordinates_change S p c d H]
  exact o.compatible _ _ c.property.1 d.property.1 p c.property.2 d.property.2 H

private def orientationToRays {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) (o : CornerOrientation S) : CornerDeterminantOrientation S := by
  refine ⟨fun p => (cornerRayField_exists_unique S p o).exists.choose, fun c hc => ?_⟩
  refine ⟨o.sign c hc, o.locallyConstant c hc, fun p E hE => ?_⟩
  let a : CornerChartAt S.atlas p.val := ⟨c, hc, p.property⟩
  have he : E = chartCoordinates S p.val a :=
    LinearEquiv.ext fun v => (hE v).trans (chartCoordinates_apply S p.val a v).symm
  rw [he]
  change IsPositive (chartRayEquiv S p.val a _) (signValue (chartSignAt o p.val a) • coordinateVolume n)
  rw [(cornerRayField_exists_unique S p.val o).exists.choose_spec a]
  exact standard_positive _

private theorem orientationToRays_spec {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) (o : CornerOrientation S) (p : M)
    (c : CornerChartAt S.atlas p) :
    chartRayEquiv S p c ((orientationToRays S o).val p) =
      standardRayEquiv n (chartSignAt o p c) :=
  (cornerRayField_exists_unique S p o).exists.choose_spec c

set_option maxHeartbeats 650000 in
private theorem orientationToRays_bijective {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) : Function.Bijective (orientationToRays S) := by
  classical
  constructor
  · intro a b hab
    have he : a.sign = b.sign := by
      funext c hc p
      let d : CornerChartAt S.atlas p.val := ⟨c, hc, p.property⟩
      apply (standardRayEquiv n).injective
      change standardRayEquiv n (chartSignAt a p.val d) =
        standardRayEquiv n (chartSignAt b p.val d)
      rw [← orientationToRays_spec S a p.val d, ← orientationToRays_spec S b p.val d, hab]
    cases a
    cases b
    cases he
    rfl
  · intro r
    choose s hloc hpos using r.property
    have hr (p : M) (c : CornerChartAt S.atlas p) :
        chartRayEquiv S p c (r.val p) =
          standardRayEquiv n (s c.val c.property.1 ⟨p, c.property.2⟩) :=
      positive_ray_eq
        (hpos c.val c.property.1 ⟨p, c.property.2⟩ _ (chartCoordinates_apply S p c))
        (standard_positive _)
    let o : CornerOrientation S :=
      ⟨s, hloc, by
        intro c d hc hd p hp hq H
        let a : CornerChartAt S.atlas p := ⟨c, hc, hp⟩
        let b : CornerChartAt S.atlas p := ⟨d, hd, hq⟩
        rw [← chartCoordinates_change S p a b H]
        apply (standard_transport_iff _ _ _).mp
        rw [← hr p a, ← hr p b, chartRayEquiv_change]⟩
    refine ⟨o, ?_⟩
    apply Subtype.ext
    funext p
    change (orientationToRays S o).val p = r.val p
    obtain ⟨c, hc, hp⟩ := S.maximal.1.1 p
    let a : CornerChartAt S.atlas p := ⟨c, hc, hp⟩
    apply (chartRayEquiv S p a).injective
    exact (orientationToRays_spec S o p a).trans (hr p a).symm

theorem determinant_orientation_equiv : determinant_orientation_equivType.{u} := by
  intro n M _ S
  refine ⟨Equiv.ofBijective _ (orientationToRays_bijective S), ?_⟩
  intro o c hc p E hE
  let a : CornerChartAt S.atlas p.val := ⟨c, hc, p.property⟩
  have he : E = chartCoordinates S p.val a :=
    LinearEquiv.ext fun v => (hE v).trans (chartCoordinates_apply S p.val a v).symm
  rw [he]
  change IsPositive (chartRayEquiv S p.val a ((orientationToRays S o).val p.val)) _
  rw [orientationToRays_spec S o p.val a]
  exact standard_positive _

section OrdinaryComparison

open Specs.Geo06.OutwardFirstOrientation (lastToFirst ordinaryCornerCoordinates)
open SmoothManifolds.CornerProducts (ordinaryCornerChart_source ordinaryCornerChart_val)
open SmoothManifolds.Corners (localFaceGerm_chart_surjective)
open scoped Classical
open private smooth_of_matching_charts from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary

private theorem ordinaryAtlas_changeCoordinates {d : ℕ} {a : SmoothManifolds.ModelKind}
    {M : Type u} [TopologicalSpace M] (S : SmoothManifold d a M)
    (E F : ModelOrthantCoordinates d a) :
    cornerMaximalExtension (ordinaryCornerAtlas E S.smoothStructure.val) =
      cornerMaximalExtension (ordinaryCornerAtlas F S.smoothStructure.val) := by
  have includeAtlas (G K : ModelOrthantCoordinates d a) :
      cornerMaximalExtension (ordinaryCornerAtlas G S.smoothStructure.val) ⊆
        cornerMaximalExtension (ordinaryCornerAtlas K S.smoothStructure.val) := by
    intro c hc e he
    obtain ⟨b, hb, rfl⟩ := he
    apply SmoothManifolds.Corners.cornerCompatible_of_cover
      (SmoothManifolds.CornerProducts.ordinary_atlas G S.smoothStructure.property.1).1 hc
    rintro _ ⟨f, hf, rfl⟩
    exact SmoothManifolds.CornerProducts.ordinary_compatible_between K G
      (S.smoothStructure.property.1.2 b hb f hf)
  exact Set.Subset.antisymm (includeAtlas E F) (includeAtlas F E)

private theorem lastToFirst_det_sign (n : ℕ) :
    Real.sign (ordinaryCornerCoordinates n).linearEquiv.toLinearMap.det = (-1 : ℝ)^n := by
  let L := (lastToFirst n).toLinearMap
  let A := LinearMap.toMatrix' L
  change Real.sign L.det = _
  rw [← LinearMap.det_toMatrix' L]
  change Real.sign A.det = _
  have hnormal (j : Fin (n+1)) :
      A 0 j = (Pi.single j (1 : ℝ) : Euclidean (n+1)) (Fin.last n) := by
    simp [A, L, LinearMap.toMatrix'_apply, lastToFirst]
  have htangent : A.submatrix (0 : Fin (n+1)).succAbove (Fin.last n).succAbove = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last]
    simp [A, L, LinearMap.toMatrix'_apply, lastToFirst, Fin.init, Matrix.one_apply,
      Pi.single_apply, eq_comm]
  have h := SmoothManifolds.Corners.determinant_single_row_signed A (Fin.last n) 0 1
    (by simp [hnormal]) (fun j hj => by simp [hnormal, Ne.symm hj])
  rw [htangent] at h
  simpa [SmoothManifolds.CornerFaceOrientations.real_sign_neg_one_pow_affine] using
    congrArg Real.sign h

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
variable (S : SmoothManifold (n + 1) .halfSpace M)
variable (R : CornerManifold (n + 1) M)
variable (hR : ordinaryCornerAtlas (ordinaryCornerCoordinates n) S.smoothStructure.val ⊆ R.atlas)

private theorem ordinary_zero_iff (c : ModelChart (n + 1) .halfSpace M)
    (hc : c ∈ S.smoothStructure.val) (p : M) (hp : p ∈ c.source) :
    ((ordinaryCornerChart (ordinaryCornerCoordinates n) c).2 p).val 0 = 0 ↔
      p ∈ intrinsicBoundary S := by
  rw [Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S c hc p hp]
  rw [ordinaryCornerChart_val]
  rfl

private theorem ordinary_chart_zero_constrained (c : ModelChart (n+1) .halfSpace M) :
    (0 : Fin (n+1)).val < (ordinaryCornerChart (ordinaryCornerCoordinates n) c).1.val := by
  change 0 < 1
  decide

include hR

private theorem ordinary_germ (c : ModelChart (n + 1) .halfSpace M)
    (hc : c ∈ S.smoothStructure.val) (p : M) (hp : p ∈ c.source) (g : LocalFaceGerm R p) :
    g.val = chartFaceGerm (ordinaryCornerChart (ordinaryCornerCoordinates n) c) p 0 ∧
      ((ordinaryCornerChart (ordinaryCornerCoordinates n) c).2 p).val 0 = 0 := by
  let d := ordinaryCornerChart (ordinaryCornerCoordinates n) c
  obtain ⟨i, hi⟩ := localFaceGerm_chart_surjective R d (hR ⟨c, hc, rfl⟩) p
    (by simpa only [d, ordinaryCornerChart_source] using hp) g
  have hactive := (Finset.mem_filter.mp i.property).2
  have hi0 : i.val = 0 := by
    apply Fin.ext
    have hlt : i.val.val < 1 := hactive.1
    change i.val.val = 0
    omega
  exact ⟨hi.trans (congrArg (chartFaceGerm d p) hi0), hi0 ▸ hactive.2⟩

private theorem ordinary_face_homeomorph :
    ∃ h : intrinsicBoundary S ≃ₜ ResolvedFaceSpace R,
      ∀ p : intrinsicBoundary S, ∀ z : ResolvedFaceSpace R,
        faceProjection R z = p.val ↔ z = h p := by
  have hmem (z : ResolvedFaceSpace R) : z.1 ∈ intrinsicBoundary S := by
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 z.1
    exact (ordinary_zero_iff S c hc z.1 hp).mp (ordinary_germ S R hR c hc z.1 hp z.2).2
  let f : ResolvedFaceSpace R → intrinsicBoundary S := fun z => ⟨z.1, hmem z⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p, g⟩ ⟨q, k⟩ he
      have hpq : p = q := congrArg Subtype.val he
      subst q
      obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
      exact congrArg (Sigma.mk p) (Subtype.ext
        ((ordinary_germ S R hR c hc p hp g).1.trans (ordinary_germ S R hR c hc p hp k).1.symm))
    · intro p
      obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.val
      let d := ordinaryCornerChart (ordinaryCornerCoordinates n) c
      have hpd : p.val ∈ d.2.source := by simpa only [d, ordinaryCornerChart_source] using hp
      let patch : ChartFacePatch d 0 :=
        ⟨p.val, hpd, (ordinary_zero_iff S c hc p.val hp).mpr p.property⟩
      exact ⟨chartFaceLift R d (hR ⟨c, hc, rfl⟩) 0 (ordinary_chart_zero_constrained c) patch,
        Subtype.ext rfl⟩
  have hcont : Continuous f := (SmoothManifolds.Corners.face_projection_continuous R).subtype_mk _
  have hclosed : IsClosedMap f := by
    intro A hA
    have hImage := (SmoothManifolds.Corners.face_projection_proper R).isClosedMap A hA
    have hEq : f '' A = Subtype.val ⁻¹' (faceProjection R '' A) := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, he⟩
        exact ⟨z, hz, Subtype.ext he⟩
    rw [hEq]
    exact hImage.preimage continuous_subtype_val
  let g := (Equiv.ofBijective f hf).toHomeomorphOfContinuousClosed hcont hclosed
  refine ⟨g.symm, fun p z => ?_⟩
  change z.1 = p.val ↔ z = g.symm p
  constructor
  · intro hz
    exact g.injective ((Subtype.ext hz : g z = p).trans (g.apply_symm_apply p).symm)
  · rintro rfl
    exact congrArg Subtype.val (g.apply_symm_apply p)

private theorem ordinary_sheet_mem (h : intrinsicBoundary S ≃ₜ ResolvedFaceSpace R)
    (hh : ∀ p : intrinsicBoundary S, ∀ z : ResolvedFaceSpace R,
      faceProjection R z = p.val ↔ z = h p)
    (c : ModelChart (n+1) .halfSpace M) (hc : c ∈ S.smoothStructure.val)
    (p : intrinsicBoundary S) :
    h p ∈ faceSheet R (ordinaryCornerChart (ordinaryCornerCoordinates n) c) 0 univ ↔
      p.val ∈ c.source := by
  have hp := (hh p (h p)).mpr rfl
  change (h p).1 = p.val at hp
  constructor
  · intro hq
    have hpc := hq.2.1
    rwa [ordinaryCornerChart_source, hp] at hpc
  · intro hpc
    have hz := ordinary_germ S R hR c hc (h p).1 (hp ▸ hpc) (h p).2
    exact ⟨mem_univ _, by rwa [ordinaryCornerChart_source, hp], hz.2, hz.1⟩

omit hR

theorem ordinary_boundary_orientation : ordinary_boundary_orientationType.{u} := by
  intro n M _ S B hB o q hq
  let E := ordinaryCornerCoordinates n
  obtain ⟨R, hRmax, hR⟩ := SmoothManifolds.CornerProducts.ordinary_corner_bridge S E
  obtain ⟨orient, horient⟩ := ordinary_orientation_equiv S E R hR
  let a := orient.symm o
  have ha : IsOrdinaryOrientation S E R hR a o := by
    simpa only [a, Equiv.apply_symm_apply] using horient (orient.symm o)
  obtain ⟨T, b, hb⟩ := SmoothManifolds.CornerFaceOrientations.resolved_orientation a
  obtain ⟨h, hh⟩ := ordinary_face_homeomorph S R hR
  obtain ⟨t, ht, _⟩ := (Geo06.ManifoldOrientations.signed_charts B q.val).mp q.property
  have hcanonical := hRmax.trans (ordinaryAtlas_changeCoordinates S E
    (Specs.Geo06.ResolvedCornerBoundary.ordinaryCoordinates (n + 1) .halfSpace))
  refine ⟨R, hR, a, T, b, h, hRmax, hcanonical, ha, hb, hh, t, ht, ?_⟩
  have hmatch : OrdinaryFaceChartsAgree S B b h t := by
    obtain ⟨s, hs, hsign⟩ := ha
    intro c hc f hf hfres hfnonempty
    let d := ordinaryCornerChart E c
    have hd : d ∈ R.atlas := hR ⟨c, hc, rfl⟩
    have hi : (0 : Fin (n + 1)).val < d.1.val := ordinary_chart_zero_constrained c
    obtain ⟨p₀⟩ := hfnonempty
    have hpc₀ : p₀.val.val ∈ c.source := by
      exact (congrArg (fun U => p₀.val ∈ U) hfres.1) ▸ p₀.property
    have hd₀ : p₀.val.val ∈ d.2.source := by rwa [ordinaryCornerChart_source]
    let patch : ChartFacePatch d 0 :=
      ⟨p₀.val.val, hd₀, (ordinary_zero_iff S c hc _ hpc₀).mpr p₀.val.property⟩
    obtain ⟨e, hecount, hesource, hcoord, _⟩ :=
      Geo06.ResolvedCornerBoundary.exists_face_chart d hd 0 hi ⟨patch⟩
    have hface : IsResolvedFaceChart R e := ⟨d, hd, 0, hi, hecount, hesource, hcoord⟩
    have he : e ∈ T.atlas := by
      rw [hb.1]
      exact SmoothManifolds.Corners.cornerAtlas_subset_maximalExtension
        (SmoothManifolds.Corners.resolved_face_atlas R) hface
    have hsheet (p : intrinsicBoundary S) :
        h p ∈ e.2.source ↔ p ∈ f.source := by
      rw [hesource, hfres.1]
      exact ordinary_sheet_mem S R hR h hh c hc p
    have hsource : e.2.source = h '' f.source := by
      ext z
      obtain ⟨p, rfl⟩ := h.surjective z
      change h p ∈ e.2.source ↔ ∃ p' ∈ f.source, h p' = h p
      exact (hsheet p).trans ⟨fun hp => ⟨p, hp, rfl⟩,
        fun ⟨p', hp', he⟩ => h.injective he ▸ hp'⟩
    refine ⟨e, he, hface, hsource, fun p => ?_⟩
    have hp : h p.val ∈ e.2.source := (hsheet p.val).mpr p.property
    have hpc : p.val.val ∈ c.source := by
      exact (congrArg (fun U => p.val ∈ U) hfres.1) ▸ p.property
    have hproj := (hh p.val (h p.val)).mpr rfl
    change (h p.val).1 = p.val.val at hproj
    have hdp : (h p.val).1 ∈ d.2.source := by
      change (h p.val).1 ∈ (ordinaryCornerChart E c).2.source
      rwa [ordinaryCornerChart_source, hproj]
    have hdelete := hcoord (h p.val) hp
    refine ⟨hp, ?_, ?_⟩
    · refine hdelete.trans ?_
      rw [hproj, ordinaryCornerChart_val]
      funext j
      simpa [E, ordinaryCornerCoordinates, lastToFirst, Fin.removeNth, Fin.init] using
        (hfres.2.2 p.val p.property j).symm
    · have hres := hb.2 d hd 0 hi e he hecount hesource hcoord (h p.val) hp hdp
      have hs' := hsign c hc ⟨p.val.val, hpc⟩
      have hbase := Geo06.OutwardFirstOrientation.boundary_chart_sign
        S B hB o q hq s t hs ht c hc f hf hfres p.val p.property hpc
      have hpoint : (⟨(h p.val).1, hdp⟩ : d.2.source) = ordinaryPoint E c ⟨p.val.val, hpc⟩ :=
        Subtype.ext hproj
      rw [hres, hbase, hs', hpoint]
      have hpow := lastToFirst_det_sign n
      change Real.sign E.linearEquiv.toLinearMap.det = _ at hpow
      rw [hpow]
      simp only [faceSign, Fin.val_zero, zero_add, pow_one]
      rw [pow_succ, mul_assoc, ← mul_assoc ((-1 : ℝ)^n), ← mul_pow]
      norm_num
      rfl

  refine ⟨hmatch, ?_⟩
  let F := Specs.Geo06.ResolvedCornerBoundary.ordinaryCoordinates n .euclidean
  let D := ordinaryCornerAtlas F B.smoothStructure.val
  have hD : IsSmoothCornerAtlas D :=
    SmoothManifolds.CornerProducts.ordinary_atlas F B.smoothStructure.property.1
  have hF (x : Euclidean n) : F.linearEquiv x = x := by
    cases n <;> rfl
  have hcharts (p : intrinsicBoundary S) :
      ∃ f ∈ D, p ∈ f.2.source ∧
        ∃ e ∈ T.atlas, e.2.source = h '' f.2.source ∧
          ∀ y ∈ f.2.source, (e.2 (h y)).val = (f.2 y).val := by
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.val
    obtain ⟨f, hf, hfres⟩ := hB.2 c hc ⟨⟨p, hp⟩⟩
    have hpf : p ∈ f.source := by rw [hfres.1]; exact hp
    obtain ⟨e, he, _, hes, hval⟩ := hmatch c hc f hf hfres ⟨⟨p, hpf⟩⟩
    refine ⟨ordinaryCornerChart F f, ⟨f, hf, rfl⟩, by rwa [ordinaryCornerChart_source],
      e, he, by rwa [ordinaryCornerChart_source], ?_⟩
    intro y hy
    rw [ordinaryCornerChart_source] at hy
    rw [ordinaryCornerChart_val, hF]
    exact (hval ⟨y, hy⟩).choose_spec.1
  change Specs.Geo06.CornerManifolds.CornerMapContDiffIn (⊤ : ℕ∞) D T.atlas h ∧
    Specs.Geo06.CornerManifolds.CornerMapContDiffIn (⊤ : ℕ∞) T.atlas D h.symm
  constructor
  · apply smooth_of_matching_charts hD T.maximal.1 h h.continuous
    intro p
    obtain ⟨f, hf, hp, e, he, hes, hv⟩ := hcharts p
    exact ⟨f, hf, hp, e, he, hes.symm, id, contDiff_id, hv⟩
  · apply smooth_of_matching_charts T.maximal.1 hD h.symm h.continuous_symm
    intro q
    obtain ⟨f, hf, hp, e, he, hes, hv⟩ := hcharts (h.symm q)
    have hq : q ∈ e.2.source := by
      rw [hes]
      exact ⟨h.symm q, hp, h.apply_symm_apply q⟩
    have himage : h.symm '' e.2.source = f.2.source := by
      rw [hes, Set.image_image]
      simp
    refine ⟨e, he, hq, f, hf, himage, id, contDiff_id, ?_⟩
    intro y hy
    have hy' : h.symm y ∈ f.2.source := by
      rw [← himage]
      exact mem_image_of_mem h.symm hy
    have hcoord := hv (h.symm y) hy'
    rw [h.apply_symm_apply] at hcoord
    exact hcoord.symm

end OrdinaryComparison

end Geo06.ResolvedFaceOrientation
