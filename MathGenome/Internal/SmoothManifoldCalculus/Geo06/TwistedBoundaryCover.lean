import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TwistedBoundaryCover
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TwistedFormsOnOrientationCover
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OutwardFirstOrientation
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 1600

noncomputable section

namespace Geo06.TwistedBoundaryCover

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.BoundaryOrientationData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open SmoothManifolds.TangentBundleData (FiberCoordinates)
open SmoothManifolds.OrientationData SmoothManifolds.OrientationCoverData
  SmoothManifolds.OrientationProductData SmoothManifolds.BoundaryOrientations
  SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.FormPullbackData SmoothManifolds.BundleOperationsData
  SmoothManifolds.CoveringData
open SmoothManifolds.OrientationResults (coordinateVector_ne_zero)
open Specs.Geo06.TwistedBoundaryCover Specs.Geo06.TwistedFormsOnOrientationCover
open Set Filter Topology Module
open scoped ContDiff

open private smoothIntoBoundary smoothComp from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OutwardFirstOrientation
open private normalWedgeMap coordinate_normal_bijective from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Boundary
open private chart_jacobian pullback_comp from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.TwistedFormsOnOrientationCover

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
variable {S : SmoothManifold (n + 1) a M}
variable {B : SmoothManifold n .euclidean (intrinsicBoundary S)}

private theorem negativeCoordinate {V : Type u} [AddCommGroup V] [Module ℝ V]
    (E : V ≃ₗ[ℝ] Euclidean (n + 1)) :
    E (-E.symm ((Pi.basisFun ℝ (Fin (n + 1))) (Fin.last n))) (Fin.last n) < 0 := by
  let z := (Pi.basisFun ℝ (Fin (n + 1))) (Fin.last n)
  have he : E (-E.symm z) = -z :=
    (E.map_neg (E.symm z)).trans (congrArg Neg.neg (E.apply_symm_apply z))
  have hz : (-z) (Fin.last n) < 0 := by simp [z, Pi.basisFun_apply]
  exact (congrArg (fun x : Euclidean (n + 1) => x (Fin.last n)) he).symm ▸ hz

private theorem ray_congr {V : Type u} [AddCommGroup V] [Module ℝ V] {x y : V}
    (h : x = y) (hx : x ≠ 0) (hy : y ≠ 0) : rayOfNeZero ℝ x hx = rayOfNeZero ℝ y hy := by
  subst y
  rfl

set_option maxHeartbeats 1600000 in
private def outwardRayEquiv (hB : IsNaturalBoundary S B) : OutwardRayEquiv B := by
  classical
  have hex : ∀ p : intrinsicBoundary S,
      ∃ A : DeterminantLine B p ≃ₗ[ℝ] DeterminantLine S p.val,
        ∀ (L : TangentSpace B p →ₗ[ℝ] TangentSpace S p.val),
          IsDifferential B S Subtype.val p L → ∀ v, IsOutward S p v →
          ∀ (r : DeterminantRay S p.val) (η : DeterminantLine B p),
            IsPositive r (A η) ↔ IsPositive r (normalWedge (n := n) L v η) := by
    intro p
    cases a with
    | euclidean =>
      exact False.elim (by simpa only [Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean S,
        mem_empty_iff_false] using p.property)
    | halfSpace =>
      obtain ⟨K⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists S
      obtain ⟨H⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists B
      obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p.val
      obtain ⟨b, hb, hface⟩ := hB.2 c hc ⟨⟨p, hpc⟩⟩
      have hpb : p ∈ b.source := hface.1.symm ▸ hpc
      obtain ⟨L, hL, huniq⟩ := SmoothManifolds.differential_exists B S Subtype.val hB.1 p
      let E := K.equiv c hc p.val hpc
      let v := -E.symm ((Pi.basisFun ℝ (Fin (n+1))) (Fin.last n))
      have hv : IsOutward S p v := by
        apply (outward_iff_coordinate S p c hc hpc E (K.isCoordinates c hc p.val hpc) v).mpr
        exact negativeCoordinate (n := n) (V := TangentSpace S p.val) E
      let W : DeterminantLine B p →ₗ[ℝ] DeterminantLine S p.val :=
        normalWedgeMap (n := n) L v
      have hW : Function.Bijective W :=
        coordinate_normal_bijective S B K H c hc b hb hface p hpb hpc L hL
      let A : DeterminantLine B p ≃ₗ[ℝ] DeterminantLine S p.val :=
        LinearEquiv.ofBijective W hW
      refine ⟨A, ?_⟩
      intro L' hL' w hw r η
      have heq : L' = L := huniq L' hL'
      subst L'
      obtain ⟨s, hs, _, hsη⟩ := Geo06.OutwardFirstOrientation.outward_independent S B hB p L hL v w hv hw
      have hsη' := hsη η
      have hr := @positive_smul_iff (DeterminantLine S p.val) _ _ r
        (normalWedge (n := n) L v η) s hs
      have hpred : IsPositive r (normalWedge (n := n) L v η) ↔
          IsPositive r (normalWedge (n := n) L w η) := by
        exact (congrArg (fun z : DeterminantLine S p.val => IsPositive r z) hsη').symm ▸ hr.symm
      exact hpred
  let A := fun p => Classical.choose (hex p)
  refine ⟨fun p => Module.Ray.map (A p).symm, ?_, ?_⟩
  · intro p r
    exact Module.Ray.map_neg _ _
  · intro p r L hL v hv η
    have h := positive_map_iff (A p).symm r (A p η)
    simpa only [LinearEquiv.symm_apply_apply] using
      h.trans (Classical.choose_spec (hex p) L hL v hv r η)

theorem outwardRayEquiv_exists : outwardRayEquiv_existsType.{u} := by
  intro n a M _ S B hB
  exact ⟨outwardRayEquiv hB⟩

private theorem boundary_cover_map_bijective
    (P : Cover S) (h : intrinsicBoundary P.manifold = projection S ⁻¹' intrinsicBoundary S)
    (R : OutwardRayEquiv B) : Function.Bijective (coverBoundaryMap P h R) := by
  let inv : Space B → intrinsicBoundary P.manifold := fun y =>
    ⟨⟨y.1.val, (R.ray y.1).symm y.2⟩, by rw [h]; exact y.1.property⟩
  have hl : Function.LeftInverse inv (coverBoundaryMap P h R) := by
    rintro ⟨⟨p, r⟩, hp⟩
    apply Subtype.ext
    exact Sigma.ext rfl (heq_of_eq ((R.ray ⟨p, (congrArg (fun T => (⟨p, r⟩ : Space S) ∈ T) h).mp hp⟩).symm_apply_apply r))
  have hr : Function.RightInverse inv (coverBoundaryMap P h R) := by
    rintro ⟨⟨p, hp⟩, r⟩
    exact Sigma.ext rfl (heq_of_eq ((R.ray ⟨p, hp⟩).apply_symm_apply r))
  exact ⟨hl.injective, hr.surjective⟩

private theorem boundaryProjection_smooth
    (hB : IsNaturalBoundary S B) (P : Cover S)
    (D : SmoothManifold n .euclidean (intrinsicBoundary P.manifold))
    (hD : IsNaturalBoundary P.manifold D)
    (h : intrinsicBoundary P.manifold = projection S ⁻¹' intrinsicBoundary S) :
    IsSmoothMap D B (boundaryProjection P h) :=
  smoothIntoBoundary D S B hB _ (smoothComp D P.manifold S Subtype.val (projection S)
    hD.1 P.covering.2.1)

private theorem memBulkChart
    {c : ModelChart (n + 1) a M} {b : ModelChart n .euclidean (intrinsicBoundary S)}
    (hface : IsFaceRestriction S c b) {p : intrinsicBoundary S} (hp : p ∈ b.source) :
    p.val ∈ c.source :=
  (congrArg (fun T : Set (intrinsicBoundary S) => p ∈ T) hface.1).mp hp

private def signedCoordinateRay (H : FiberCoordinates B)
    (b : ModelChart n .euclidean (intrinsicBoundary S)) (hb : b ∈ B.smoothStructure.val)
    (p : b.source) : DeterminantRay B p.val :=
  rayOfNeZero ℝ (((-1 : ℝ)^(n+1)) • coordinateVector H b hb p)
    (smul_ne_zero (pow_ne_zero _ (by norm_num)) (coordinateVector_ne_zero H b hb p))

set_option maxHeartbeats 1700000 in
private theorem signed_boundary_chart_ray
    {S : SmoothManifold (n + 1) .halfSpace M}
    {B : SmoothManifold n .euclidean (intrinsicBoundary S)}
    (hB : IsNaturalBoundary S B) (R : OutwardRayEquiv B)
    (K : FiberCoordinates S) (H : FiberCoordinates B)
    (c : ModelChart (n + 1) .halfSpace M) (hc : c ∈ S.smoothStructure.val)
    (b : ModelChart n .euclidean (intrinsicBoundary S)) (hb : b ∈ B.smoothStructure.val)
    (hface : IsFaceRestriction S c b) :
    ∀ p : b.source,
      R.ray p.val ((SmoothManifolds.OrientationCover.coordinateLocal K c hc).ray
        ⟨p.val.val, memBulkChart hface p.property⟩) =
      signedCoordinateRay H b hb p := by
  intro p
  let hpc : p.val.val ∈ c.source := memBulkChart hface p.property
  let E := K.equiv c hc p.val.val hpc
  let v := -E.symm ((Pi.basisFun ℝ (Fin (n+1))) (Fin.last n))
  have hv : IsOutward S p.val v := by
    apply (outward_iff_coordinate S p.val c hc hpc E (K.isCoordinates c hc p.val.val hpc) v).mpr
    exact negativeCoordinate (n := n) (V := TangentSpace S p.val.val) E
  let L := @Specs.Geo06.TangentDifferential.differentialValue n (n+1) .euclidean .halfSpace
    (intrinsicBoundary S) M _ _ B S Subtype.val hB.1 p.val
  have hL : IsDifferential B S Subtype.val p.val L :=
    @Geo06.TangentDifferential.differential_spec n (n+1) .euclidean .halfSpace
      (intrinsicBoundary S) M _ _ B S Subtype.val hB.1 p.val
  let s : ℝ := (-1 : ℝ) ^ (n + 1)
  let x := coordinateVector H b hb p
  let y := coordinateVector K c hc ⟨p.val.val, hpc⟩
  let r := (SmoothManifolds.OrientationCover.coordinateLocal K c hc).ray
    ⟨p.val.val, hpc⟩
  have hcoord : normalWedge (n := n) L v x = s • y :=
    normalWedge_coordinateVector S B K H c hc b hb hface p.val p.property hpc L hL
  have hsq : s * s = 1 := by
    dsimp only [s]
    rw [← mul_pow]
    norm_num
  have hw₁ := @normalWedge_smul_right (TangentSpace S p.val.val) (TangentSpace B p.val)
    inferInstance inferInstance inferInstance inferInstance n L s v x
  have hw₂ : s • (s • y) = y := by
    calc
      s • (s • y) = (s * s) • y := smul_smul s s y
      _ = (1 : ℝ) • y := congrArg (fun t : ℝ => t • y) hsq
      _ = y := one_smul ℝ y
  have hw := hw₁.trans ((congrArg (fun z : DeterminantLine S p.val.val => s • z) hcoord).trans hw₂)
  have hp' : IsPositive r y := ⟨coordinateVector_ne_zero K c hc _, rfl⟩
  have hpos := (R.positive p.val r L hL v hv (s • x)).mpr (hw.symm ▸ hp')
  exact hpos.choose_spec.symm

set_option maxHeartbeats 1200000 in
theorem lineComparison_in_chart : lineComparison_in_chartType.{u} := by
  intro n M _ S B hB R K H c hc b hb hface p t
  let r := chartRay K c hc ⟨p.val.val, memBulkChart hface p.property⟩
  let w := chartRay H b hb p
  change t.val ((R.ray p.val).symm w) = (-1 : ℝ) ^ (n + 1) * t.val r
  have h : R.ray p.val r = signedCoordinateRay H b hb p :=
    signed_boundary_chart_ray hB R K H c hc b hb hface p
  rcases Nat.even_or_odd (n + 1) with heven | hodd
  · have he : ((-1 : ℝ) ^ (n + 1)) • coordinateVector H b hb p =
        coordinateVector H b hb p :=
      (congrArg (fun a : ℝ => a • coordinateVector H b hb p) heven.neg_one_pow).trans
        (one_smul ℝ _)
    have hw : signedCoordinateRay H b hb p = w :=
      ray_congr he
        (smul_ne_zero (pow_ne_zero _ (by norm_num)) (coordinateVector_ne_zero H b hb p))
        (coordinateVector_ne_zero H b hb p)
    have hr : (R.ray p.val).symm w = r :=
      (R.ray p.val).symm_apply_eq.mpr (h.trans hw).symm
    rw [hr, heven.neg_one_pow, one_mul]
  · have he : ((-1 : ℝ) ^ (n + 1)) • coordinateVector H b hb p =
        -(coordinateVector H b hb p) :=
      (congrArg (fun a : ℝ => a • coordinateVector H b hb p) hodd.neg_one_pow).trans
        (neg_one_smul ℝ (coordinateVector H b hb p))
    have hw : signedCoordinateRay H b hb p = -w :=
      ray_congr he
        (smul_ne_zero (pow_ne_zero _ (by norm_num)) (coordinateVector_ne_zero H b hb p))
        (neg_ne_zero.mpr (coordinateVector_ne_zero H b hb p))
    have hneg : R.ray p.val (-r) = w := by
      rw [R.neg, h, hw]
      exact @neg_neg (DeterminantRay B p.val) inferInstance w
    have hr : (R.ray p.val).symm w = -r :=
      (R.ray p.val).symm_apply_eq.mpr hneg.symm
    rw [hr, hodd.neg_one_pow, neg_one_mul]
    exact t.property r

private theorem coverBoundaryMap_continuous
    (hB : IsNaturalBoundary S B) (P : Cover S)
    (h : intrinsicBoundary P.manifold = projection S ⁻¹' intrinsicBoundary S)
    (R : OutwardRayEquiv B) : Continuous (coverBoundaryMap P h R) := by
  classical
  cases a with
  | euclidean =>
    haveI : IsEmpty (intrinsicBoundary P.manifold) := ⟨fun z => by
      simpa only [Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean P.manifold,
        mem_empty_iff_false] using z.property⟩
    exact continuous_iff_continuousAt.mpr fun z => isEmptyElim z
  | halfSpace =>
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨K⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists S
    obtain ⟨H⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists B
    let p := boundaryProjection P h z
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.val
    obtain ⟨b, hb, hface⟩ := hB.2 c hc ⟨⟨p, hp⟩⟩
    let L := SmoothManifolds.OrientationCover.coordinateLocal K c hc
    have hlift (U : LocalOrientation S) (V : LocalOrientation B)
        (hU : U.domain = c.source) (hV : V.domain = b.source)
        (he : ∀ (y : b.source), R.ray y.val (U.ray ⟨y.val.val, hU.symm ▸
          (memBulkChart hface y.property)⟩) = V.ray ⟨y.val, hV.symm ▸ y.property⟩)
        (hz : z.val ∈ range U.lift) : ContinuousAt (coverBoundaryMap P h R) z := by
      let W := (Subtype.val : intrinsicBoundary P.manifold → Space S) ⁻¹' range U.lift
      have hW : IsOpen W := (SmoothManifolds.OrientationCover.isOpen_range_lift U).preimage
        continuous_subtype_val
      have hmem (w : W) : boundaryProjection P h w.val ∈ V.domain := by
        obtain ⟨x, hx⟩ := w.property
        have hxp : x.val = w.val.val.1 := congrArg Sigma.fst hx
        rw [hV, hface.1]
        change w.val.val.1 ∈ c.source
        exact hxp ▸ (hU ▸ x.property)
      have hpcont : Continuous (boundaryProjection P h) :=
        (SmoothManifolds.OrientationCover.continuous_projection.comp continuous_subtype_val).subtype_mk _
      apply ContinuousOn.continuousAt _ (hW.mem_nhds hz)
      rw [continuousOn_iff_continuous_domRestrict]
      have hcont := (SmoothManifolds.OrientationCover.continuous_lift V).comp
        ((hpcont.comp continuous_subtype_val).subtype_mk hmem)
      convert hcont using 1
      funext w
      obtain ⟨x, hx⟩ := w.property
      let y : b.source := ⟨boundaryProjection P h w.val, hV ▸ hmem w⟩
      have ex : x = (⟨y.val.val, hU.symm ▸ memBulkChart hface y.property⟩ : U.domain) :=
        Subtype.ext (congrArg Sigma.fst hx)
      have hx' : U.lift ⟨y.val.val, hU.symm ▸ memBulkChart hface y.property⟩ = w.val.val :=
        (congrArg U.lift ex).symm.trans hx
      have hheq : HEq (U.lift ⟨y.val.val, hU.symm ▸ memBulkChart hface y.property⟩).2
          w.val.val.2 := by
        exact (Sigma.ext_iff.mp hx').2
      have hray : w.val.val.2 = U.ray ⟨y.val.val, hU.symm ▸ (memBulkChart hface y.property)⟩ :=
        (eq_of_heq hheq).symm
      change (⟨y.val, R.ray y.val w.val.val.2⟩ : Space B) =
        ⟨y.val, V.ray ⟨y.val, hV.symm ▸ y.property⟩⟩
      rw [hray, he y]
    have useSheet (J : LocalOrientation B) (hdom : J.domain = b.source)
        (hr : ∀ y : b.source,
          R.ray y.val (L.ray ⟨y.val.val, memBulkChart hface y.property⟩) =
            J.ray ⟨y.val, hdom.symm ▸ y.property⟩) :
          ContinuousAt (coverBoundaryMap P h R) z := by
      rcases SmoothManifolds.OrientationResults.determinant_ray_eq_or_neg S p.val
        z.val.2 (L.ray ⟨p.val, hp⟩) with hz | hz
      · exact hlift L J rfl hdom hr ⟨⟨p.val, hp⟩, Sigma.ext rfl (heq_of_eq hz.symm)⟩
      · apply hlift (SmoothManifolds.OrientationCover.negateLocal L)
          (SmoothManifolds.OrientationCover.negateLocal J) rfl hdom
        · intro y
          exact (R.neg _ _).trans (congrArg Neg.neg (hr y))
        · exact ⟨⟨p.val, hp⟩, Sigma.ext rfl (heq_of_eq hz.symm)⟩
    let J := SmoothManifolds.OrientationCover.coordinateLocal H b hb
    rcases Nat.even_or_odd (n + 1) with heven | hodd
    · apply useSheet J rfl
      intro y
      have hs := signed_boundary_chart_ray hB R K H c hc b hb hface y
      have he : ((-1 : ℝ) ^ (n + 1)) • coordinateVector H b hb y =
          coordinateVector H b hb y :=
        (congrArg (fun t : ℝ => t • coordinateVector H b hb y) heven.neg_one_pow).trans
          (one_smul ℝ _)
      exact hs.trans (ray_congr he
        (smul_ne_zero (pow_ne_zero _ (by norm_num)) (coordinateVector_ne_zero H b hb y))
        (coordinateVector_ne_zero H b hb y))
    · apply useSheet (SmoothManifolds.OrientationCover.negateLocal J) rfl
      intro y
      have hs := signed_boundary_chart_ray hB R K H c hc b hb hface y
      have he : ((-1 : ℝ) ^ (n + 1)) • coordinateVector H b hb y =
          -(coordinateVector H b hb y) :=
        (congrArg (fun t : ℝ => t • coordinateVector H b hb y) hodd.neg_one_pow).trans
          (neg_one_smul ℝ (coordinateVector H b hb y))
      exact hs.trans (ray_congr he
        (smul_ne_zero (pow_ne_zero _ (by norm_num)) (coordinateVector_ne_zero H b hb y))
        (neg_ne_zero.mpr (coordinateVector_ne_zero H b hb y)))

private def coverBoundaryDiffeomorph
    (hB : IsNaturalBoundary S B) (P : Cover S) (Q : Cover B)
    (D : SmoothManifold n .euclidean (intrinsicBoundary P.manifold))
    (hD : IsNaturalBoundary P.manifold D)
    (h : intrinsicBoundary P.manifold = projection S ⁻¹' intrinsicBoundary S)
    (R : OutwardRayEquiv B) :
    Diffeomorph D.smoothStructure.val Q.manifold.smoothStructure.val := by
  let F := Equiv.ofBijective (coverBoundaryMap P h R) (boundary_cover_map_bijective P h R)
  have hc : Continuous F := coverBoundaryMap_continuous hB P h R
  have hp := boundaryProjection_smooth hB P D hD h
  have hclosed : IsClosedMap F := by
    letI := Q.manifold.topologicalManifold.secondCountable
    letI := Q.manifold.topologicalManifold.hausdorff
    apply IsProperMap.isClosedMap
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hc, fun K hK => ?_⟩
    have hcomp : IsProperMap (fun z : intrinsicBoundary P.manifold => z.val.1) :=
      (Geo06.TwistedFormsOnOrientationCover.projection_proper S).restrict
        (Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary P.manifold)
    refine (hcomp.isCompact_preimage (hK.image
      (continuous_subtype_val.comp SmoothManifolds.OrientationCover.continuous_projection))).of_isClosed_subset
      (hK.isClosed.preimage hc) ?_
    exact fun z hz => ⟨F z, hz, rfl⟩
  have hinv : Continuous F.symm := by
    rw [continuous_iff_isClosed]
    intro s hs
    rw [← F.image_eq_preimage_symm s]
    exact hclosed s hs
  have hleft : projection S ∘ Subtype.val ∘ F.symm = Subtype.val ∘ projection B := by
    funext y
    exact congrArg (fun t : Space B => t.1.val) (F.apply_symm_apply y)
  refine ⟨F, ?_, ?_⟩
  · exact SmoothManifolds.CoveringStructure.smooth_lift Q.manifold B D (projection B)
      Q.covering (boundaryProjection P h) F hp hc rfl
  · apply smoothIntoBoundary Q.manifold P.manifold D hD F.symm
    exact SmoothManifolds.CoveringStructure.smooth_lift P.manifold S Q.manifold (projection S)
      P.covering (Subtype.val ∘ projection B) (Subtype.val ∘ F.symm)
      (smoothComp Q.manifold B S (projection B) Subtype.val Q.covering.2.1 hB.1)
      (continuous_subtype_val.comp hinv) hleft

private theorem projection_has_outward_vector
    (P : Cover S)
    (h : intrinsicBoundary P.manifold = projection S ⁻¹' intrinsicBoundary S)
    (z : intrinsicBoundary P.manifold) :
    ∃ v : TangentSpace P.manifold z.val, IsOutward P.manifold z v ∧
      IsOutward S (boundaryProjection P h z) (P.tangent z.val v) := by
  cases a with
  | euclidean =>
    exact False.elim (by
      simpa only [Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean P.manifold,
        mem_empty_iff_false] using z.property)
  | halfSpace =>
    obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent S
    obtain ⟨A⟩ := Geo06.CotangentBundles.exists_cotangent P.manifold
    obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 z.val.1
    obtain ⟨q, hqz, hq⟩ := P.covering.1.isLocalHomeomorph z.val
    have hq' : EqOn q (projection S) q.source := fun x _ => congrFun hq.symm x
    have he := SmoothManifolds.OrientationCover.lifted_chart_mem P.manifold P.covering q hq' c hc
    have hz : z.val ∈ (q.trans c).source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hqz, by rw [mem_preimage, hq' hqz]; exact hp⟩
    let K := A.tangent.fiberCoordinates
    let J := C.tangent.fiberCoordinates
    let E := K.equiv (q.trans c) he z.val hz
    let G := J.equiv c hc z.val.1 hp
    let v := -E.symm ((Pi.basisFun ℝ (Fin (n+1))) (Fin.last n))
    have hv : E v (Fin.last n) < 0 := by
      exact negativeCoordinate (n := n) (V := TangentSpace P.manifold z.val) E
    refine ⟨v, ?_, ?_⟩
    · exact (outward_iff_coordinate P.manifold z (q.trans c) he hz E
        (K.isCoordinates _ _ _ _) v).mpr hv
    · apply (outward_iff_coordinate S (boundaryProjection P h z) c hc hp G
        (J.isCoordinates _ _ _ _) _).mpr
      have hj : G (P.tangent z.val v) = E v := chart_jacobian C P A q hq' c hc z.val hz hp v
      exact (congrArg (fun x : Euclidean (n + 1) => x (Fin.last n)) hj).symm ▸ hv

/-- Differentiate the two ways from the upstairs boundary into the bulk downstairs. -/
private theorem boundary_differentials_commute
    (hB : IsNaturalBoundary S B) (P : Cover S) (Q : Cover B)
    (D : SmoothManifold n .euclidean (intrinsicBoundary P.manifold))
    (hD : IsNaturalBoundary P.manifold D)
    (h : intrinsicBoundary P.manifold = projection S ⁻¹' intrinsicBoundary S)
    (R : OutwardRayEquiv B) (z : intrinsicBoundary P.manifold)
    (E : TangentSpace D z →ₗ[ℝ]
      TangentSpace Q.manifold ((coverBoundaryDiffeomorph hB P Q D hD h R).toEquiv z))
    (hE : IsDifferential D Q.manifold (coverBoundaryDiffeomorph hB P Q D hD h R).toEquiv z
      E) :
    (P.tangent z.val).toLinearMap.comp
        (@Specs.Geo06.TangentDifferential.differentialValue n (n + 1) .euclidean a
        (intrinsicBoundary P.manifold) (Space S) _ _ D P.manifold Subtype.val hD.1 z) =
      (Specs.Geo06.TangentDifferential.differentialValue B S Subtype.val hB.1
        (boundaryProjection P h z)).comp
        ((Q.tangent (coverBoundaryMap P h R z)).toLinearMap.comp E) := by
  let F := coverBoundaryDiffeomorph hB P Q D hD h R
  let f : intrinsicBoundary P.manifold → Space B := F.toEquiv
  let L := @Specs.Geo06.TangentDifferential.differentialValue n (n + 1) .euclidean a
        (intrinsicBoundary P.manifold) (Space S) _ _ D P.manifold Subtype.val hD.1 z
  let K := Specs.Geo06.TangentDifferential.differentialValue B S Subtype.val hB.1
    (boundaryProjection P h z)
  have hL := @Geo06.TangentDifferential.differential_spec n (n + 1) .euclidean a
        (intrinsicBoundary P.manifold) (Space S) _ _ D P.manifold Subtype.val hD.1 z
  have hK := Geo06.TangentDifferential.differential_spec B S Subtype.val hB.1
    (boundaryProjection P h z)
  have hp := boundaryProjection_smooth hB P D hD h
  have h₂ := SmoothManifolds.differential_comp D Q.manifold B f (projection B)
    F.contDiff_toFun Q.covering.2.1 z E (Q.tangent (f z)).toLinearMap hE
    (Q.differential (f z))
  have h₃ := SmoothManifolds.differential_comp D B S (boundaryProjection P h) Subtype.val
    hp hB.1 z ((Q.tangent (f z)).toLinearMap.comp E) K h₂ hK
  have h₁ := SmoothManifolds.differential_comp D P.manifold S Subtype.val (projection S)
    hD.1 P.covering.2.1 z L (P.tangent z.val).toLinearMap hL (P.differential z.val)
  exact (SmoothManifolds.differential_exists D S (Subtype.val ∘ boundaryProjection P h)
    (smoothComp D B S _ _ hp hB.1) z).unique h₁ h₃

private theorem determinant_ray_trans {U V W : Type u}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (d : ℕ)
    (A : U ≃ₗ[ℝ] V) (B : V ≃ₗ[ℝ] W) (r : Module.Ray ℝ (⋀[ℝ]^d U)) :
    Module.Ray.map (determinantMap d B) (Module.Ray.map (determinantMap d A) r) =
      Module.Ray.map (determinantMap d (A.trans B)) r :=
  SmoothManifolds.OrientationCover.determinant_ray_comp d A B (A.trans B) rfl r

private theorem fiber_pullback_commutes {U V W X Y : Type u}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (k : ℕ)
    (A : U →ₗ[ℝ] V) (B : V →ₗ[ℝ] W) (C : W →ₗ[ℝ] X)
    (L : U →ₗ[ℝ] Y) (N : Y →ₗ[ℝ] X)
    (h : N.comp L = C.comp (B.comp A)) (α α' : Fiber X k) (hα : α = α') :
    SmoothManifolds.FormPullbackData.fiberPullback k A
        (SmoothManifolds.FormPullbackData.fiberPullback k B
          (SmoothManifolds.FormPullbackData.fiberPullback k C α)) =
      SmoothManifolds.FormPullbackData.fiberPullback k L
        (SmoothManifolds.FormPullbackData.fiberPullback k N α') := by
  rw [hα, pullback_comp, pullback_comp, pullback_comp, h]

/-- At the matching point of the boundary cover, the inverse ray map recovers
the original bulk ray used to evaluate the twisted form. -/
private theorem lift_restrict_apply
    (hB : IsNaturalBoundary S B) (P : Cover S) (Q : Cover B)
    (h : intrinsicBoundary P.manifold = projection S ⁻¹' intrinsicBoundary S)
    (R : OutwardRayEquiv B) (z : intrinsicBoundary P.manifold)
    {k : ℕ} (β : TwistedField S k) :
    liftValue Q (restrictValue hB R β) (coverBoundaryMap P h R z) =
      fiberPullback (V := TangentSpace Q.manifold (coverBoundaryMap P h R z))
        (W := TangentSpace B (boundaryProjection P h z)) k
        (Q.tangent (coverBoundaryMap P h R z)).toLinearMap
        (fiberPullback (V := TangentSpace B (boundaryProjection P h z))
          (W := TangentSpace S z.val.1) k
          (Specs.Geo06.TangentDifferential.differentialValue B S Subtype.val hB.1
            (boundaryProjection P h z)) ((β z.val.1).val z.val.2)) := by
  let p := boundaryProjection P h z
  let y := coverBoundaryMap P h R z
  let K : TangentSpace B p →ₗ[ℝ] TangentSpace S p.val :=
    Specs.Geo06.TangentDifferential.differentialValue B S Subtype.val hB.1 p
  let J : TangentSpace Q.manifold y →ₗ[ℝ] TangentSpace B p := (Q.tangent y).toLinearMap
  let b : Fiber (TangentSpace S p.val) k := (β p.val).val z.val.2
  let b' : Fiber (TangentSpace S p.val) k := (β p.val).val ((R.ray p).symm (R.ray p z.val.2))
  have hb : b' = b := congrArg (β p.val).val ((R.ray p).symm_apply_apply z.val.2)
  let A := fiberPullback (V := TangentSpace B p) (W := TangentSpace S p.val) k K
  let C := fiberPullback (V := TangentSpace Q.manifold y) (W := TangentSpace B p) k J
  exact congrArg (fun α : Fiber (TangentSpace S p.val) k => C (A α)) hb

set_option maxHeartbeats 1000000 in
private theorem coverBoundary_pullback
    (hB : IsNaturalBoundary S B) (P : Cover S) (Q : Cover B)
    (D : SmoothManifold n .euclidean (intrinsicBoundary P.manifold))
    (hD : IsNaturalBoundary P.manifold D)
    (h : intrinsicBoundary P.manifold = projection S ⁻¹' intrinsicBoundary S)
    (R : OutwardRayEquiv B) :
    let F := coverBoundaryDiffeomorph hB P Q D hD h R
    ∀ {k : ℕ} (β : TwistedField S k),
      Specs.Geo06.FormPullback.smoothPullbackValue D Q.manifold F.toEquiv F.contDiff_toFun
        (liftValue Q (restrictValue hB R β)) =
      Specs.Geo06.FormPullback.smoothPullbackValue D P.manifold Subtype.val hD.1 (liftValue P β) := by
  let F := coverBoundaryDiffeomorph hB P Q D hD h R
  change ∀ {k : ℕ} (β : TwistedField S k),
    Specs.Geo06.FormPullback.smoothPullbackValue D Q.manifold F.toEquiv F.contDiff_toFun
      (liftValue Q (restrictValue hB R β)) =
    Specs.Geo06.FormPullback.smoothPullbackValue D P.manifold Subtype.val hD.1 (liftValue P β)
  intro k β
  let E (z : intrinsicBoundary P.manifold) :=
    @Specs.Geo06.TangentDifferential.differentialValue n n .euclidean .euclidean
      (intrinsicBoundary P.manifold) (Space B) _ _ D Q.manifold F.toEquiv F.contDiff_toFun z
  have hE := @Geo06.TangentDifferential.differential_spec n n .euclidean .euclidean
    (intrinsicBoundary P.manifold) (Space B) _ _ D Q.manifold F.toEquiv F.contDiff_toFun
  funext z
  let p := boundaryProjection P h z
  let K := @Specs.Geo06.TangentDifferential.differentialValue n (n + 1) .euclidean a
      (intrinsicBoundary S) M _ _ B S Subtype.val hB.1 p
  let L := @Specs.Geo06.TangentDifferential.differentialValue n (n + 1) .euclidean a
      (intrinsicBoundary P.manifold) (Space S) _ _ D P.manifold Subtype.val hD.1 z
  have hdiff := @boundary_differentials_commute n a M _ S B hB P Q D hD h R z (E z) (hE z)
  let J : TangentSpace Q.manifold (F.toEquiv z) →ₗ[ℝ] TangentSpace B p :=
    (Q.tangent (F.toEquiv z)).toLinearMap
  let N : TangentSpace P.manifold z.val →ₗ[ℝ] TangentSpace S p.val :=
    (P.tangent z.val).toLinearMap
  have hcomm : N.comp L = K.comp (J.comp (E z)) := hdiff
  let α : Fiber (TangentSpace S p.val) k := (β p.val).val z.val.2
  let A := fiberPullback (V := TangentSpace D z)
    (W := TangentSpace Q.manifold (F.toEquiv z)) k (E z)
  have hvalue := @lift_restrict_apply n a M _ S B hB P Q h R z k β
  have hleft := congrArg A hvalue
  have hright := @fiber_pullback_commutes
    (TangentSpace D z) (TangentSpace Q.manifold (F.toEquiv z))
    (TangentSpace B p) (TangentSpace S p.val) (TangentSpace P.manifold z.val)
    _ _ _ _ _ _ _ _ _ _ k (E z) J K L N hcomm α α rfl
  exact hleft.trans hright

set_option maxHeartbeats 5000000 in
theorem boundaryComparison : boundaryComparisonType.{u} := by
  intro n a M _ S B hB P Q o q ho hq D hD t ht
  let h := Geo06.TwistedFormsOnOrientationCover.intrinsicBoundary_eq_preimage P
  obtain ⟨R⟩ : Nonempty (OutwardRayEquiv B) := ⟨outwardRayEquiv hB⟩
  let F := coverBoundaryDiffeomorph hB P Q D hD h R
  refine ⟨R, F, h, fun _ => rfl, ?_, ?_, ?_⟩
  · intro z
    let z' : intrinsicBoundary P.manifold := ⟨deck S z.val,
      (congrArg (fun T : Set (Space S) => deck S z.val ∈ T) h).mpr
        (boundaryProjection P h z).property⟩
    have hz' : F.toEquiv z' = deck B (F.toEquiv z) :=
      Sigma.ext rfl (heq_of_eq (R.neg (boundaryProjection P h z) z.val.2))
    rw [← hz', F.toEquiv.symm_apply_apply]
  · intro E hE z
    let p := boundaryProjection P h z
    let L := @Specs.Geo06.TangentDifferential.differentialValue n (n + 1) .euclidean a
        (intrinsicBoundary P.manifold) (Space S) _ _ D P.manifold Subtype.val hD.1 z
    let K := @Specs.Geo06.TangentDifferential.differentialValue n (n + 1) .euclidean a
        (intrinsicBoundary S) M _ _ B S Subtype.val hB.1 p
    have hL := @Geo06.TangentDifferential.differential_spec n (n + 1) .euclidean a
        (intrinsicBoundary P.manifold) (Space S) _ _ D P.manifold Subtype.val hD.1 z
    have hK := @Geo06.TangentDifferential.differential_spec n (n + 1) .euclidean a
        (intrinsicBoundary S) M _ _ B S Subtype.val hB.1 p
    obtain ⟨v, hv, hv'⟩ := @projection_has_outward_vector n a M _ S P h z
    have hdiff := @boundary_differentials_commute n a M _ S B hB P Q D hD h R z (E z).toLinearMap (hE z)
    let E' : TangentSpace Q.manifold (F.toEquiv z) ≃ₗ[ℝ] TangentSpace B p :=
      Q.tangent (F.toEquiv z)
    let EP : TangentSpace P.manifold z.val ≃ₗ[ℝ] TangentSpace S p.val := P.tangent z.val
    let dP : DeterminantLine P.manifold z.val ≃ₗ[ℝ] DeterminantLine S p.val :=
      determinantMap (n + 1) EP
    let G : TangentSpace D z ≃ₗ[ℝ] TangentSpace B p := (E z).trans E'
    let dG : DeterminantLine D z ≃ₗ[ℝ] DeterminantLine B p := determinantMap n G
    let dE : DeterminantLine D z ≃ₗ[ℝ] DeterminantLine Q.manifold (F.toEquiv z) :=
      determinantMap n (E z)
    have hcomm : EP.toLinearMap.comp L = K.comp G.toLinearMap := hdiff
    have hG : Module.Ray.map dG (t.val z) = R.ray p z.val.2 := by
      apply ray_ext_positive (V := DeterminantLine B p)
      intro η
      obtain ⟨ξ, rfl⟩ := dG.surjective η
      have hw : dP (normalWedge (n := n) L v ξ) =
          normalWedge (n := n) K (EP v) (dG ξ) := by
        have h₁ := @normalWedge_map (TangentSpace P.manifold z.val) (TangentSpace D z)
          (TangentSpace S p.val) _ _ _ _ _ _ n L EP v ξ
        have h₂ := congrArg (fun A : TangentSpace D z →ₗ[ℝ] TangentSpace S p.val =>
          normalWedge (n := n) A (EP v) ξ) hcomm
        have h₃ := @normalWedge_source_equiv (TangentSpace S p.val) (TangentSpace D z)
          (TangentSpace B p) _ _ _ _ _ _ n K G.symm (EP v) ξ
        exact h₁.trans (h₂.trans (by simpa only [LinearEquiv.symm_symm] using h₃.symm))
      have hbulk : IsPositive (o.val z.val) (normalWedge (n := n) L v ξ) ↔
          IsPositive z.val.2 (normalWedge (n := n) K (EP v) (dG ξ)) := by
        have hpos := (@positive_map_iff (DeterminantLine P.manifold z.val)
          (DeterminantLine S p.val) _ _ _ _ dP
          (o.val z.val) (normalWedge (n := n) L v ξ)).symm
        have hoz : Module.Ray.map dP (o.val z.val) = z.val.2 :=
          ho P.tangent P.differential z.val
        exact hpos.trans (Iff.of_eq (congrArg₂ (fun (r : DeterminantRay S p.val)
          (w : DeterminantLine S p.val) => IsPositive r w) hoz hw))
      exact (positive_map_iff dG (t.val z) ξ).trans
        ((ht z L hL v hv ξ).trans (hbulk.trans (R.positive p _ K hK _ hv' _).symm))
    let J : DeterminantRay Q.manifold (F.toEquiv z) ≃ DeterminantRay B p :=
      Module.Ray.map (determinantMap n E')
    have hcomp := @determinant_ray_trans
      (TangentSpace D z) (TangentSpace Q.manifold (F.toEquiv z)) (TangentSpace B p)
      _ _ _ _ _ _ n (E z) E' (t.val z)
    have hqz : J (q.val (F.toEquiv z)) = R.ray p z.val.2 :=
      hq Q.tangent Q.differential (F.toEquiv z)
    exact J.injective (hcomp.trans (hG.trans hqz.symm))
  · exact @coverBoundary_pullback n a M _ S B hB P Q D hD h R

abbrev OutwardRayEquiv : OutwardRayEquivType.{u} := @OutwardRayEquivValue.{u}
abbrev lineComparison : lineComparisonType.{u} := @lineComparisonValue.{u}
abbrev restrictValue : restrictValueType.{u} := @restrictValueValue.{u}
abbrev boundaryProjection : boundaryProjectionType.{u} := @boundaryProjectionValue.{u}
abbrev coverBoundaryMap : coverBoundaryMapType.{u} := @coverBoundaryMapValue.{u}

end Geo06.TwistedBoundaryCover
