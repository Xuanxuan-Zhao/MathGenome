import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalTransfer
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.RauchData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalPositivity
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

noncomputable section

namespace Geo0702.Focal.FocalTransfer

open Set Filter MeasureTheory
open scoped Topology ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData
open P202.ConnectionData P202.CurveConnectionData P202.CurvatureData P202.MetricData
  P202.LeviCivitaData P202.GeodesicData P202.SecondVariationData P202.Geometry
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData Specs.Geo0702.Index.ParallelReduction
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.RauchData Specs.Geo0702.Focal.FocalTransfer
open Geo0702.Index.ParallelReduction

open private dot_single clamped_parallel clamped_velocity covariantDerivative_piecewise
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ParallelReduction

abbrev initialSegment : PrefixType := @Specs.Geo0702.Focal.FocalTransfer.initialSegment

universe u

private theorem constantOnInterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {F : ℝ → E}
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt F 0 (Icc a b) t) :
    ∀ t ∈ Icc a b, F t = F a :=
  constant_of_derivWithin_zero
    (fun t ht => (hF t ht).differentiableWithinAt)
    (fun t ht => (hF t (Ico_subset_Icc_self ht)).derivWithin
      (uniqueDiffOn_Icc hab t (Ico_subset_Icc_self ht)))

private abbrev AxisKernel {m : ℕ} (i : Fin m) :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).ker

section Frames

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  {D : EmbeddedSubmanifold S T f g h} {b : ℝ} (c : NormalSegment D b)

private theorem radial_mem_iff
    {t : Icc (0 : ℝ) b}
    (F : Euclidean m ≃ₗ[ℝ] TangentSpace T (c.segment.phase t).1) (i : Fin m)
    (hiso : ∀ x y, pairing h (c.segment.phase t).1 (F x) (F y) = dot x y)
    (haxis : F (Pi.single i 1) = (c.segment.phase t).2) (x : Euclidean m) :
    F x ∈ c.radialPerpendicular t ↔ x i = 0 := by
  change pairing h (c.segment.phase t).1 (c.segment.phase t).2 (F x) = 0 ↔ _
  rw [show pairing h (c.segment.phase t).1 (c.segment.phase t).2 (F x) =
    pairing h (c.segment.phase t).1 (F x) (c.segment.phase t).2 from h.symmetric _ _ _]
  rw [← haxis, hiso, dot_single]

private def radialFrame {t : Icc (0 : ℝ) b}
    (F : Euclidean m ≃ₗ[ℝ] TangentSpace T (c.segment.phase t).1) (i : Fin m)
    (hiso : ∀ x y, pairing h (c.segment.phase t).1 (F x) (F y) = dot x y)
    (haxis : F (Pi.single i 1) = (c.segment.phase t).2) :
    AxisKernel i ≃ₗ[ℝ] c.radialPerpendicular t where
  toFun x := ⟨F x.val, (radial_mem_iff c F i hiso haxis x.val).mpr x.property⟩
  invFun y := ⟨F.symm y.val, (radial_mem_iff c F i hiso haxis _).mp
    ((F.apply_symm_apply y.val).symm ▸ y.property)⟩
  left_inv x := Subtype.ext (F.symm_apply_apply x.val)
  right_inv y := Subtype.ext (F.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (F.map_add x.val y.val)
  map_smul' r x := Subtype.ext (F.map_smul r x.val)

variable {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase T}
  (hq : IsGeodesicOn T D.geometry.ambientLeviCivita I.carrier q)
  (hb : 0 < b) (hsub : Icc (0 : ℝ) b ⊆ I.carrier)
  (F : Frame h D.geometry.ambientLeviCivita I q)

local notation "γ" => restrictSegmentValue D.geometry.ambientLeviCivita I q hq hb hsub

private theorem parallel_coordinates_constant (V : (γ).Field)
    (hV : ∀ t ∈ Icc (0 : ℝ) b, HasCovariantDerivativeWithinAt D.geometry.ambientLeviCivita
      (baseCurve γ) ((γ).fieldRepresentative V) (Icc 0 b) t 0) :
    ∀ t : Icc (0 : ℝ) b, (F.atTime t.val).symm (V t) = (F.atTime 0).symm (V (γ).left) := by
  let X := clampCoordinates γ (coordinates γ (fun t => F.atTime t.val) V)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : HasDerivWithinAt X 0 (Icc 0 b) t := by
    have ht' := uniqueDiffOn_Icc hb t ht
    have hd' := (closed_derivative_iff h hq hb hsub F D.geometry.isAmbientLeviCivita V
      Subset.rfl ht ht' 0).mpr
    rw [map_zero] at hd'
    exact hd' (SecondVariation.hasCovariantDerivativeWithinAt_congr_field
      D.geometry.ambientLeviCivita ht (hV t ht)
      (fun r hr => ite_eq_left (show 0 ≤ r ∧ r ≤ b from hr)))
  intro t
  have he := constantOnInterval hb hd t.val t.property
  change (F.atTime (projIcc 0 b hb.le t.val).val).symm (V (projIcc 0 b hb.le t.val)) =
    (F.atTime (projIcc 0 b hb.le 0).val).symm (V (projIcc 0 b hb.le 0)) at he
  have hleft : projIcc 0 b hb.le 0 = (γ).left := projIcc_of_mem hb.le (γ).left.property
  have ht : projIcc 0 b hb.le t.val = t := projIcc_of_mem hb.le t.property
  exact (congrArg (fun w : Icc (0 : ℝ) b => (F.atTime w.val).symm (V w)) ht).symm.trans
    (he.trans (congrArg (fun w : Icc (0 : ℝ) b => (F.atTime w.val).symm (V w)) hleft))

end Frames

private theorem segment_eq_restriction {m : ℕ} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold m .euclidean N} {C : Connection (tangentBundle T)}
    {a b : ℝ} (γ : Segment C a b) {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase T}
    (hq : IsGeodesicOn T C I.carrier q) (hsub : Icc a b ⊆ I.carrier)
    (heq : ∀ t : Icc a b, q t.val = γ.phase t) :
    γ = restrictSegmentValue C I q hq γ.ordered hsub := by
  cases γ
  dsimp [restrictSegmentValue] at heq ⊢
  congr 1
  exact funext fun t => (heq t).symm

private theorem indexIntegrand_at_regular_time
    {m : ℕ} {N : Type u} [TopologicalSpace N] {T : SmoothManifold m .euclidean N}
    {C : Connection (tangentBundle T)} (h : RiemannianMetric T) (hC : IsLeviCivita h C)
    (R : CurvatureTensor T) {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase T}
    (hq : IsGeodesicOn T C I.carrier q) {s : ℝ} (hs : 0 < s) (hsub : Icc 0 s ⊆ I.carrier)
    (F : Frame h C I q) :
    let γ := restrictSegmentValue C I q hq hs hsub
    ∀ (V : γ.Field) (Q : Partition 0 s) (_ : ∀ k, FieldRegularOn 1 γ V (Q.piece k))
      (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) s) (_ : ∀ k, t ≠ Q.node k),
    let X := clampCoordinates γ (coordinates γ (fun z => F.atTime z.val) V)
    let z : Icc (0 : ℝ) s := ⟨t, Ioo_subset_Icc_self ht⟩
    DifferentiableAt ℝ X t ∧
      indexIntegrand h C R (baseCurve γ) 0 s (extendField γ V) (extendField γ V) t =
        dot (deriv X t) (deriv X t) -
          pairing h (q t).1 (R.val (q t).1 (V z) (q t).2 (q t).2) (V z) := by
  dsimp only
  intro V Q hQ t ht hn
  let γ := restrictSegmentValue C I q hq hs hsub
  let X := clampCoordinates γ (coordinates γ (fun z => F.atTime z.val) V)
  let z : Icc (0 : ℝ) s := ⟨t, Ioo_subset_Icc_self ht⟩
  have hm : t ∈ Icc (0 : ℝ) s := z.property
  have hu := uniqueDiffOn_Icc hs t hm
  obtain ⟨d, hd⟩ := covariantDerivative_piecewise hq hs hsub le_rfl V Q hQ ht hn
  have hclosed := (closed_derivative_iff h hq hs hsub F hC V Subset.rfl hm hu
    ((F.atTime (projIcc 0 s hs.le t).val).symm d)).mpr
  have hx : HasDerivWithinAt X ((F.atTime (projIcc 0 s hs.le t).val).symm d) (Icc 0 s) t :=
    hclosed (by
      change HasCovariantDerivativeWithinAt C (baseCurve γ) (extendField γ V) (Icc 0 s) t
        (F.atTime (projIcc 0 s hs.le t).val ((F.atTime (projIcc 0 s hs.le t).val).symm d))
      rwa [LinearEquiv.apply_symm_apply])
  have hxa := hx.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨hxa.differentiableAt, ?_⟩
  change _ = dot (deriv X t) (deriv X t) - _
  rw [hxa.deriv]
  unfold indexIntegrand
  rw [CurveCovariantDerivative.covariantDerivativeWithin_eq C hm hu hd,
    clamped_velocity hq hs hsub hm, extendField, ite_eq_left (show 0 ≤ t ∧ t ≤ s from hm)]
  let w := projIcc 0 s hs.le t
  have hw : w = z := projIcc_of_mem hs.le hm
  have aux (v : Icc (0 : ℝ) s) (hv : v = z) (D : TangentSpace T (q v.val).1) :
      pairing h (q v.val).1 D D -
          pairing h (q v.val).1 (R.val (q v.val).1 (V v) (q v.val).2 (q v.val).2) (V v) =
        dot ((F.atTime v.val).symm D) ((F.atTime v.val).symm D) -
          pairing h (q t).1 (R.val (q t).1 (V z) (q t).2 (q t).2) (V z) := by
    subst v
    have his := F.orthonormal t (hsub hm) ((F.atTime t).symm D) ((F.atTime t).symm D)
    simpa only [LinearEquiv.apply_symm_apply] using congrArg
      (fun a => a - pairing h (q t).1 (R.val (q t).1 (V z) (q t).2 (q t).2) (V z)) his
  exact aux w hw d


theorem indexComparison : IndexComparison.{u} := by
  classical
  intro n n' m M M' N N' _ _ _ _ S S' T T' f f' g g' h h' D D' b c c' P hP s hs hsb
  rcases c with ⟨p, ν, γ, starts, unit⟩
  rcases c' with ⟨p', ν', γ', starts', unit'⟩
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  obtain ⟨I', q', hsub', hq', heq'⟩ := γ'.extends_geodesic
  have e := segment_eq_restriction γ hq hsub heq
  have e' := segment_eq_restriction γ' hq' hsub' heq'
  generalize γ.ordered = hb at *
  generalize γ'.ordered = hb' at *
  subst γ
  subst γ'
  let γ := restrictSegmentValue D.geometry.ambientLeviCivita I q hq hb hsub
  let γ' := restrictSegmentValue D'.geometry.ambientLeviCivita I' q' hq' hb' hsub'
  let c : NormalSegment D b := ⟨p, ν, γ, starts, unit⟩
  let c' : NormalSegment D' b := ⟨p', ν', γ', starts', unit'⟩
  change ParallelIsometry c c' at P
  change MatchedComparison c c' P at hP
  let d := initialSegment c hs hsb
  let d' := initialSegment c' hs hsb
  have hsmall : Icc (0 : ℝ) s ⊆ I.carrier := fun _ ht => hsub ⟨ht.1, ht.2.trans hsb⟩
  have hsmall' : Icc (0 : ℝ) s ⊆ I'.carrier := fun _ ht => hsub' ⟨ht.1, ht.2.trans hsb⟩
  obtain ⟨F, hF⟩ := exists_adaptedFrame h D.geometry.isAmbientLeviCivita I q hq (hsub γ.left.property)
  obtain ⟨i, hi⟩ := hF (unit γ.left)
  obtain ⟨F', hF'⟩ := exists_adaptedFrame h' D'.geometry.isAmbientLeviCivita I' q' hq' (hsub' γ'.left.property)
  obtain ⟨j, hj⟩ := hF' (unit' γ'.left)
  let E := AxisKernel i
  let E' := AxisKernel j
  let B (t : Icc (0 : ℝ) b) : E ≃ₗ[ℝ] c.radialPerpendicular t :=
    radialFrame c (F.atTime t.val) i (F.orthonormal _ (hsub t.property)) (hi _ (hsub t.property))
  let B' (t : Icc (0 : ℝ) b) : E' ≃ₗ[ℝ] c'.radialPerpendicular t :=
    radialFrame c' (F'.atTime t.val) j (F'.orthonormal _ (hsub' t.property)) (hj _ (hsub' t.property))
  -- The parallel isometry is constant in the adapted frames.
  let A : E ≃ₗ[ℝ] E' := (B γ.left).trans ((P.equiv γ.left).trans (B' γ.left).symm)
  have hA (t : Icc (0 : ℝ) b) (x : E) : P.equiv t (B t x) = B' t (A x) := by
    let V : ∀ t, c.radialPerpendicular t := fun t => B t x
    have hV : IsParallel c V := fun r hr =>
      clamped_parallel h hq hb hsub F Subset.rfl hr x.val
    have hpar := P.parallel V hV
    have hconst := parallel_coordinates_constant hq' hb' hsub' F'
      (fun t => (P.equiv t (B t x)).val) hpar t
    apply Subtype.ext
    change (P.equiv t (B t x)).val = F'.atTime t.val (A x).val
    apply (F'.atTime t.val).symm.injective
    rw [LinearEquiv.symm_apply_apply, hconst]
    rfl
  have hnorm (x : E) : dot (A x).val (A x).val = dot x.val x.val := by
    have hp := P.preservesPairing γ.left (B γ.left x) (B γ.left x)
    rw [hA] at hp
    exact (F'.orthonormal _ (hsub' γ'.left.property) _ _).symm.trans
      (hp.trans (F.orthonormal _ (hsub γ.left.property) _ _))
  let L : Euclidean m →L[ℝ] Euclidean m :=
    (E'.subtype.comp (A.toLinearMap.comp E.subtype.leftInverse)).toContinuousLinearMap
  have hL (x : E) : L x.val = (A x).val := by
    change (A (E.subtype.leftInverse (E.subtype x))).val = _
    rw [LinearMap.leftInverse_apply_of_inj E.ker_subtype]
  change ∀ U : d.admissibleFields, _
  intro U
  have hU := (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff
    d U.val.val).mp U.property
  let u (t : Icc (0 : ℝ) s) : c.radialPerpendicular (timeInclusion hsb t) :=
    ⟨U.val.val t, hU.1 t⟩
  let W : d'.segment.Field := fun t => (P.equiv (timeInclusion hsb t) (u t)).val
  let X := clampCoordinates d.segment (coordinates d.segment (fun t => F.atTime t.val) U.val.val)
  let Y := clampCoordinates d'.segment (coordinates d'.segment (fun t => F'.atTime t.val) W)
  have hY (r : ℝ) : Y r = L (X r) := by
    let t := projIcc 0 s hs.le r
    let v := timeInclusion hsb t
    let x := (B v).symm (u t)
    have hx : B v x = u t := (B v).apply_symm_apply _
    change (F'.atTime t.val).symm (P.equiv v (u t)).val =
      L ((F.atTime t.val).symm (u t).val)
    rw [← hx, hA]
    change (F'.atTime t.val).symm (F'.atTime t.val (A x).val) =
      L ((F.atTime t.val).symm (F.atTime t.val x.val))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hL]
  have hXi (r : ℝ) : X r i = 0 := by
    let t := projIcc 0 s hs.le r
    let v := timeInclusion hsb t
    apply (radial_mem_iff c (t := v) (F.atTime t.val) i
      (F.orthonormal _ (hsub v.property)) (hi _ (hsub v.property)) (X r)).mp
    change F.atTime t.val ((F.atTime t.val).symm (u t).val) ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact (u t).property
  obtain ⟨Q, hQ⟩ := U.val.property
  have hWpieces (k : Fin (Q.interiorNodes + 1)) : FieldRegularOn 1 d'.segment W (Q.piece k) := by
    have hm := Q.piece_subset k
    apply (field_regular_iff h' hq' hs hsmall' F' 1 W hm).mpr
    intro t ht
    obtain ⟨a, ha, he⟩ := (field_regular_iff h hq hs hsmall F 1 U.val.val hm).mp (hQ k) t ht
    refine ⟨L ∘ a, L.contDiff.contDiffAt.comp t ha, ?_⟩
    filter_upwards [he] with r hr using (hY r).trans (congrArg L hr)
  have hu0 : u d.segment.left ∈ initialTangentSpace c := hU.2
  have hWnormal : W ∈ d'.normalFields := by
    apply (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff d' W).mpr
    exact ⟨fun t => (P.equiv (timeInclusion hsb t) (u t)).property, hP.1 _ hu0⟩
  let U' : d'.admissibleFields := ⟨⟨W, ⟨Q, hWpieces⟩⟩, hWnormal⟩
  refine ⟨U', fun t => ⟨(u t).property, rfl⟩, ?_⟩
  have hshape := hP.2.2 _ hu0
  rw [Geo0702.Focal.FocalData.NormalSegment.focalIndexForm_apply,
    Geo0702.Focal.FocalData.NormalSegment.focalIndexForm_apply]
  apply sub_le_sub _ hshape
  change indexIntegral h' (ambientCurvature D') d'.segment W W ≤
    indexIntegral h (ambientCurvature D) d.segment U.val.val U.val.val
  unfold indexIntegral P202.SecondVariationData.indexForm
  apply intervalIntegral.integral_mono_ae_restrict hs.le
    (Geo0702.Index.IndexParts.indexIntegrable h' (ambientCurvature D') U'.val U'.val)
    (Geo0702.Index.IndexParts.indexIntegrable h (ambientCurvature D) U.val U.val)
  -- Ordinary derivatives give the kinetic terms away from the subdivision nodes.
  let nodes := Finset.univ.image Q.node
  have hae : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), r ∉ (nodes : Set ℝ) := by
    rw [ae_iff]
    convert nodes.finite_toSet.measure_zero (volume : Measure ℝ) using 2
    ext r
    exact not_not
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc,
    ae_mono Measure.restrict_le_self hae] with r hr hnode
  have hn (k : Fin (Q.interiorNodes + 2)) : r ≠ Q.node k := fun he =>
    hnode (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, he.symm⟩)
  have hr' : r ∈ Ioo (0 : ℝ) s :=
    ⟨lt_of_le_of_ne hr.1 (Q.first ▸ (hn 0).symm),
      lt_of_le_of_ne hr.2 (Q.last ▸ hn (Fin.last (Q.interiorNodes + 1)))⟩
  obtain ⟨hx, hix⟩ := indexIntegrand_at_regular_time h D.geometry.isAmbientLeviCivita
    (ambientCurvature D) hq hs hsmall F U.val.val Q hQ r hr' hn
  obtain ⟨_, hiy⟩ := indexIntegrand_at_regular_time h' D'.geometry.isAmbientLeviCivita
    (ambientCurvature D') hq' hs hsmall' F' W Q
    hWpieces r hr' hn
  change DifferentiableAt ℝ X r at hx
  let t : Icc (0 : ℝ) s := ⟨r, hr⟩
  have hcurv := hP.2.1 (timeInclusion hsb t) (u t)
  have hder : deriv Y r = L (deriv X r) := by
    rw [show Y = L ∘ X from funext hY]
    exact (L.hasFDerivAt.comp_hasDerivAt r hx.hasDerivAt).deriv
  have hdi : deriv X r i = 0 := by
    have he := (hasDerivAt_pi.mp hx.hasDerivAt i).deriv
    rw [show (fun z => X z i) = 0 from funext hXi, deriv_zero] at he
    exact he.symm
  let w : E := ⟨deriv X r, hdi⟩
  have hkin : dot (deriv Y r) (deriv Y r) = dot (deriv X r) (deriv X r) := by
    rw [hder]
    change dot (L w.val) (L w.val) = dot w.val w.val
    rw [hL, hnorm]
  exact hiy.trans_le ((sub_le_sub hkin.le hcurv).trans_eq hix.symm)

open private represents from MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalMatrix

section Restriction

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  {D : EmbeddedSubmanifold S T f g h} {b : ℝ}

private theorem restrict_normalJet (c : NormalSegment D b) {s : ℝ} (hs : 0 < s)
    (hsb : s ≤ b) (J V : c.segment.Field) (hJV : c.IsNormalJacobiJet J V) :
    (initialSegment c hs hsb).IsNormalJacobiJet
      (fun t => J (timeInclusion hsb t)) (fun t => V (timeInclusion hsb t)) := by
  classical
  rcases c with ⟨p, ν, γ, starts, unit⟩
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  have e := segment_eq_restriction γ hq hsub heq
  generalize γ.ordered = hb at *
  subst γ
  let γ := restrictSegmentValue D.geometry.ambientLeviCivita I q hq hb hsub
  let c : NormalSegment D b := ⟨p, ν, γ, starts, unit⟩
  let d := initialSegment c hs hsb
  have hsmall : Icc (0 : ℝ) s ⊆ I.carrier := fun _ ht => hsub ⟨ht.1, ht.2.trans hsb⟩
  change c.IsNormalJacobiJet J V at hJV
  change d.IsNormalJacobiJet _ _
  have hC := D.geometry.isAmbientLeviCivita
  have hR := represents (D := D)
  obtain ⟨Jₒ, Vₒ, hsol, hres⟩ := (Geo0702.jacobiJet_extends
    h _ hC _ hR I q hq hb hsub J V).mp hJV.1
  refine ⟨(Geo0702.jacobiJet_extends h _ hC _ hR I q hq hs hsmall _ _).mpr
    ⟨Jₒ, Vₒ, hsol, fun t => hres (timeInclusion hsb t)⟩, ?_, hJV.2.2⟩
  have hn := (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff c J).mp hJV.2.1
  exact (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff d _).mpr
    ⟨fun t => hn.1 (timeInclusion hsb t), hn.2⟩

private theorem extend_normalJet (c : NormalSegment D b) {s : ℝ} (hs : 0 < s)
    (hsb : s ≤ b) (J V : (initialSegment c hs hsb).segment.Field)
    (hJV : (initialSegment c hs hsb).IsNormalJacobiJet J V) :
    ∃ J₁ V₁ : c.segment.Field, c.IsNormalJacobiJet J₁ V₁ ∧
      ∀ t : Icc (0 : ℝ) s, J₁ (timeInclusion hsb t) = J t ∧ V₁ (timeInclusion hsb t) = V t := by
  classical
  rcases c with ⟨p, ν, γ, starts, unit⟩
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  have e := segment_eq_restriction γ hq hsub heq
  generalize γ.ordered = hb at *
  subst γ
  let γ := restrictSegmentValue D.geometry.ambientLeviCivita I q hq hb hsub
  let c : NormalSegment D b := ⟨p, ν, γ, starts, unit⟩
  let d := initialSegment c hs hsb
  have hsmall : Icc (0 : ℝ) s ⊆ I.carrier := fun _ ht => hsub ⟨ht.1, ht.2.trans hsb⟩
  change d.IsNormalJacobiJet J V at hJV
  change ∃ J₁ V₁ : c.segment.Field, _
  have hC := D.geometry.isAmbientLeviCivita
  have hR := represents (D := D)
  obtain ⟨Jₒ, Vₒ, hsol, hres⟩ := (Geo0702.jacobiJet_extends
    h _ hC _ hR I q hq hs hsmall J V).mp hJV.1
  let J₁ : γ.Field := fun t => Jₒ t.val
  let V₁ : γ.Field := fun t => Vₒ t.val
  have hjet := (Geo0702.jacobiJet_extends
    h _ hC _ hR I q hq hb hsub J₁ V₁).mpr ⟨Jₒ, Vₒ, hsol, fun _ => ⟨rfl, rfl⟩⟩
  have hJleft : J₁ γ.left = J d.segment.left := (hres d.segment.left).1
  have hVleft : V₁ γ.left = V d.segment.left := (hres d.segment.left).2
  refine ⟨J₁, V₁, ⟨hjet, ?_, ?_⟩, hres⟩
  · obtain ⟨F, hF⟩ := exists_adaptedFrame h hC I q hq (hsub γ.left.property)
    obtain ⟨i, hi⟩ := hF (unit γ.left)
    have hn := (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff d J).mp hJV.2.1
    let Z := clampCoordinates d.segment (coordinates d.segment (fun t => F.atTime t.val) J)
    let Y := clampCoordinates γ (coordinates γ (fun t => F.atTime t.val) V₁)
    let X := clampCoordinates γ (coordinates γ (fun t => F.atTime t.val) J₁)
    let ZV := clampCoordinates d.segment (coordinates d.segment (fun t => F.atTime t.val) V)
    have hz (r : ℝ) : Z r i = 0 := by
      let t := projIcc 0 s hs.le r
      apply (radial_mem_iff d (t := t) (F.atTime t.val) i
        (F.orthonormal _ (hsmall t.property)) (hi _ (hsmall t.property)) (Z r)).mp
      change F.atTime t.val ((F.atTime t.val).symm (J t)) ∈ d.radialPerpendicular t
      rw [LinearEquiv.apply_symm_apply]
      exact hn.1 t
    have hcoord_left (K : γ.Field) (K₀ : d.segment.Field)
        (hK : K γ.left = K₀ d.segment.left) :
        clampCoordinates γ (coordinates γ (fun t => F.atTime t.val) K) 0 =
          clampCoordinates d.segment (coordinates d.segment (fun t => F.atTime t.val) K₀) 0 := by
      have hproj : projIcc 0 b hb.le 0 = γ.left := projIcc_of_mem hb.le γ.left.property
      have hproj' : projIcc 0 s hs.le 0 = d.segment.left := projIcc_of_mem hs.le d.segment.left.property
      exact (congrArg (fun t : Icc (0 : ℝ) b => (F.atTime t.val).symm (K t)) hproj).trans
        ((congrArg (F.atTime 0).symm hK).trans
          (congrArg (fun t : Icc (0 : ℝ) s => (F.atTime t.val).symm (K₀ t)) hproj').symm)
    have hy0 : Y 0 i = 0 := by
      have he := (jacobi_jet_iff h hq hs hsmall F hC (ambientCurvature D) J V).mp
        hJV.1 0 d.segment.left.property
      have hd := hasDerivWithinAt_pi.mp he.1 i
      change HasDerivWithinAt (fun r => Z r i) (ZV 0 i) (Icc 0 s) 0 at hd
      rw [show (fun r => Z r i) = 0 from funext hz] at hd
      have hv := HasDerivWithinAt.derivWithin hd (uniqueDiffOn_Icc hs 0 d.segment.left.property)
      rw [derivWithin_zero] at hv
      exact (congrFun (hcoord_left V₁ V hVleft) i).trans hv.symm
    have hx0 : X 0 i = 0 :=
      (congrFun (hcoord_left J₁ J hJleft) i).trans (hz 0)
    have he := (jacobi_jet_iff h hq hb hsub F hC (ambientCurvature D) J₁ V₁).mp hjet
    -- The velocity-axis components of both initial data vanish.
    have hy (r : ℝ) (hr : r ∈ Icc (0 : ℝ) b) : HasDerivWithinAt (fun t => Y t i) 0 (Icc 0 b) r := by
      have hd := hasDerivWithinAt_pi.mp (he r hr).2 i
      change HasDerivWithinAt _ (-(radial (ambientCurvature D) q F.atTime r (X r) i)) _ _ at hd
      rw [(radial_normal h hC _ hR F (hsub hr) i (hi _ (hsub hr)) (X r)).2, neg_zero] at hd
      exact hd
    have hx (r : ℝ) (hr : r ∈ Icc (0 : ℝ) b) : HasDerivWithinAt (fun t => X t i) 0 (Icc 0 b) r := by
      have hd := hasDerivWithinAt_pi.mp (he r hr).1 i
      change HasDerivWithinAt _ (Y r i) _ _ at hd
      rwa [constantOnInterval hb hy r hr, hy0] at hd
    apply (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff c J₁).mpr
    constructor
    · intro t
      have hproj : projIcc 0 b hb.le t.val = t := projIcc_of_mem hb.le t.property
      have heval : X t.val = (F.atTime t.val).symm (J₁ t) :=
        congrArg (fun r : Icc (0 : ℝ) b => (F.atTime r.val).symm (J₁ r)) hproj
      have ht := (constantOnInterval hb hx t.val t.property).trans hx0
      rw [heval] at ht
      have hm := (radial_mem_iff c (t := t) (F.atTime t.val) i
        (F.orthonormal _ (hsub t.property)) (hi _ (hsub t.property)) _).mpr ht
      have hcancel : F.atTime t.val ((F.atTime t.val).symm (J₁ t)) = J₁ t :=
        (F.atTime t.val).apply_symm_apply (J₁ t)
      exact hcancel ▸ hm
    · change c.initialFiber (J₁ γ.left) ∈ initialTangent D c.point
      rw [hJleft]
      exact hn.2
  · let proj := (Specs.Geo0702.Immersion.ImmersionData.tangentProjection D.immersion
      D.geometry.ambientMetric D.geometry.splitting p).comp c.initialFiber.toLinearMap
    change proj (V₁ γ.left) = -D.geometry.shape p ν (proj (J₁ γ.left))
    rw [hJleft, hVleft]
    exact hJV.2.2

end Restriction

open private jet_smul jet_left_unique from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ParallelReduction

theorem noFocalTransfer : NoFocalTransfer.{u} := by
  classical
  intro n n' m M M' N N' _ _ _ _ S S' T T' f f' g g' h h' D D' b c c' P hP hfree t ht hfocal
  obtain ⟨_, J, ⟨V, hJV⟩, hJ, hzero⟩ := hfocal
  let d := initialSegment c ht t.property.2
  let d' := initialSegment c' ht t.property.2
  let J₀ : d.segment.Field := fun r => J (timeInclusion t.property.2 r)
  let V₀ : d.segment.Field := fun r => V (timeInclusion t.property.2 r)
  have hjet : d.IsNormalJacobiJet J₀ V₀ := restrict_normalJet c ht t.property.2 J V hJV
  have hJ₀ : J₀ ≠ 0 := by
    intro he
    have hj : J c.segment.left = 0 := congrFun he d.segment.left
    have h0 : d.segment.IsJacobiJet (ambientCurvature D) 0 0 := by
      simpa only [zero_smul, Submodule.coe_zero] using jet_smul d.segment (0 : ℝ)
        (0 : jacobiFields d.segment (ambientCurvature D))
    have hz := hjet.1
    rw [he] at hz
    have hv : V c.segment.left = 0 := jet_left_unique d.segment hz h0
    obtain ⟨e, he'⟩ := jacobiInitialData h D.geometry.ambientLeviCivita
      D.geometry.isAmbientLeviCivita (ambientCurvature D) (represents (D := D)) c.segment
    let K : jacobiFields c.segment (ambientCurvature D) := ⟨J, ⟨V, hJV.1⟩⟩
    have hk : e K = e 0 := calc
      e K = (J c.segment.left, V c.segment.left) := he' K V hJV.1
      _ = 0 := Prod.ext hj hv
      _ = e 0 := e.toLinearMap.map_zero.symm
    exact hJ (congrArg Subtype.val (e.injective hk))
  have hdfree (r : Icc (0 : ℝ) t.val) (hr : 0 < r.val) : ¬ d'.IsFocalAt r := by
    rintro ⟨_, K, ⟨W, hKW⟩, hK, hKr⟩
    obtain ⟨K₁, W₁, hKW₁, hres⟩ := extend_normalJet c' ht t.property.2 K W hKW
    apply hfree (timeInclusion t.property.2 r) hr
    refine ⟨hr, K₁, ⟨W₁, hKW₁⟩, ?_, (hres r).1.trans hKr⟩
    intro he
    apply hK
    funext a
    exact (hres a).1.symm.trans (congrFun he (timeInclusion t.property.2 a))
  obtain ⟨U, hU, hgreen⟩ := Geo0702.Focal.FocalMatrix.focalGreen d J₀ V₀ hjet
  obtain ⟨U', hrel, hineq⟩ := indexComparison c c' P hP ht t.property.2 U
  have hfinish : U.val.val d.segment.right = 0 := by
    rw [hU]
    exact hzero
  have hgreen0 := hgreen U
  rw [hfinish, LinearMap.BilinForm.zero_right] at hgreen0
  have hfinish' : U'.val.val d'.segment.right = 0 := by
    obtain ⟨hm, he⟩ := hrel d.segment.right
    have hz : (⟨U.val.val d.segment.right, hm⟩ : c.radialPerpendicular
        (timeInclusion t.property.2 d.segment.right)) = 0 := Subtype.ext hfinish
    have hp := (congrArg (P.equiv (timeInclusion t.property.2 d.segment.right)) hz).trans
      ((P.equiv (timeInclusion t.property.2 d.segment.right)).toLinearMap.map_zero)
    exact he.trans (congrArg Subtype.val hp)
  have hU' : U' ≠ 0 := by
    intro he
    apply hJ₀
    rw [← hU]
    funext r
    obtain ⟨hm, hr⟩ := hrel r
    have hz : (P.equiv (timeInclusion t.property.2 r) ⟨U.val.val r, hm⟩).val = 0 :=
      hr.symm.trans (congrArg (fun W : d'.admissibleFields => W.val.val r) he)
    have hk := (P.equiv (timeInclusion t.property.2 r)).injective
      ((Subtype.ext hz).trans (map_zero _).symm)
    exact congrArg Subtype.val hk
  exact (not_lt_of_ge (hineq.trans_eq hgreen0))
    (Geo0702.Focal.FocalPositivity.focalPositivity d' hdfree U' hfinish' hU')

end Geo0702.Focal.FocalTransfer
