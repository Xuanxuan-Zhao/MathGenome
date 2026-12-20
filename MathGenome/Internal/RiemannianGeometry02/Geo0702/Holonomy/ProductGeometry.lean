import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ProductGeometry
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ProductCurvature
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LeviCivita
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SmoothMetrics

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Geo0702.Holonomy.ProductGeometry

open SmoothManifolds (ModelKind differential differential_spec)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData SmoothManifolds.PartitionData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Holonomy.ProductMetric (HasProductPairing)
open Specs.Geo0702.Holonomy.ProductGeometry
open P202.ConnectionData P202.LeviCivitaData P202.MetricData P202.CurvatureData
  P202.TorsionMetricData
open Filter Set
open scoped Topology

universe u

section Product

variable {n m : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {P : SmoothManifold (n + m) k (M × N)}

private noncomputable def tangentEquiv (hP : IsOrdinaryProduct S T P) (p : M × N) :
    TangentSpace P p ≃ₗ[ℝ] (TangentSpace S p.1 × TangentSpace T p.2) :=
  Classical.choose (Geo06.ProductTangentSpaces.differential_product S T P hP p)

private theorem tangentEquiv_apply (hP : IsOrdinaryProduct S T P) (p : M × N)
    (v : TangentSpace P p) : tangentEquiv hP p v = projections hP p v :=
  LinearMap.congr_fun
    (Classical.choose_spec (Geo06.ProductTangentSpaces.differential_product S T P hP p)) v

private theorem bundleBase_open {d : ℕ} {c : ModelKind} {L : Type u} [TopologicalSpace L]
    {A : SmoothManifold d c L} (i : TangentIndex A) :
    IsOpen ((tangentBundle A).baseSet i) :=
  (tangentBundle A).trivialization_baseSet i ▸ ((tangentBundle A).trivialization i).open_baseSet

theorem fieldLifts : FieldLifts.{u} := by
  intro n m a b k M N _ _ S T P hP X Y
  let z (p : M × N) := (tangentEquiv hP p).symm (X.val p.1, Y.val p.2)
  have hz (p : M × N) : projections hP p (z p) = (X.val p.1, Y.val p.2) := by
    rw [← tangentEquiv_apply]
    exact (tangentEquiv hP p).apply_symm_apply _
  refine ⟨⟨z, ?_⟩, hz⟩
  change SmoothManifolds.SectionExtensionData.SmoothSection (tangentBundle P) z
  intro p
  let B := tangentBundle P
  let A := tangentBundle S
  let D := tangentBundle T
  obtain ⟨i, hi⟩ := B.covers p
  obtain ⟨j, hj⟩ := A.covers p.1
  obtain ⟨l, hl⟩ := D.covers p.2
  let v (q : M × N) (s : Fin (n + m)) :=
    (B.trivialization i).symm q (Pi.single s 1)
  let fstMap := differential P S Prod.fst hP.1.1
  let sndMap := differential P T Prod.snd hP.1.2.1
  let f (q : M × N) (s : Fin (n + m)) :=
    (A.trivialization j ⟨q.1, fstMap q (v q s)⟩).2
  let g (q : M × N) (s : Fin (n + m)) :=
    (D.trivialization l ⟨q.2, sndMap q (v q s)⟩).2
  let J := SmoothManifolds.BundleOperations.sumCoordinates n m
  let L (q : M × N) := SmoothManifolds.QuotientBundles.columnOperator
    (fun s => J (f q s, g q s))
  have hL : VectorSmoothAt P.smoothStructure.val L p := by
    apply SmoothManifolds.BundleOperations.columnOperator_smooth
    intro s
    have hv := P202.Geometry.SmoothMetrics.localFrame_smoothAt i s p hi
    have hf := P202.Geometry.SmoothMetrics.differential_totalMap_smooth Prod.fst hP.1.1 fstMap
      (differential_spec P S Prod.fst hP.1.1)
    have hg := P202.Geometry.SmoothMetrics.differential_totalMap_smooth Prod.snd hP.1.2.1 sndMap
      (differential_spec P T Prod.snd hP.1.2.1)
    have hf' : VectorSmoothAt P.smoothStructure.val (fun q => f q s) p :=
      (SmoothManifolds.Frames.trivializationCoordinates_smoothAt A j
        ⟨p.1, fstMap p (v p s)⟩ hj).comp
        (g := fun q => ⟨q.1, fstMap q (v q s)⟩) A.totalManifold.smoothStructure.property.1.1
        (SmoothManifolds.manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
          hv (hf ⟨p, v p s⟩))
    have hg' : VectorSmoothAt P.smoothStructure.val (fun q => g q s) p :=
      (SmoothManifolds.Frames.trivializationCoordinates_smoothAt D l
        ⟨p.2, sndMap p (v p s)⟩ hl).comp
        (g := fun q => ⟨q.2, sndMap q (v q s)⟩) D.totalManifold.smoothStructure.property.1.1
        (SmoothManifolds.manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
          hv (hg ⟨p, v p s⟩))
    exact (hf'.prod hg').postcomp J.toContinuousLinearEquiv.contDiff
  let e (q : M × N) (hqi : q ∈ B.baseSet i)
      (hqj : q.1 ∈ A.baseSet j) (hql : q.2 ∈ D.baseSet l) :=
    ((B.fiberCoordinates i q hqi).symm.trans (tangentEquiv hP q)).trans
      (((A.fiberCoordinates j q.1 hqj).prodCongr (D.fiberCoordinates l q.2 hql)).trans J)
  have he (q : M × N) (hqi : q ∈ B.baseSet i)
      (hqj : q.1 ∈ A.baseSet j) (hql : q.2 ∈ D.baseSet l) :
      L q = (e q hqi hqj hql).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    change (L q).toLinearMap = (e q hqi hqj hql).toLinearMap
    apply (Pi.basisFun ℝ (Fin (n + m))).ext
    intro s
    rw [Pi.basisFun_apply]
    change L q (Pi.single s 1) = e q hqi hqj hql (Pi.single s 1)
    rw [show L q (Pi.single s 1) = J (f q s, g q s) from
      SmoothManifolds.QuotientBundles.columnOperator_single _ _]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_symm_apply,
      SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply, tangentEquiv_apply]
    rfl
  have hInv : (L p).IsInvertible := by
    rw [he p hi hj hl]
    exact ContinuousLinearMap.isInvertible_equiv
  let w (q : M × N) := J ((A.trivialization j ⟨q.1, X.val q.1⟩).2,
    (D.trivialization l ⟨q.2, Y.val q.2⟩).2)
  have hw : VectorSmoothAt P.smoothStructure.val w p := by
    have hX := (SmoothManifolds.Frames.trivializationCoordinates_smoothAt A j
      ⟨p.1, X.val p.1⟩ hj).comp (g := fun q => ⟨q, X.val q⟩) A.totalManifold.smoothStructure.property.1.1 (X.property p.1)
    have hY := (SmoothManifolds.Frames.trivializationCoordinates_smoothAt D l
      ⟨p.2, Y.val p.2⟩ hl).comp (g := fun q => ⟨q, Y.val q⟩) D.totalManifold.smoothStructure.property.1.1 (Y.property p.2)
    exact ((hX.comp S.smoothStructure.property.1.1 (hP.1.1 p)).prod
      (hY.comp T.smoothStructure.property.1.1 (hP.1.2.1 p))).postcomp
        J.toContinuousLinearEquiv.contDiff
  apply SmoothManifolds.Frames.smoothAt_from_trivialization B P.smoothStructure.property.1
    i hi (SmoothManifolds.manifoldContDiff_id ⊤ _ P.smoothStructure.property.1 p)
    (hL.inverse hInv |>.clm_apply hw) (fun _ => rfl)
  filter_upwards [(bundleBase_open i).mem_nhds hi,
    (hP.1.1 p).1.preimage_mem_nhds ((bundleBase_open j).mem_nhds hj),
    (hP.1.2.1 p).1.preimage_mem_nhds ((bundleBase_open l).mem_nhds hl)] with q hqi hqj hql
  change (B.trivialization i ⟨q, z q⟩).2 = (L q).inverse (w q)
  rw [he q hqi hqj hql, ContinuousLinearMap.inverse_equiv]
  change B.fiberCoordinates i q hqi (z q) = (e q hqi hqj hql).symm (w q)
  apply (e q hqi hqj hql).injective
  rw [LinearEquiv.apply_symm_apply]
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, tangentEquiv_apply, hz]
  rfl

open P202.Geometry.LeviCivita
  (action_related_at bracket_related_at pairing_ext fieldPairing fieldPairing_apply
    koszul_of_leviCivita)

private theorem bracket_lifts {hP : IsOrdinaryProduct S T P}
    {X X' : Field S} {Y Y' : Field T} {Z Z' : Field P}
    (hZ : IsFieldLift hP X Y Z) (hZ' : IsFieldLift hP X' Y' Z') :
    IsFieldLift hP (bracket X X') (bracket Y Y') (bracket Z Z') := by
  intro p
  apply Prod.ext
  · exact bracket_related_at Prod.fst hP.1.1 _ (differential_spec P S Prod.fst hP.1.1)
      Z Z' X X' p (Eventually.of_forall fun q => congrArg Prod.fst (hZ q))
      (Eventually.of_forall fun q => congrArg Prod.fst (hZ' q))
  · exact bracket_related_at Prod.snd hP.1.2.1 _ (differential_spec P T Prod.snd hP.1.2.1)
      Z Z' Y Y' p (Eventually.of_forall fun q => congrArg Prod.snd (hZ q))
      (Eventually.of_forall fun q => congrArg Prod.snd (hZ' q))

variable {hP : IsOrdinaryProduct S T P}
    {g : RiemannianMetric S} {h : RiemannianMetric T} {G : RiemannianMetric P}

private theorem lifted_pairing (hG : HasProductPairing hP g h G)
    {X X' : Field S} {Y Y' : Field T} {Z Z' : Field P}
    (hZ : IsFieldLift hP X Y Z) (hZ' : IsFieldLift hP X' Y' Z') (p : M × N) :
    pairing G p (Z.val p) (Z'.val p) =
      pairing g p.1 (X.val p.1) (X'.val p.1) + pairing h p.2 (Y.val p.2) (Y'.val p.2) := by
  calc
    _ = pairing g p.1 (projections hP p (Z.val p)).1 (projections hP p (Z'.val p)).1 +
        pairing h p.2 (projections hP p (Z.val p)).2 (projections hP p (Z'.val p)).2 :=
      hG p (Z.val p) (Z'.val p)
    _ = _ := by rw [hZ p, hZ' p]

private theorem lifted_pairing_derivative (hG : HasProductPairing hP g h G)
    {X X' X'' : Field S} {Y Y' Y'' : Field T} {Z Z' Z'' : Field P}
    (hZ : IsFieldLift hP X Y Z) (hZ' : IsFieldLift hP X' Y' Z')
    (hZ'' : IsFieldLift hP X'' Y'' Z'') (p : M × N) :
    scalarDerivative P (fun q => pairing G q (Z'.val q) (Z''.val q)) p (Z.val p) =
      scalarDerivative S (fun q => pairing g q (X'.val q) (X''.val q)) p.1 (X.val p.1) +
      scalarDerivative T (fun q => pairing h q (Y'.val q) (Y''.val q)) p.2 (Y.val p.2) := by
  let F := fieldPairing g X' X''
  let H := fieldPairing h Y' Y''
  let f := SmoothManifolds.VectorFields.composeGlobal P S Prod.fst hP.1.1 F
  let j := SmoothManifolds.VectorFields.composeGlobal P T Prod.snd hP.1.2.1 H
  have he : fieldPairing G Z' Z'' = f + j := by
    apply Subtype.ext
    funext q
    exact lifted_pairing hG hZ' hZ'' q
  change scalarDerivative P (fieldPairing G Z' Z'').val p (Z.val p) =
    scalarDerivative S F.val p.1 (X.val p.1) + scalarDerivative T H.val p.2 (Y.val p.2)
  rw [he, P202.Geometry.ConnectionForms.scalarDerivative_global,
    P202.Geometry.ConnectionForms.scalarDerivative_global,
    P202.Geometry.ConnectionForms.scalarDerivative_global, map_add]
  change (act P Z f).val p + (act P Z j).val p = _
  rw [action_related_at Prod.fst hP.1.1 _ (differential_spec P S Prod.fst hP.1.1)
      Z X p (congrArg Prod.fst (hZ p)) F,
    action_related_at Prod.snd hP.1.2.1 _ (differential_spec P T Prod.snd hP.1.2.1)
      Z Y p (congrArg Prod.snd (hZ p)) H]

private theorem lifted_koszul (hG : HasProductPairing hP g h G)
    {X X' X'' : Field S} {Y Y' Y'' : Field T} {Z Z' Z'' : Field P}
    (hZ : IsFieldLift hP X Y Z) (hZ' : IsFieldLift hP X' Y' Z')
    (hZ'' : IsFieldLift hP X'' Y'' Z'') (p : M × N) :
    koszulRHS G Z Z' Z'' p = koszulRHS g X X' X'' p.1 + koszulRHS h Y Y' Y'' p.2 := by
  unfold koszulRHS
  rw [lifted_pairing_derivative hG hZ hZ' hZ'',
    lifted_pairing_derivative hG hZ' hZ'' hZ,
    lifted_pairing_derivative hG hZ'' hZ hZ',
    lifted_pairing hG hZ (bracket_lifts hZ' hZ''),
    lifted_pairing hG hZ' (bracket_lifts hZ'' hZ),
    lifted_pairing hG hZ'' (bracket_lifts hZ hZ')]
  ring

theorem connection_splits : ConnectionSplits.{u} := by
  intro n m a b k M N _ _ S T P hP g h G hG C D K hC hD hK X X' Y Y' Z Z' hZ hZ' p
  obtain ⟨V, hV⟩ := fieldLifts hP (C.cov X X') (D.cov Y Y')
  have hKV : (K.cov Z Z').val p = V.val p := by
    apply pairing_ext G p
    intro W
    let L := projections hP p
    obtain ⟨U₁, hU₁⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
      (tangentBundle S) p.1 (L (W.val p)).1
    obtain ⟨U₂, hU₂⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
      (tangentBundle T) p.2 (L (W.val p)).2
    obtain ⟨U, hU⟩ := fieldLifts hP U₁ U₂
    have hUW : U.val p = W.val p := by
      apply (tangentEquiv hP p).injective
      rw [tangentEquiv_apply, tangentEquiv_apply, hU p, hU₁, hU₂]
    rw [← hUW]
    have hkp := koszul_of_leviCivita P202.Geometry.TorsionAndMetric.torsion_apply
      G K hK Z Z' U p
    have hks := koszul_of_leviCivita P202.Geometry.TorsionAndMetric.torsion_apply
      g C hC X X' U₁ p.1
    have hkt := koszul_of_leviCivita P202.Geometry.TorsionAndMetric.torsion_apply
      h D hD Y Y' U₂ p.2
    rw [lifted_koszul hG hZ hZ' hU, ← hks, ← hkt] at hkp
    rw [lifted_pairing hG hV hU]
    linarith
  rw [hKV, hV p]

private theorem add_lifts {X X' : Field S} {Y Y' : Field T} {Z Z' : Field P}
    (hZ : IsFieldLift hP X Y Z) (hZ' : IsFieldLift hP X' Y' Z') :
    IsFieldLift hP (X + X') (Y + Y') (Z + Z') := by
  intro p
  simp only [P202.Geometry.ConnectionForms.section_add_apply, map_add, hZ p, hZ' p]
  rfl

private theorem smul_lifts (r : ℝ) {X : Field S} {Y : Field T} {Z : Field P}
    (hZ : IsFieldLift hP X Y Z) : IsFieldLift hP (r • X) (r • Y) (r • Z) := by
  intro p
  simp only [P202.Geometry.ConnectionForms.section_smul_apply, map_smul, hZ p]
  rfl

theorem curvature_splits : CurvatureSplits.{u} := by
  intro n m a b k M N _ _ S T P hP g h G hG C D K hC hD hK R Q U hR hQ hU p v w z
  obtain ⟨X, hX⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle S) p.1 (projections hP p v).1
  obtain ⟨X', hX'⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle S) p.1 (projections hP p w).1
  obtain ⟨X'', hX''⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle S) p.1 (projections hP p z).1
  obtain ⟨Y, hY⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle T) p.2 (projections hP p v).2
  obtain ⟨Y', hY'⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle T) p.2 (projections hP p w).2
  obtain ⟨Y'', hY''⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle T) p.2 (projections hP p z).2
  obtain ⟨Z, hZ⟩ := fieldLifts hP X Y
  obtain ⟨Z', hZ'⟩ := fieldLifts hP X' Y'
  obtain ⟨Z'', hZ''⟩ := fieldLifts hP X'' Y''
  have heq {x : TangentSpace P p} {A : Field S} {B : Field T} {F : Field P}
      (hF : IsFieldLift hP A B F) (hA : A.val p.1 = (projections hP p x).1)
      (hB : B.val p.2 = (projections hP p x).2) : F.val p = x := by
    apply (tangentEquiv hP p).injective
    rw [tangentEquiv_apply, tangentEquiv_apply, hF p, hA, hB]
  dsimp only
  rw [← heq hZ hX hY, ← heq hZ' hX' hY', ← heq hZ'' hX'' hY'',
    hU Z Z' Z'' p, hZ p, hZ' p, hZ'' p]
  change projections hP p ((curvature K Z Z' Z'').val p) =
    (R.val p.1 (X.val p.1) (X'.val p.1) (X''.val p.1),
      Q.val p.2 (Y.val p.2) (Y'.val p.2) (Y''.val p.2))
  rw [hR X X' X'' p.1, hQ Y Y' Y'' p.2]
  let cov := @connection_splits _ _ _ _ _ _ _ _ _ S T P hP g h G hG C D K hC hD hK
  exact add_lifts (add_lifts (cov hZ (cov hZ' hZ''))
    (smul_lifts (-1) (cov hZ' (cov hZ hZ''))))
    (smul_lifts (-1) (cov (bracket_lifts hZ hZ') hZ'')) p

/-- Covariant derivatives between pure lifts from different factors vanish. -/
theorem mixed_covariant_derivatives
    (hG : HasProductPairing hP g h G)
    {C : Connection (tangentBundle S)} {D : Connection (tangentBundle T)}
    {K : Connection (tangentBundle P)}
    (hC : IsLeviCivita g C) (hD : IsLeviCivita h D) (hK : IsLeviCivita G K)
    {X : Field S} {Y : Field T} {U V : Field P}
    (hU : IsFieldLift hP X 0 U) (hV : IsFieldLift hP 0 Y V) :
    K.cov U V = 0 ∧ K.cov V U = 0 := by
  have zeroLift {Z : Field P} (hZ : IsFieldLift hP 0 0 Z) : Z = 0 := by
    apply Subtype.ext
    funext p
    apply (tangentEquiv hP p).injective
    simpa only [tangentEquiv_apply, P202.Geometry.ConnectionForms.section_zero_apply,
      map_zero, Prod.zero_eq_mk] using hZ p
  exact ⟨zeroLift (by simpa only [map_zero, LinearMap.zero_apply] using
      connection_splits hP hG hC hD hK hU hV),
    zeroLift (by simpa only [map_zero, LinearMap.zero_apply] using
      connection_splits hP hG hC hD hK hV hU)⟩

/-- Mixed first arguments give zero curvature on the whole tangent space.
Two arguments from one factor give zero curvature on the other factor. -/
theorem mixed_curvature
    (hG : HasProductPairing hP g h G)
    {C : Connection (tangentBundle S)} {D : Connection (tangentBundle T)}
    {K : Connection (tangentBundle P)}
    (hC : IsLeviCivita g C) (hD : IsLeviCivita h D) (hK : IsLeviCivita G K)
    {R : CurvatureTensor S} {Q : CurvatureTensor T} {U : CurvatureTensor P}
    (hR : RepresentsCurvature C R) (hQ : RepresentsCurvature D Q)
    (hU : RepresentsCurvature K U) (p : M × N) (v w z : TangentSpace P p) :
    let E := projections hP p
    (((E v).2 = 0 ∧ (E w).1 = 0) ∨ ((E v).1 = 0 ∧ (E w).2 = 0) ∨
      ((E v).2 = 0 ∧ (E w).2 = 0 ∧ (E z).1 = 0) ∨
      ((E v).1 = 0 ∧ (E w).1 = 0 ∧ (E z).2 = 0)) →
    U.val p v w z = 0 := by
  dsimp only
  intro hm
  apply (tangentEquiv hP p).injective
  rw [map_zero, tangentEquiv_apply, curvature_splits hP hG hC hD hK hR hQ hU]
  rcases hm with ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw, hz⟩ | ⟨hv, hw, hz⟩ <;>
    simp only [*, map_zero, LinearMap.zero_apply, Prod.zero_eq_mk]

end Product
section Geodesics

open SmoothManifolds.ProductData
open Geo0701Specs.ProductCurvature (christoffelTerm)
open P202.GeodesicData P202.Geometry.GeodesicIVP
open private coordinateLift coordinateLift_eq coordinateFields coordinateFields_cov from
  MathGenome.Internal.RiemannianGeometry01.Geo0701.ProductCurvature

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {P : SmoothManifold (n + m) .euclidean (M × N)}

private theorem same_atlas {d : ℕ} {L : Type u} [TopologicalSpace L]
    {A B : SmoothManifold d .euclidean L}
    (hAB : IsSmoothMap A B id) (hBA : IsSmoothMap B A id) :
    A.smoothStructure.val = B.smoothStructure.val := by
  let U := A.smoothStructure.val ∪ B.smoothStructure.val
  have hcross (e) (he : e ∈ A.smoothStructure.val) (f) (hf : f ∈ B.smoothStructure.val) :
      ContDiffCompatible ⊤ e f :=
    SmoothManifolds.contDiffCompatible_of_germs
      (fun x hx hy => (hAB x).2 e he f hf hx hy)
      (fun x hx hy => (hBA x).2 f hf e he hx hy)
  have hU : IsContDiffAtlas ⊤ U := by
    refine ⟨?_, ?_⟩
    · intro x
      obtain ⟨e, he, hx⟩ := A.smoothStructure.property.1.1 x
      exact ⟨e, Or.inl he, hx⟩
    · intro e he f hf
      rcases he with he | he <;> rcases hf with hf | hf
      · exact A.smoothStructure.property.1.2 e he f hf
      · exact hcross e he f hf
      · exact SmoothManifolds.contDiffCompatible_symm (hcross f hf e he)
      · exact B.smoothStructure.property.1.2 e he f hf
  exact (A.smoothStructure.property.2 U hU subset_union_left).symm.trans
    (B.smoothStructure.property.2 U hU subset_union_right)

private theorem product_atlas (hP : IsOrdinaryProduct S T P) :
    ∃ A : ProductCoordinates n .euclidean m .euclidean .euclidean,
      P.smoothStructure.val =
        maximalExtension ⊤ (productAtlas A S.smoothStructure.val T.smoothStructure.val) := by
  rcases hP.2 with ⟨_, _, F, hTF, hFT, A, _, hm, _⟩ |
    ⟨_, _, _, E, F, hSE, hES, hTF, hFT, A, _, hm⟩
  · exact ⟨A, by simpa only [same_atlas hTF hFT] using hm⟩
  · exact ⟨A, by simpa only [same_atlas hSE hES, same_atlas hTF hFT] using hm⟩

private theorem projected_coordinates {d e : ℕ} {L W : Type u}
    [TopologicalSpace L] [TopologicalSpace W]
    {A : SmoothManifold d .euclidean L} {B : SmoothManifold e .euclidean W}
    {f : L → W} (hf : IsSmoothMap A B f) (c : TangentIndex A) (b : TangentIndex B)
    (x : L) (hx : x ∈ (tangentBundle A).baseSet c)
    (hy : f x ∈ (tangentBundle B).baseSet b)
    (F : Euclidean d →L[ℝ] Euclidean e)
    (hF : ∀ q, F (c.val q).val = (b.val (f q)).val)
    (v : TangentSpace A x) :
    (tangentBundle B).fiberCoordinates b (f x) hy (differential A B f hf x v) =
      F ((tangentBundle A).fiberCoordinates c x hx v) := by
  have hx' : x ∈ c.val.source := (tangentRealization A).baseSet c ▸ hx
  have hy' : f x ∈ b.val.source := (tangentRealization B).baseSet b ▸ hy
  let BA := (tangentStructure A).fiberCoordinates
  let BB := (tangentStructure B).fiberCoordinates
  have H := SmoothManifolds.differential_jacobian A B f hf x
    (differential A B f hf x) (differential_spec A B f hf x)
    c.val b.val c.property b.property hx' hy'
    (BA.equiv c.val c.property x hx') (BB.equiv b.val b.property (f x) hy')
    (BA.isCoordinates c.val c.property x hx') (BB.isCoordinates b.val b.property (f x) hy')
    univ F isOpen_univ (mem_univ _) F.contDiff.contDiffOn (Eventually.of_forall hF) v
  simp only [SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply,
    (tangentRealization A).coordinates c x hx', (tangentRealization B).coordinates b (f x) hy']
  rw [F.fderiv] at H
  exact H

variable (hP : IsOrdinaryProduct S T P)
    (A : ProductCoordinates n .euclidean m .euclidean .euclidean)
    (i : TangentIndex S) (j : TangentIndex T) (k : TangentIndex P)
    (hk : k.val = productChart A i.val j.val)

include hk in
private theorem product_position (p : M × N) :
    (k.val p).val = A.linearEquiv ((i.val p.1).val, (j.val p.2).val) := by
  rw [hk, SmoothManifolds.productChart_val]

include hk in
private theorem product_base (p : M × N) :
    p ∈ (tangentBundle P).baseSet k ↔
      p.1 ∈ (tangentBundle S).baseSet i ∧ p.2 ∈ (tangentBundle T).baseSet j := by
  rw [(tangentRealization P).baseSet, (tangentRealization S).baseSet,
    (tangentRealization T).baseSet, hk, SmoothManifolds.productChart_source]
  rfl

include hk in
private theorem product_coordinates (p : M × N)
    (hp : p ∈ (tangentBundle P).baseSet k)
    (h₁ : p.1 ∈ (tangentBundle S).baseSet i) (h₂ : p.2 ∈ (tangentBundle T).baseSet j)
    (v : TangentSpace P p) :
    ((tangentBundle S).fiberCoordinates i p.1 h₁ (projections hP p v).1,
      (tangentBundle T).fiberCoordinates j p.2 h₂ (projections hP p v).2) =
      A.linearEquiv.symm ((tangentBundle P).fiberCoordinates k p hp v) := by
  apply Prod.ext
  · let F := (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean m)).comp
      A.linearEquiv.symm.toContinuousLinearMap
    exact projected_coordinates hP.1.1 k i p hp h₁ F
      (fun q => by
        rw [product_position A i j k hk]
        exact congrArg Prod.fst (A.linearEquiv.symm_apply_apply _)) v
  · let F := (ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean m)).comp
      A.linearEquiv.symm.toContinuousLinearMap
    exact projected_coordinates hP.1.2.1 k j p hp h₂ F
      (fun q => by
        rw [product_position A i j k hk]
        exact congrArg Prod.snd (A.linearEquiv.symm_apply_apply _)) v

private theorem cov_coordinateLift {d : ℕ} {L : Type u} [TopologicalSpace L]
    {B : SmoothManifold d .euclidean L} (C : Connection (tangentBundle B))
    (i : TangentIndex B) (p : (tangentBundle B).baseSet i)
    (v w : Euclidean d) (X Y : Field B)
    (hX : ∀ᶠ q in 𝓝 p.val, X.val q = coordinateLift i q v)
    (hY : ∀ᶠ q in 𝓝 p.val, Y.val q = coordinateLift i q w) :
    (tangentBundle B).fiberCoordinates i p.val p.property ((C.cov X Y).val p.val) =
      christoffelTerm C i p v w := by
  obtain ⟨e, he, hs⟩ := coordinateFields i p
  let U : Field B := ∑ l, v l • e l
  let V : Field B := ∑ l, w l • e l
  have hEq := P202.Geometry.ConnectionForms.pointDerivative_congr (tangentBundle B) C
    Y.val V.val p.val ⟨Y, Eventually.of_forall (fun _ => rfl)⟩ (by
      filter_upwards [hY, hs w] with q hq hq'
      exact hq.trans hq'.symm)
  have hx : X.val p.val = U.val p.val := hX.self_of_nhds.trans (hs v).self_of_nhds.symm
  rw [← P202.Geometry.ConnectionForms.pointDerivative_global (tangentBundle B) C, hEq, hx]
  rw [P202.Geometry.ConnectionForms.pointDerivative_global (tangentBundle B) C V p.val U]
  exact coordinateFields_cov C i p e he v w

include hk in
private theorem chart_connection
    {g : RiemannianMetric S} {h : RiemannianMetric T} {G : RiemannianMetric P}
    (hG : HasProductPairing hP g h G)
    {C : Connection (tangentBundle S)} {D : Connection (tangentBundle T)}
    {K : Connection (tangentBundle P)}
    (hC : IsLeviCivita g C) (hD : IsLeviCivita h D) (hK : IsLeviCivita G K)
    (p : M × N) (hp : p ∈ (tangentBundle P).baseSet k)
    (h₁ : p.1 ∈ (tangentBundle S).baseSet i) (h₂ : p.2 ∈ (tangentBundle T).baseSet j)
    (v w : Euclidean n × Euclidean m) :
    christoffelTerm K k ⟨p, hp⟩ (A.linearEquiv v) (A.linearEquiv w) =
      A.linearEquiv (christoffelTerm C i ⟨p.1, h₁⟩ v.1 w.1,
        christoffelTerm D j ⟨p.2, h₂⟩ v.2 w.2) := by
  obtain ⟨e₁, _, he₁⟩ := coordinateFields i ⟨p.1, h₁⟩
  obtain ⟨e₂, _, he₂⟩ := coordinateFields j ⟨p.2, h₂⟩
  let X (x : Euclidean n) : Field S := ∑ l, x l • e₁ l
  let Y (y : Euclidean m) : Field T := ∑ l, y l • e₂ l
  have hgerm (a : Euclidean n × Euclidean m) {Z : Field P}
      (hZ : IsFieldLift hP (X a.1) (Y a.2) Z) :
      ∀ᶠ q in 𝓝 p, Z.val q = coordinateLift k q (A.linearEquiv a) := by
    filter_upwards [(bundleBase_open k).mem_nhds hp,
      continuous_fst.continuousAt.eventually (he₁ a.1),
      continuous_snd.continuousAt.eventually (he₂ a.2)] with q hq hx hy
    obtain ⟨hq₁, hq₂⟩ := (product_base A i j k hk q).mp hq
    apply ((tangentBundle P).fiberCoordinates k q hq).injective
    rw [coordinateLift_eq k ⟨q, hq⟩, LinearEquiv.apply_symm_apply]
    apply A.linearEquiv.symm.injective
    rw [← product_coordinates hP A i j k hk q hq hq₁ hq₂, hZ q, hx, hy,
      coordinateLift_eq i ⟨q.1, hq₁⟩, coordinateLift_eq j ⟨q.2, hq₂⟩]
    calc
      _ = a := Prod.ext
        (LinearEquiv.apply_symm_apply ((tangentBundle S).fiberCoordinates i q.1 hq₁) a.1)
        (LinearEquiv.apply_symm_apply ((tangentBundle T).fiberCoordinates j q.2 hq₂) a.2)
      _ = _ := (A.linearEquiv.symm_apply_apply a).symm
  obtain ⟨U, hU⟩ := fieldLifts hP (X v.1) (Y v.2)
  obtain ⟨V, hV⟩ := fieldLifts hP (X w.1) (Y w.2)
  have hcov := connection_splits hP hG hC hD hK hU hV p
  apply A.linearEquiv.symm.injective
  rw [← cov_coordinateLift K k ⟨p, hp⟩ _ _ U V (hgerm v hU) (hgerm w hV),
    ← product_coordinates hP A i j k hk p hp h₁ h₂, hcov,
    cov_coordinateLift C i ⟨p.1, h₁⟩ _ _ _ _ (he₁ v.1) (he₁ w.1),
    cov_coordinateLift D j ⟨p.2, h₂⟩ _ _ _ _ (he₂ v.2) (he₂ w.2)]
  exact (A.linearEquiv.symm_apply_apply _).symm

private theorem chartVelocity_fiber {d : ℕ} {L : Type u} [TopologicalSpace L]
    {B : SmoothManifold d .euclidean L} (i : TangentIndex B) (q : ℝ → Phase B)
    (t : ℝ) (hi : (q t).1 ∈ (tangentBundle B).baseSet i) :
    chartVelocity B i q t = (tangentBundle B).fiberCoordinates i (q t).1 hi (q t).2 := by
  have hi' : (q t).1 ∈ i.val.source := (tangentRealization B).baseSet i ▸ hi
  rw [chartVelocity_eq i q t hi',
    SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply,
    (tangentRealization B).coordinates i (q t).1 hi']

private theorem derivative_pair_equiv {d e : ℕ}
    (E : (Euclidean d × Euclidean e) ≃L[ℝ] Euclidean (d + e))
    {f : ℝ → Euclidean (d + e)} {f₁ : ℝ → Euclidean d} {f₂ : ℝ → Euclidean e}
    {v₁ : Euclidean d} {v₂ : Euclidean e} {t : ℝ}
    (h : f =ᶠ[𝓝 t] fun s => E (f₁ s, f₂ s)) :
    HasDerivAt f (E (v₁, v₂)) t ↔ HasDerivAt f₁ v₁ t ∧ HasDerivAt f₂ v₂ t := by
  constructor
  · intro hd
    let L := E.symm.toContinuousLinearMap
    let F := (ContinuousLinearMap.fst ℝ (Euclidean d) (Euclidean e)).comp L
    let G := (ContinuousLinearMap.snd ℝ (Euclidean d) (Euclidean e)).comp L
    constructor
    · have hF := F.hasFDerivAt.comp_hasDerivAt t hd
      change HasDerivAt (fun s => F (f s)) (E.symm (E (v₁, v₂))).1 t at hF
      rw [ContinuousLinearEquiv.symm_apply_apply] at hF
      apply hF.congr_of_eventuallyEq
      filter_upwards [h] with s hs
      rw [hs]
      exact (congrArg Prod.fst (E.symm_apply_apply (f₁ s, f₂ s))).symm
    · have hG := G.hasFDerivAt.comp_hasDerivAt t hd
      change HasDerivAt (fun s => G (f s)) (E.symm (E (v₁, v₂))).2 t at hG
      rw [ContinuousLinearEquiv.symm_apply_apply] at hG
      apply hG.congr_of_eventuallyEq
      filter_upwards [h] with s hs
      rw [hs]
      exact (congrArg Prod.snd (E.symm_apply_apply (f₁ s, f₂ s))).symm
  · rintro ⟨h₁, h₂⟩
    exact (E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h₁.prodMk h₂))
      |>.congr_of_eventuallyEq h

private theorem coordinateAcceleration_neg {d : ℕ} {L : Type u} [TopologicalSpace L]
    {B : SmoothManifold d .euclidean L} (C : Connection (tangentBundle B))
    (i : TangentIndex B) (p : (tangentBundle B).baseSet i) (v : Euclidean d) :
    coordinateAcceleration B C i p v = -christoffelTerm C i p v v := rfl

theorem geodesics_split : GeodesicsSplit.{u} := by
  intro n m M N _ _ S T P hP g h G hG C D K hC hD hK I q
  let q₁ : ℝ → Phase S := fun t => ⟨(q t).1.1, (projections hP (q t).1 (q t).2).1⟩
  let q₂ : ℝ → Phase T := fun t => ⟨(q t).1.2, (projections hP (q t).1 (q t).2).2⟩
  change IsGeodesicOn P K I q ↔ IsGeodesicOn S C I q₁ ∧ IsGeodesicOn T D I q₂
  obtain ⟨A, hA⟩ := product_atlas hP
  have localSplit (t : ℝ) (hq : ContinuousAt (fun s => (q s).1) t) :
      IsGeodesicOn P K {t} q ↔ IsGeodesicOn S C {t} q₁ ∧ IsGeodesicOn T D {t} q₂ := by
    let p := (q t).1
    obtain ⟨c, hc, hp₁⟩ := S.smoothStructure.property.1.1 p.1
    obtain ⟨d, hd, hp₂⟩ := T.smoothStructure.property.1.1 p.2
    let i : TangentIndex S := ⟨c, hc⟩
    let j : TangentIndex T := ⟨d, hd⟩
    let k : TangentIndex P := ⟨productChart A c d, by
      rw [hA]
      exact SmoothManifolds.subset_maximalExtension
        (SmoothManifolds.productAtlas_isContDiffAtlas A _ _ _
          S.smoothStructure.property.1 T.smoothStructure.property.1)
        ⟨c, hc, d, hd, rfl⟩⟩
    have hk : k.val = productChart A i.val j.val := rfl
    have h₁ : p.1 ∈ (tangentBundle S).baseSet i :=
      (tangentRealization S).baseSet i ▸ hp₁
    have h₂ : p.2 ∈ (tangentBundle T).baseSet j :=
      (tangentRealization T).baseSet j ▸ hp₂
    have hp : p ∈ (tangentBundle P).baseSet k := (product_base A i j k hk p).mpr ⟨h₁, h₂⟩
    let f := chartVelocity P k q
    let f₁ := chartVelocity S i q₁
    let f₂ := chartVelocity T j q₂
    have hvel : f =ᶠ[𝓝 t] fun s => A.linearEquiv (f₁ s, f₂ s) := by
      filter_upwards [hq.eventually ((bundleBase_open k).mem_nhds hp)] with s hs
      obtain ⟨hs₁, hs₂⟩ := (product_base A i j k hk (q s).1).mp hs
      dsimp only [f, f₁, f₂]
      rw [chartVelocity_fiber k q s hs, chartVelocity_fiber i q₁ s hs₁,
        chartVelocity_fiber j q₂ s hs₂]
      exact ((congrArg A.linearEquiv
        (product_coordinates hP A i j k hk (q s).1 hs hs₁ hs₂ (q s).2)).trans
          (A.linearEquiv.apply_symm_apply _)).symm
    have hv := hvel.self_of_nhds
    have hpos :
        HasDerivAt (fun s => (k.val (q s).1).val) (f t) t ↔
        HasDerivAt (fun s => (i.val (q₁ s).1).val) (f₁ t) t ∧
        HasDerivAt (fun s => (j.val (q₂ s).1).val) (f₂ t) t := by
      rw [hv]
      exact derivative_pair_equiv A.linearEquiv
        (Eventually.of_forall fun s => product_position A i j k hk (q s).1)
    have hacc :
        coordinateAcceleration P K k ⟨p, hp⟩ (f t) =
          A.linearEquiv (coordinateAcceleration S C i ⟨p.1, h₁⟩ (f₁ t),
            coordinateAcceleration T D j ⟨p.2, h₂⟩ (f₂ t)) := by
      rw [coordinateAcceleration_neg, coordinateAcceleration_neg, coordinateAcceleration_neg,
        hv, chart_connection hP A i j k hk hG hC hD hK p hp h₁ h₂]
      exact (map_neg A.linearEquiv _).symm
    have hder :
        HasDerivAt f (coordinateAcceleration P K k ⟨p, hp⟩ (f t)) t ↔
        HasDerivAt f₁ (coordinateAcceleration S C i ⟨p.1, h₁⟩ (f₁ t)) t ∧
        HasDerivAt f₂ (coordinateAcceleration T D j ⟨p.2, h₂⟩ (f₂ t)) t := by
      rw [hacc]
      exact derivative_pair_equiv A.linearEquiv hvel
    constructor
    · intro H
      have H' := geodesic_coordinate_equation K H (mem_singleton t) k hp
      have hpos' := hpos.mp H'.1
      have hder' := hder.mp H'.2
      refine ⟨?_, ?_⟩
      · intro s hs
        have hst : s = t := mem_singleton_iff.mp hs
        subst s
        exact coordinate_equation_implies_geodesic_at C q₁ t i h₁
          (continuous_fst.continuousAt.comp hq) hpos'.1 hder'.1
      · intro s hs
        have hst : s = t := mem_singleton_iff.mp hs
        subst s
        exact coordinate_equation_implies_geodesic_at D q₂ t j h₂
          (continuous_snd.continuousAt.comp hq) hpos'.2 hder'.2
    · rintro ⟨H₁, H₂⟩ s hs
      have hst : s = t := mem_singleton_iff.mp hs
      subst s
      have H₁' := geodesic_coordinate_equation C H₁ (mem_singleton t) i h₁
      have H₂' := geodesic_coordinate_equation D H₂ (mem_singleton t) j h₂
      exact coordinate_equation_implies_geodesic_at K q t k hp hq
        (hpos.mpr ⟨H₁'.1, H₂'.1⟩) (hder.mpr ⟨H₁'.2, H₂'.2⟩)
  constructor
  · intro H
    have h (t : ℝ) (ht : t ∈ I) := (localSplit t
      ((continuousWithinAt_univ _ _).mp (H t ht).1.1)).mp
        (fun s hs => H s ((mem_singleton_iff.mp hs).symm ▸ ht))
    exact ⟨fun t ht => (h t ht).1 t (mem_singleton t), fun t ht => (h t ht).2 t (mem_singleton t)⟩
  · rintro ⟨H₁, H₂⟩ t ht
    have hq₁ := (continuousWithinAt_univ _ _).mp (H₁ t ht).1.1
    have hq₂ := (continuousWithinAt_univ _ _).mp (H₂ t ht).1.1
    exact (localSplit t (hq₁.prodMk hq₂)).mpr
      ⟨fun s hs => H₁ s ((mem_singleton_iff.mp hs).symm ▸ ht),
       fun s hs => H₂ s ((mem_singleton_iff.mp hs).symm ▸ ht)⟩ t (mem_singleton t)

end Geodesics
end Geo0702.Holonomy.ProductGeometry
