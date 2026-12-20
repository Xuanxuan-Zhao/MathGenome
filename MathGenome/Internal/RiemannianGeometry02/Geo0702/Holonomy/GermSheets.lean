import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.GermSheets
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.AttainableGerms
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PartnerContinuation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.RadialIsometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Rigidity
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702

open Set Filter
open scoped Topology
open SmoothManifolds.MapData SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.ParallelData
  P202.CurveConnectionData P202.ExponentialData P202.ExponentialJacobiData
  P202.LocalDevelopmentData P202.CompletenessData
open P202.Geometry.GlobalSpaceFormDevelopment P202.Geometry.JacobiIVP
  P202.Geometry.ParallelTransport
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Holonomy.PartnerData (segmentCurveValue segmentCurve_apply segmentTransportValue
  Attainable AttainableCurvatureAgreement)
open Specs.Geo0702.Holonomy.PartnerContinuation
open Specs.Geo0702.Holonomy.RadialJacobi Specs.Geo0702.Holonomy.RadialIsometry
  Specs.Geo0702.Holonomy.GermSheets

universe u
variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
  {g : RiemannianMetric S} {h : RiemannianMetric T} {p : M} {q : N}

open private fiberCast_heq from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PartnerContinuation

/-- Restriction of an interval parallel frame computes transport along the segment. -/
private theorem restricted_frame_transport (g : RiemannianMetric S)
    {a b : ℝ} (J : D13Unified.OpenTimeInterval) (z : ℝ → Phase S)
    (hz : IsGeodesicOn S (leviCivitaConnectionValue g) J.carrier z)
    (hab : a < b) (hJ : Icc a b ⊆ J.carrier)
    (o : ℝ) (ho : o ∈ J.carrier)
    (s t : Icc a b) (v : Euclidean n) :
    let γ := restrictSegmentValue (leviCivitaConnectionValue g) J z hz hab hJ
    let P := intervalParallelEquiv (leviCivitaConnectionValue g) J z hz o ho
    (segmentTransportValue g γ s t).val (P s v) = P t v := by
  intro γ P
  let C := leviCivitaConnectionValue g
  let c := segmentCurveValue γ
  have heq (r : ℝ) (hr : r ∈ Icc a b) : (z r).1 = c r :=
    (segmentCurve_apply γ ⟨r, hr⟩).symm
  let V : (r : ℝ) → TangentSpace S (c r) := fun r =>
    if hr : r ∈ Icc a b then castTangent S (heq r hr) (P r v) else 0
  have hV (r : ℝ) (hr : r ∈ Icc a b) : V r = castTangent S (heq r hr) (P r v) :=
    dite_eq_left hr
  have hD (r : ℝ) (hr : r ∈ Icc a b) :
      HasCovariantDerivativeWithinAt C c V (Icc a b) r 0 := by
    apply P202.Geometry.GeodesicCriticalityCorners.parallelWithinAt_congr_eqOn C hr
      (fun r hr => heq r hr)
    · intro r hr
      rw [hV r hr]
      exact (P202.Geometry.ExponentialJacobi.castTangent_heq (S := S) (heq r hr) (P r v)).symm
    · exact covariantDerivative_mono
        (intervalParallelEquiv_parallel C J z hz o ho v r (hJ hr)) (subset_univ _)
  have hcont : ContinuousOn (fun r =>
      (⟨c r, V r⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S))) (Icc a b) :=
    ContinuousOn.congr
      (fun r hr => (covariantDerivative_continuousAt C
        (intervalParallelEquiv_parallel C J z hz o ho v r (hJ hr))).continuousWithinAt)
      (fun r hr => by
        rw [hV r hr]
        exact Bundle.TotalSpace.ext (heq r hr).symm (
          P202.Geometry.ExponentialJacobi.castTangent_heq (S := S) (heq r hr) (P r v)))
  have hnodes (i : Fin c.pieces) : c.node i.castSucc = a ∧ c.node i.succ = b := by
    change c.node ((show Fin 1 from i).castSucc) = a ∧ c.node ((show Fin 1 from i).succ) = b
    have hi : (show Fin 1 from i) = 0 := Subsingleton.elim _ _
    rw [hi]
    exact ⟨rfl, rfl⟩
  have hreg : P202.CurveData.CoordinateC1On S c (Icc a b) :=
    c.regular (show Fin c.pieces from (0 : Fin 1))
  have hf : ParallelField C c V :=
    ⟨hcont, fun i => by
      rw [(hnodes i).1, (hnodes i).2]
      exact c1FieldOn_of_parallel_equation C hab hreg c.continuousOn hcont hD,
      fun i => by
        rw [(hnodes i).1, (hnodes i).2]
        exact fun _ => hD⟩
  have hu := Geo0701.C0104.selectedField_parallel C c s (V s)
  have ht := parallel_ext C c hu.1 hf s hu.2 t t.property
  change transport C c s t (V s) = V t at ht
  rw [GeodesicSegment.parallelTransport_apply]
  have hcast (r : Icc a b) (w : TangentSpace S (z r).1) :
      Specs.Geo0702.Core.TransportData.fiberCastValue (segmentCurve_apply γ r).symm w =
        castTangent S (heq r r.property) w := by
    exact eq_of_heq ((fiberCast_heq _ _).trans
      (P202.Geometry.ExponentialJacobi.castTangent_heq (S := S) (heq r r.property) w).symm)
  rw [hcast s, ← hV s s.property, ht, hV t t.property]
  exact eq_of_heq ((fiberCast_heq _ _).trans
    (P202.Geometry.ExponentialJacobi.castTangent_heq (S := S) (heq t t.property) (P t v)))

private def unitSegment [ConnectedSpace M] (g : RiemannianMetric S)
    (hc : LengthMetricComplete g) (w : Phase S) :
    Segment (leviCivitaConnectionValue g) 0 1 :=
  let F := riemannianGeodesicFamilyValue g
  restrictSegmentValue _ (F.interval w) (F.curve w)
    (riemannianGeodesicFamily_spec g w).2.2.1 zero_lt_one
    (by rw [complete_geodesicDomain g hc w]; exact subset_univ _)

private theorem unitSegment_left [ConnectedSpace M] (g : RiemannianMetric S)
    (hc : LengthMetricComplete g) (w : Phase S) :
    let γ := unitSegment g hc w
    γ.phase γ.left = w :=
  (riemannianGeodesicFamily_spec g w).2.1

private theorem reindex_val {x x' : M} {y y' : N} (A : TangentIsometry g h x y)
    (hx : x = x') (hy : y = y') :
    (TangentIsometry.reindex A hx hy).val = (((castTangent S hx).symm.trans A.val).trans (castTangent T hy)) := by
  subst x' y'
  rfl

private theorem advance_unitSegment [ConnectedSpace M] [ConnectedSpace N]
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    {x : M} {y : N} (A : TangentIsometry g h x y) (v : TangentSpace S x) (t : Icc (0 : ℝ) 1) :
    let γ := unitSegment g hg ⟨x, v⟩
    let δ := unitSegment h hh ⟨y, A.val v⟩
    let ex := congrArg Sigma.fst (unitSegment_left g hg ⟨x, v⟩)
    let ey := congrArg Sigma.fst (unitSegment_left h hh ⟨y, A.val v⟩)
    (advanceValue γ δ γ.left t (TangentIsometry.reindex A ex.symm ey.symm)).val =
      radialMap g h x y A.val v t := by
  intro γ δ ex ey
  let F := riemannianGeodesicFamilyValue g
  let G := riemannianGeodesicFamilyValue h
  let w : Phase S := ⟨x, v⟩
  let z : Phase T := ⟨y, A.val v⟩
  have hF := riemannianGeodesicFamily_spec g w
  have hG := riemannianGeodesicFamily_spec h z
  let P := intervalParallelEquiv (leviCivitaConnectionValue g) (F.interval w) (F.curve w)
    hF.2.2.1 0 hF.1
  let Q := intervalParallelEquiv (leviCivitaConnectionValue h) (G.interval z) (G.curve z)
    hG.2.2.1 0 hG.1
  have hp : (segmentTransportValue g γ γ.left t).val = (P 0).symm.trans (P t) := by
    apply LinearEquiv.ext
    intro X
    have he := restricted_frame_transport g (F.interval w) (F.curve w) hF.2.2.1
      (a := 0) (b := 1) zero_lt_one
      (by rw [complete_geodesicDomain g hg w]; exact subset_univ _)
      0 hF.1 γ.left t ((P 0).symm X)
    change (segmentTransportValue g γ γ.left t).val (P 0 ((P 0).symm X)) =
      P t ((P 0).symm X) at he
    rwa [LinearEquiv.apply_symm_apply] at he
  have hq : (segmentTransportValue h δ δ.left t).val = (Q 0).symm.trans (Q t) := by
    apply LinearEquiv.ext
    intro X
    have he := restricted_frame_transport h (G.interval z) (G.curve z) hG.2.2.1
      (a := 0) (b := 1) zero_lt_one
      (by rw [complete_geodesicDomain h hh z]; exact subset_univ _)
      0 hG.1 δ.left t ((Q 0).symm X)
    change (segmentTransportValue h δ δ.left t).val (Q 0 ((Q 0).symm X)) =
      Q t ((Q 0).symm X) at he
    rwa [LinearEquiv.apply_symm_apply] at he
  apply LinearEquiv.ext
  intro X
  change (segmentTransportValue h δ δ.left t).val
    ((TangentIsometry.reindex A ex.symm ey.symm).val ((segmentTransportValue g γ γ.left t).val.symm X)) =
    Q t ((Q 0).symm (castTangent T ey.symm (A.val
      ((castTangent S ex.symm).symm (P 0 ((P t).symm X))))))
  simp only [hp, hq, reindex_val, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply]
  rfl

open private phase_fiberCast attainable_reindex iso_reindex_reindex from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PartnerContinuation

private theorem matching_of_phase_eq
    {w w' : Phase S} {z z' : Phase T} (ew : w' = w) (ez : z' = z)
    (A : TangentIsometry g h w.1 z.1) (hA : A.val w.2 = z.2) :
    (TangentIsometry.reindex A (congrArg Sigma.fst ew).symm
      (congrArg Sigma.fst ez).symm).val w'.2 = z'.2 := by
  subst w' z'
  exact hA

private theorem unitSegment_matching [ConnectedSpace M] [ConnectedSpace N]
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    {x : M} {y : N} (A : TangentIsometry g h x y) (v : TangentSpace S x) :
    let γ := unitSegment g hg ⟨x, v⟩
    let δ := unitSegment h hh ⟨y, A.val v⟩
    let ex := congrArg Sigma.fst (unitSegment_left g hg ⟨x, v⟩)
    let ey := congrArg Sigma.fst (unitSegment_left h hh ⟨y, A.val v⟩)
    (TangentIsometry.reindex A ex.symm ey.symm).val (γ.phase γ.left).2 = (δ.phase δ.left).2 := by
  intro γ δ ex ey
  exact matching_of_phase_eq (unitSegment_left g hg ⟨x, v⟩)
    (unitSegment_left h hh ⟨y, A.val v⟩) A rfl

private theorem radial_representative [ConnectedSpace M] [ConnectedSpace N]
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    (I : TangentIsometry g h p q) (hc : AttainableCurvatureAgreement I)
    {x : M} {y : N} (A : TangentIsometry g h x y) (ha : Attainable I x y A)
    (E : TangentSpace S x ≃ₗ[ℝ] Euclidean n) (hE : IsOrthonormalCoordinates g x E)
    (r : ℝ) (d : ModelChart n .euclidean M)
    (hd : IsNormalChart g (riemannianGeodesicFamilyValue g) x E r d) :
    let f := development (riemannianGeodesicFamilyValue h) x y A.val E d
    IsLocalIsometryOn g h f d.source ∧ HasCenterData f x y A.val ∧
      ∀ v : TangentSpace S x, tangentNorm g x v < r →
        let γ := unitSegment g hg ⟨x, v⟩
        let δ := unitSegment h hh ⟨y, A.val v⟩
        let ex := congrArg Sigma.fst (unitSegment_left g hg ⟨x, v⟩)
        let ey := congrArg Sigma.fst (unitSegment_left h hh ⟨y, A.val v⟩)
        HasCenterData f (γ.phase γ.right).1 (δ.phase δ.right).1
          (advanceValue γ δ γ.left γ.right (TangentIsometry.reindex A ex.symm ey.symm)).val := by
  intro f
  have hdom (w : Phase T) : w ∈ exponentialDomain (riemannianGeodesicFamilyValue h) := by
    change 1 ∈ ((riemannianGeodesicFamilyValue h).interval w).carrier
    rw [complete_geodesicDomain h hh w]
    trivial
  have H := Holonomy.RadialIsometry.radialDevelopment_isometry g h
    (riemannianCurvature g) (riemannianCurvature h)
    (riemannianCurvature_spec g) (riemannianCurvature_spec h) x y A.val A.property
    E hE r d hd (fun v _ => hdom ⟨y, A.val v⟩)
  have hcurv := H (by
    intro v hv t ht X Y Z
    let γ := unitSegment g hg ⟨x, v⟩
    let δ := unitSegment h hh ⟨y, A.val v⟩
    have he := attainable_curvatureAlong I A hc ha γ δ
      (congrArg Sigma.fst (unitSegment_left g hg ⟨x, v⟩))
      (congrArg Sigma.fst (unitSegment_left h hh ⟨y, A.val v⟩))
      (unitSegment_matching hg hh A v) ⟨t, ht⟩ X Y Z
    rwa [advance_unitSegment hg hh A v ⟨t, ht⟩] at he)
  refine ⟨hcurv.1, hcurv.2.1, ?_⟩
  intro v hv γ δ ex ey
  change HasCenterData f (fiberExponential (riemannianGeodesicFamilyValue g) x v)
    (fiberExponential (riemannianGeodesicFamilyValue h) y (A.val v)) _
  rw [advance_unitSegment hg hh A v γ.right]
  exact hcurv.2.2 v hv

open private segment_unique from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PartnerContinuation

/-- Continue an attainable terminal pair backward, then reverse the matching pair. -/
private theorem attained_from_reverse [ConnectedSpace N] (hh : LengthMetricComplete h)
    (I : TangentIsometry g h p q) {a b : ℝ}
    (γ : Segment (leviCivitaConnectionValue g) a b) {y : N}
    (B : TangentIsometry g h (γ.phase γ.right).1 y)
    (hB : Attainable I _ y B) :
    ∃ (δ : Segment (leviCivitaConnectionValue h) a b)
      (A : TangentIsometry g h (γ.phase γ.left).1 (δ.phase δ.left).1)
      (ey : (δ.phase δ.right).1 = y),
      Attainable I _ _ A ∧ A.val (γ.phase γ.left).2 = (δ.phase δ.left).2 ∧
        TangentIsometry.reindex (advanceValue γ δ γ.left γ.right A) rfl ey = B := by
  obtain ⟨ρ, ep, ev, _⟩ := segmentTransport_reverse g γ
  have eρ (t : Icc a b) : ρ.phase t =
      ⟨(γ.phase (reverseTime t)).1, -(γ.phase (reverseTime t)).2⟩ :=
    Sigma.ext (ep t) (ev t)
  have el : reverseTime ρ.left = γ.right := Subtype.ext (by change a + b - a = b; ring)
  have e₀ : (ρ.phase ρ.left).1 = (γ.phase γ.right).1 :=
    (ep _).trans (congrArg (fun t => (γ.phase t).1) el)
  obtain ⟨σ, eσ, hmatch, hall⟩ := attainable_extend hh I B hB ρ e₀
  let B' := TangentIsometry.reindex B e₀.symm eσ.symm
  obtain ⟨γ', δ, eγ', _, ex₀, ey₀, ex₁, ey₁, hm, hr⟩ :=
    advance_reverse g h ρ σ B' hmatch
  have eγ : γ' = γ := by
    apply segment_unique
    have hrt (t : Icc a b) : reverseTime (reverseTime t) = t :=
      Subtype.ext (by change a + b - (a + b - t.val) = t.val; ring)
    let negPhase (w : Phase S) : Phase S := ⟨w.1, -w.2⟩
    have hneg (w : Phase S) : negPhase (negPhase w) = w := by
      rcases w with ⟨x, v⟩
      change (⟨x, - -v⟩ : Phase S) = ⟨x, v⟩
      exact congrArg (fun a : TangentSpace S x => (⟨x, a⟩ : Phase S)) (neg_neg v)
    calc
      γ'.phase γ'.left = negPhase (ρ.phase (reverseTime γ'.left)) := eγ' _
      _ = negPhase (negPhase (γ.phase (reverseTime (reverseTime γ'.left)))) :=
        congrArg negPhase (eρ _)
      _ = γ.phase (reverseTime (reverseTime γ'.left)) := hneg _
      _ = γ.phase γ.left := congrArg γ.phase (hrt γ'.left)
  subst γ'
  let C := advanceValue ρ σ ρ.left ρ.right B'
  let A := TangentIsometry.reindex C ex₀.symm ey₀.symm
  let ey := ey₁.trans eσ
  refine ⟨δ, A, ey, attainable_reindex C ex₀.symm ey₀.symm (hall ρ.right), hm, ?_⟩
  calc
    TangentIsometry.reindex (advanceValue γ δ γ.left γ.right A) rfl ey =
        TangentIsometry.reindex
          (TangentIsometry.reindex (advanceValue γ δ γ.left γ.right A) ex₁ ey₁) e₀ eσ :=
      (iso_reindex_reindex _ _ _ _ _).symm
    _ = TangentIsometry.reindex B' e₀ eσ :=
      congrArg (fun L => TangentIsometry.reindex L e₀ eσ) hr
    _ = B := by
      dsimp only [B']
      rw [iso_reindex_reindex]
      rfl

private theorem open_attainable_section
    (I : TangentIsometry g h p q) (f : LocalRepresentative g h)
    (hf : ∀ z : f.domain, IsAttainableGerm I (f.sectionMap z)) :
    Topology.IsOpenEmbedding (fun z : f.domain =>
      (⟨f.sectionMap z, hf z⟩ : AttainableGermSpace I)) := by
  let σ : f.domain → AttainableGermSpace I := fun z => ⟨f.sectionMap z, hf z⟩
  have he := section_isOpenEmbedding f
  refine ⟨Topology.IsEmbedding.of_comp (he.continuous.subtype_mk _)
    continuous_subtype_val he.isEmbedding, ?_⟩
  have hset : range σ = Subtype.val ⁻¹' range f.sectionMap := by
    ext a
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩
  change IsOpen (range σ)
  rw [hset]
  exact he.isOpen_range.preimage continuous_subtype_val

private theorem center_pair_unique {f : M → N} {x : M}
    (hf : ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f x)
    {y z : N} {A : TangentIsometry g h x y} {B : TangentIsometry g h x z}
    (hA : HasCenterData f x y A.val) (hB : HasCenterData f x z B.val) :
    (⟨y, A⟩ : Σ y : N, TangentIsometry g h x y) = ⟨z, B⟩ := by
  obtain ⟨ey, hA⟩ := hA
  obtain ⟨ez, hB⟩ := hB
  subst y z
  apply congrArg (Sigma.mk (f x))
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact (SmoothManifolds.BracketFromFlow.differentialAt_exists S T f x hf).unique hA hB

private theorem section_eq_of_center
    (f k : LocalRepresentative g h) (z : M) (hf : z ∈ f.domain) (hk : z ∈ k.domain)
    (y : N) (A : TangentSpace S z ≃ₗ[ℝ] TangentSpace T y)
    (hA : HasCenterData f.toFun z y A) (hB : HasCenterData k.toFun z y A) :
    f.sectionMap ⟨z, hf⟩ = k.sectionMap ⟨z, hk⟩ :=
  congrArg (Sigma.mk z) ((germ_eq_iff f k z hf hk).mpr
    ((Holonomy.Rigidity.germ_iff_centerData f.isLocalIsometry k.isLocalIsometry hf hk).mpr
      ⟨y, A, hA, hB⟩))

private theorem normal_coordinate_endpoint {x : M} {r : ℝ}
    {E : TangentSpace S x ≃ₗ[ℝ] Euclidean n} {d : ModelChart n .euclidean M}
    (hd : IsNormalChart g (riemannianGeodesicFamilyValue g) x E r d)
    (z : d.source) :
    let v := E.symm (d z.val).val
    tangentNorm g x v < r ∧ fiberExponential (riemannianGeodesicFamilyValue g) x v = z.val := by
  intro v
  have hv : tangentNorm g x v < r := by
    have hm := d.map_source z.property
    rwa [hd.2.2.2.2.1] at hm
  exact ⟨hv, ((hd.2.2.2.2.2 (d z.val) hv).2).trans (d.left_inv z.property)⟩

private theorem center_reindex {f : M → N} {x x' : M} {y y' : N}
    (A : TangentIsometry g h x y) (ex : x = x') (ey : y = y')
    (ha : HasCenterData f x y A.val) : HasCenterData f x' y' (TangentIsometry.reindex A ex ey).val := by
  subst x' y'
  exact ha

private theorem unitSegment_retakes [ConnectedSpace M] [ConnectedSpace N]
    (hg : LengthMetricComplete g) (hh : LengthMetricComplete h)
    (I : TangentIsometry g h p q) (x : M) (v : TangentSpace S x)
    {y : N} (B : TangentIsometry g h
      ((unitSegment g hg ⟨x, v⟩).phase (unitSegment g hg ⟨x, v⟩).right).1 y)
    (hB : Attainable I _ y B) :
    ∃ (w : N) (A : TangentIsometry g h x w), Attainable I x w A ∧
      let γ := unitSegment g hg ⟨x, v⟩
      let δ := unitSegment h hh ⟨w, A.val v⟩
      let ex := congrArg Sigma.fst (unitSegment_left g hg ⟨x, v⟩)
      let ey := congrArg Sigma.fst (unitSegment_left h hh ⟨w, A.val v⟩)
      ∃ e : (δ.phase δ.right).1 = y,
        (advanceValue γ δ γ.left γ.right (TangentIsometry.reindex A ex.symm ey.symm)).reindex rfl e = B := by
  let γ := unitSegment g hg ⟨x, v⟩
  obtain ⟨δ, C, e, hC, hm, hr⟩ := attained_from_reverse hh I γ B hB
  let ex := congrArg Sigma.fst (unitSegment_left g hg ⟨x, v⟩)
  let w := (δ.phase δ.left).1
  let A := TangentIsometry.reindex C ex rfl
  have hxV : fiberCast ex (γ.phase γ.left).2 = v :=
    phase_fiberCast (unitSegment_left g hg ⟨x, v⟩)
  have hyV : A.val v = (δ.phase δ.left).2 := by
    rw [← hxV, TangentIsometry.reindex_apply]
    have hhx : fiberCast ex.symm (fiberCast ex (γ.phase γ.left).2) = (γ.phase γ.left).2 :=
      eq_of_heq ((fiberCast_heq _ _).trans (fiberCast_heq _ _))
    rwa [hhx]
  have eδ : δ = unitSegment h hh ⟨w, A.val v⟩ := by
    apply segment_unique
    have ephase : δ.phase δ.left = (⟨w, A.val v⟩ : Phase T) :=
      Sigma.ext rfl (heq_of_eq hyV.symm)
    exact ephase.trans
      (unitSegment_left h hh ⟨w, A.val v⟩).symm
  have hA := attainable_reindex C ex rfl hC
  refine ⟨w, A, hA, ?_⟩
  intro γ' δ' ex' ey'
  have aux (η : Segment (leviCivitaConnectionValue h) 0 1)
      (hη : η = δ) (ey : (η.phase η.left).1 = w) :
      ∃ e : (η.phase η.right).1 = y,
        (advanceValue γ η γ.left γ.right (TangentIsometry.reindex A ex.symm ey.symm)).reindex rfl e = B := by
    subst η
    refine ⟨e, ?_⟩
    change (advanceValue γ δ γ.left γ.right (TangentIsometry.reindex (TangentIsometry.reindex C ex rfl) ex.symm ey.symm)).reindex rfl e = B
    rw [iso_reindex_reindex]
    exact hr
  exact aux δ' eδ.symm ey'

set_option maxHeartbeats 1200000 in
theorem attainableGerm_sheets : AttainableGermSheets.{u} := by
  intro n M N _ _ _ _ S T g h hg hh p q I hc x E hE r d hd Index
  let F (i : Index) := development (riemannianGeodesicFamilyValue h) x i.val.1 i.val.2.val E d
  have hrad (i : Index) := radial_representative hg hh I hc i.val.2 i.property E hE r d hd
  let f (i : Index) : LocalRepresentative g h := ⟨F i, d.source, (hrad i).1⟩
  have hsec (i : Index) (z : d.source) : IsAttainableGerm I ((f i).sectionMap z) := by
    let v := E.symm (d z.val).val
    obtain ⟨hv, ez⟩ := normal_coordinate_endpoint hd z
    let γ := unitSegment g hg ⟨x, v⟩
    let δ := unitSegment h hh ⟨i.val.1, i.val.2.val v⟩
    let ex := congrArg Sigma.fst (unitSegment_left g hg ⟨x, v⟩)
    let ey := congrArg Sigma.fst (unitSegment_left h hh ⟨i.val.1, i.val.2.val v⟩)
    let C := advanceValue γ δ γ.left γ.right (TangentIsometry.reindex i.val.2 ex.symm ey.symm)
    have hatt : Attainable I (γ.phase γ.right).1 (δ.phase δ.right).1 C :=
      attainable_advance g h I i.val.2 i.property γ δ ex ey (unitSegment_matching hg hh i.val.2 v) γ.right
    refine ⟨_, (TangentIsometry.reindex C ez rfl), attainable_reindex C ez rfl hatt, ?_⟩
    exact (germHasCenterData_section_iff (f i) z _ _).mpr
      (center_reindex C ez rfl ((hrad i).2.2 v hv))
  let sheet (i : Index) (z : d.source) : AttainableGermSpace I := ⟨(f i).sectionMap z, hsec i z⟩
  refine ⟨f, fun _ => rfl, sheet, fun i => ⟨fun _ _ => rfl, (hrad i).2.1,
    open_attainable_section I (f i) (hsec i), fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
  intro a ha
  obtain ⟨k, z, hz⟩ := germ_has_representative a.val
  have ez : z.val = attainableGermProjection a := congrArg Sigma.fst hz
  let z' : d.source := ⟨z.val, ez.symm ▸ ha⟩
  have hk : IsAttainableGerm I (k.sectionMap z) := hz.symm ▸ a.property
  obtain ⟨y, B, hB, hBk⟩ := hk
  have hcB := (germHasCenterData_section_iff k z y B.val).mp hBk
  let v := E.symm (d z.val).val
  obtain ⟨hv, e⟩ := normal_coordinate_endpoint hd z'
  let γ := unitSegment g hg ⟨x, v⟩
  have hB' := attainable_reindex B e.symm rfl hB
  obtain ⟨w, A, hA, ey, hr⟩ := unitSegment_retakes hg hh I x v (TangentIsometry.reindex B e.symm rfl) hB'
  let i : Index := ⟨⟨w, A⟩, hA⟩
  let δ := unitSegment h hh ⟨w, A.val v⟩
  let ex₀ := congrArg Sigma.fst (unitSegment_left g hg ⟨x, v⟩)
  let ey₀ := congrArg Sigma.fst (unitSegment_left h hh ⟨w, A.val v⟩)
  let C := advanceValue γ δ γ.left γ.right (TangentIsometry.reindex A ex₀.symm ey₀.symm)
  have hEq : (TangentIsometry.reindex C e ey) = B := by
    calc
      (TangentIsometry.reindex C e ey) = TangentIsometry.reindex (TangentIsometry.reindex C rfl ey) e rfl :=
        (iso_reindex_reindex _ _ _ _ _).symm
      _ = TangentIsometry.reindex (TangentIsometry.reindex B e.symm rfl) e rfl :=
        congrArg (fun L => TangentIsometry.reindex L e rfl) hr
      _ = B := by rw [iso_reindex_reindex]; rfl
  have hiB : HasCenterData (f i).toFun z.val y B.val := by
    rw [← hEq]
    exact center_reindex C e ey ((hrad i).2.2 v hv)
  have ei : sheet i z' = a := Subtype.ext
    ((section_eq_of_center (f i) k z.val z'.property z.property y B.val hiB hcB).trans hz)
  refine ⟨i, ⟨z', ei⟩, ?_⟩
  rintro j ⟨w', hw'⟩
  have hwz : w' = z' := Subtype.ext
    (congrArg (attainableGermProjection (I := I)) (hw'.trans ei.symm))
  subst w'
  have eg : (f j).sectionMap z' = (f i).sectionMap z' :=
    congrArg Subtype.val (hw'.trans ei.symm)
  have hev : (f j).toFun =ᶠ[𝓝 z.val] (f i).toFun :=
    (germ_eq_iff (f j) (f i) z.val z'.property z'.property).mp
      (eq_of_heq (Sigma.mk.inj eg).2)
  have hcenter : (f j).toFun =ᶠ[𝓝 x] (f i).toFun :=
    Holonomy.Rigidity.germ_rigidityOn (hrad j).1 (hrad i).1
      (normal_chart_source_preconnected g _ x E r d hd) z'.property hev x hd.2.2.1
  apply Subtype.ext
  exact center_pair_unique ((hrad i).1.2 x hd.2.2.1).1
    (hasCenterData_congr_germ (hrad j).2.1 hcenter) (hrad i).2.1

end Geo0702
