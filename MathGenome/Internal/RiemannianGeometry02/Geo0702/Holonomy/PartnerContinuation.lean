import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PartnerData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Complete
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PartnerContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702

open Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.ParallelData
open P202.Geometry.GeodesicIVP
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Holonomy.PartnerData (segmentCurveValue segmentCurve_apply
  segmentTransportValue prefixTransportValue breakVelocityValue transportedIsometryValue)
open Specs.Geo0702.Holonomy.PartnerContinuation

universe u v
variable {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {g : RiemannianMetric S} {h : RiemannianMetric T}

private theorem segment_unique {C : Connection (tangentBundle S)} {a b : ℝ}
    (γ δ : Segment C a b) (he : γ.phase γ.left = δ.phase δ.left) : γ = δ := by
  obtain ⟨J, z, hz, hg, hez⟩ := γ.extends_geodesic
  obtain ⟨K, w, hw, hk, hew⟩ := δ.extends_geodesic
  have hmeet : z a = w a := (hez γ.left).trans (he.trans (hew δ.left).symm)
  have hh := overlap_unique S C J K z w hg hk a
    ⟨hz γ.left.property, hw δ.left.property⟩ hmeet
  have hphase : γ.phase = δ.phase := by
    funext t
    exact (hez t).symm.trans ((hh ⟨hz t.property, hw t.property⟩).trans (hew t))
  cases γ
  cases δ
  cases hphase
  rfl

theorem partnerSegment_existsUnique : SegmentExistsUniqueStatement.{v} := by
  intro m N _ T h _ hc a b hab w
  let F := riemannianGeodesicFamily h
  let J := F.interval w
  let z := F.curve w
  let K := affineInterval J 1 (-a) one_ne_zero
  have hK : Icc a b ⊆ K.carrier := by
    intro t ht
    change 1 * t + -a ∈ J.carrier
    rw [show J.carrier = univ from complete_geodesicDomain h hc w]
    trivial
  have hF := riemannianGeodesicFamily_spec h w
  let δ := restrictSegmentValue (leviCivitaConnection h) K (affineCurve T z 1 (-a))
    (geodesic_affine _ 1 (-a) hF.2.2.1) hab hK
  have hδ : δ.phase δ.left = w := by
    change affineCurve T z 1 (-a) a = w
    simpa only [affineCurve, one_mul, add_neg_cancel, one_smul, Sigma.eta] using hF.2.1
  exact ⟨δ, hδ, fun η hη => segment_unique η δ (hη.trans hδ.symm)⟩

private theorem fiberCast_chain {K : Type*} {E : K → Type*} {x y z : K}
    (hxy : x = y) (hyz : y = z) (v : E x) :
    fiberCast hyz (fiberCast hxy v) = fiberCast (hxy.trans hyz) v := by
  subst y z
  rfl

@[simp] private theorem fiberCast_identity {K : Type*} {E : K → Type*} {x : K}
    (hh : x = x) (v : E x) : fiberCast hh v = v := rfl

private theorem segment_apply (g : RiemannianMetric S) {a b : ℝ}
    (γ : Segment (leviCivitaConnection g) a b) (s t : Icc a b)
    (X : TangentSpace S (γ.phase s).1) :
    (segmentTransportValue g γ s t).val X =
      fiberCast (segmentCurve_apply γ t)
        (transport (leviCivitaConnection g) (segmentCurveValue γ) s t
          (fiberCast (segmentCurve_apply γ s).symm X)) :=
  GeodesicSegment.parallelTransport_apply g γ s t X

private theorem fiberCast_heq {K : Type*} {E : K → Type*} {x y : K}
    (e : x = y) (v : E x) : HEq (fiberCast e v) v := by
  cases e
  rfl

private theorem phase_fiberCast {x y : Phase S} (e : x = y) :
    fiberCast (congrArg Sigma.fst e) x.2 = y.2 := by
  cases e
  rfl

private theorem segment_transport_comp (g : RiemannianMetric S) {a b : ℝ}
    (γ : Segment (leviCivitaConnection g) a b) (r s t : Icc a b) :
    (segmentTransportValue g γ r s).trans (segmentTransportValue g γ s t) =
      segmentTransportValue g γ r t := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro X
  simp only [Specs.Geo0702.Holonomy.PartnerData.TangentIsometry.trans, LinearEquiv.trans_apply,
    segment_apply, fiberCast_chain, fiberCast_identity,
    ]
  rw [Geo0701.C0104.transport_comp (leviCivitaConnection g) (segmentCurveValue γ) r s t]

private theorem segment_transport_self (g : RiemannianMetric S) {a b : ℝ}
    (γ : Segment (leviCivitaConnection g) a b) (s : Icc a b) :
    segmentTransportValue g γ s s = TangentIsometry.refl g (γ.phase s).1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro X
  simp only [segment_apply, P202.Geometry.ParallelTransport.transport_refl
    (leviCivitaConnection g) (segmentCurveValue γ) s, fiberCast_chain, fiberCast_identity, TangentIsometry.refl,
    Specs.Geo0702.Holonomy.PartnerData.TangentIsometry.refl, LinearEquiv.refl_apply]

private theorem segment_transport_symm (g : RiemannianMetric S) {a b : ℝ}
    (γ : Segment (leviCivitaConnection g) a b) (s t : Icc a b) :
    (segmentTransportValue g γ s t).symm = segmentTransportValue g γ t s := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro X
  apply (segmentTransportValue g γ s t).val.injective
  change (segmentTransportValue g γ s t).val
      ((segmentTransportValue g γ s t).val.symm X) =
    ((segmentTransportValue g γ t s).trans (segmentTransportValue g γ s t)).val X
  rw [LinearEquiv.apply_symm_apply, segment_transport_comp, segment_transport_self]
  rfl

theorem advance_comp : AdvanceCompositionStatement.{u,v} := by
  intro n m M N _ _ S T g h a b γ δ r s t A
  apply Subtype.ext
  apply LinearEquiv.ext
  intro X
  simp only [advanceValue, segment_transport_symm,
    Specs.Geo0702.Holonomy.PartnerData.TangentIsometry.trans, LinearEquiv.trans_apply]
  have h1 : (segmentTransportValue g γ s r).val ((segmentTransportValue g γ t s).val X) =
      (segmentTransportValue g γ t r).val X :=
    congrArg (fun B : TangentIsometry g g (γ.phase t).1 (γ.phase r).1 => B.val X)
      (segment_transport_comp g γ t s r)
  rw [h1]
  exact congrArg (fun B : TangentIsometry h h (δ.phase r).1 (δ.phase t).1 =>
    B.val (A.val ((segmentTransportValue g γ t r).val X)))
    (segment_transport_comp h δ r s t)

theorem advance_refl : AdvanceReflStatement.{u,v} := by
  intro n m M N _ _ S T g h a b γ δ s A
  apply Subtype.ext
  apply LinearEquiv.ext
  intro X
  simp only [advanceValue, segment_transport_self]
  rfl

private theorem segment_transport_reparam (g : RiemannianMetric S) {a b c d : ℝ}
    (γ : Segment (leviCivitaConnection g) a b) (η : Segment (leviCivitaConnection g) c d)
    (φ : ℝ → ℝ) (hm : MapsTo φ (Icc c d) (Icc a b))
    (hp : ∀ t : Icc c d, (η.phase t).1 = (γ.phase ⟨φ t, hm t.property⟩).1)
    (hd : Differentiable ℝ φ) (ho : Monotone φ ∨ Antitone φ) (s t : Icc c d) :
    (segmentTransportValue g η s t).reindex (hp s) (hp t) =
      segmentTransportValue g γ ⟨φ s, hm s.property⟩ ⟨φ t, hm t.property⟩ := by
  let G := segmentCurveValue γ
  let H := segmentCurveValue η
  have he : EqOn (G ∘ φ) H (Icc c d) := fun z hz =>
    (segmentCurve_apply γ ⟨φ z, hm hz⟩).trans
      ((hp ⟨z, hz⟩).symm.trans (segmentCurve_apply η ⟨z, hz⟩).symm)
  have hpd : Specs.Geo0702.Core.TransportLaws.PiecewiseDifferentiable φ c d :=
    ⟨hd.continuous.continuousOn, 1, fun _ => c, fun _ => d, fun _ => Subset.rfl,
      fun _ hz => ⟨0, hz⟩, fun _ => hd.differentiableOn⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro X
  change (TangentIsometry.reindex (segmentTransportValue g η s t) (hp s) (hp t)).val X = _
  rw [TangentIsometry.reindex_apply]
  simp only [segment_apply, fiberCast_chain]
  have ht' := transport_reparam (leviCivitaConnection g) G H φ Subset.rfl hm he hpd
    (ho.imp (fun hh => hh.monotoneOn _) (fun hh => hh.antitoneOn _)) s t
    (fiberCast (segmentCurve_apply γ ⟨φ s, hm s.property⟩).symm X)
  change transport _ H s t (fiberCast (he s.property) _) =
    fiberCast (he t.property) (transport _ G ⟨φ s, hm s.property⟩ ⟨φ t, hm t.property⟩ _) at ht'
  rw [fiberCast_chain] at ht'
  rw [ht', fiberCast_chain]

theorem segmentTransport_restrict : RestrictedTransportStatement.{u} := by
  intro n M _ S g a b c d γ hcd hs s t
  simpa only [TangentIsometry.reindex, Specs.Geo0702.Holonomy.PartnerData.TangentIsometry.reindex,
    restrictValue, id_eq] using segment_transport_reparam g γ (restrictValue γ hcd hs) id hs
      (fun _ => rfl) differentiable_id (Or.inl monotone_id) s t

theorem segmentTransport_reverse : ReversedTransportStatement.{u} := by
  intro n M _ S g a b γ
  obtain ⟨J, z, hz, hg, he⟩ := γ.extends_geodesic
  let K := affineInterval J (-1) (a+b) (by norm_num)
  let φ := fun t : ℝ => a+b-t
  have haff (t : ℝ) : (-1) * t + (a+b) = φ t := by dsimp [φ]; ring
  have hk : Icc a b ⊆ K.carrier := by
    intro t ht
    change (-1) * t + (a+b) ∈ J.carrier
    rw [haff]
    exact hz (reverseTime ⟨t, ht⟩).property
  let ρ := restrictSegmentValue (leviCivitaConnection g) K (affineCurve S z (-1) (a+b))
    (geodesic_affine _ (-1) (a+b) hg) γ.ordered hk
  have hphase (t : Icc a b) :
      ρ.phase t = ⟨(γ.phase (reverseTime t)).1, -(γ.phase (reverseTime t)).2⟩ := by
    change affineCurve S z (-1) (a+b) t = _
    let negPhase (w : Phase S) : Phase S := ⟨w.1, (-1 : ℝ) • w.2⟩
    change negPhase (z ((-1) * (t : ℝ) + (a+b))) = _
    rw [haff]
    change negPhase (z (reverseTime t)) = _
    rw [he (reverseTime t)]
    apply congrArg (fun v : TangentSpace S (γ.phase (reverseTime t)).1 =>
      (⟨(γ.phase (reverseTime t)).1, v⟩ : Phase S))
    exact neg_one_smul ℝ (γ.phase (reverseTime t)).2

  let hp := fun t => congrArg Sigma.fst (hphase t)
  refine ⟨ρ, hp, fun t => (Sigma.ext_iff.mp (hphase t)).2, ?_⟩
  intro s t
  exact segment_transport_reparam g γ ρ φ (fun _ ht => (reverseTime ⟨_, ht⟩).property) hp
    (Differentiable.sub (differentiable_const _) differentiable_id)
    (Or.inr fun x y hxy => sub_le_sub_left hxy _) s t

open P202.CurveConnectionData P202.Geometry.ParallelTransport

theorem segmentTransport_velocity : SegmentVelocityStatement.{u} := by
  intro n M _ S g a b γ s t
  let C := leviCivitaConnection g
  let c := segmentCurveValue γ
  let f : (r : ℝ) → TangentSpace S (c r) := fun r => (γ.phaseRepresentative r).2
  obtain ⟨I, z, hz, hg, he⟩ := γ.extends_geodesic
  have hp (r : ℝ) (hr : r ∈ Icc a b) : z r = γ.phaseRepresentative r :=
    (he ⟨r, hr⟩).trans (GeodesicSegment.phaseRepresentative_on γ hr).symm
  obtain ⟨G, _, hbridge⟩ := spray_exists S C
  have hcont : ContinuousOn (fun r => (⟨c r, f r⟩ : Phase S)) (Icc a b) := by
    apply (((hbridge I z).mpr hg).1.mono hz).congr
    intro r hr
    exact (hp r hr).symm
  have hnodes (i : Fin c.pieces) : c.node i.castSucc = a ∧ c.node i.succ = b := by
    change c.node ((show Fin 1 from i).castSucc) = a ∧ c.node ((show Fin 1 from i).succ) = b
    have hi : (show Fin 1 from i) = 0 := Subsingleton.elim _ _
    rw [hi]
    exact ⟨rfl, rfl⟩
  have hreg : P202.CurveData.CoordinateC1On S c (Icc a b) :=
    c.regular (show Fin c.pieces from (0 : Fin 1))
  have hD (r : ℝ) (hr : r ∈ Icc a b) :
      HasCovariantDerivativeWithinAt C c f (Icc a b) r 0 := by
    have hd := covariantDerivative_mono (hg r (hz hr)).2 (subset_univ (Icc a b))
    exact P202.Geometry.GeodesicCriticalityCorners.parallelWithinAt_congr_eqOn C hr
      (fun r hr => congrArg Sigma.fst (hp r hr))
      (fun r hr => (Sigma.ext_iff.mp (hp r hr)).2) hd
  have hcont' : ContinuousOn (fun r =>
      (⟨c r, f r⟩ : Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean n)
        (TangentSpace S))) (Icc a b) := fun r hr =>
    ((tangentRealization S).smooth_from_original _).1.comp_continuousWithinAt (hcont r hr)
  have hf : ParallelField C c f :=
    ⟨hcont', fun i => by
      rw [(hnodes i).1, (hnodes i).2]
      exact c1FieldOn_of_parallel_equation C γ.ordered hreg c.continuousOn hcont' hD,
      fun i => by
        rw [(hnodes i).1, (hnodes i).2]
        exact fun _ => hD⟩

  have hfs (r : Icc a b) :
      f r = fiberCast (segmentCurve_apply γ r).symm (γ.phase r).2 := by
    exact (phase_fiberCast (GeodesicSegment.phaseRepresentative_on γ r.property).symm).symm

  have hu := Geo0701.C0104.selectedField_parallel C c s (f s)
  have ht := parallel_ext C c hu.1 hf s hu.2 t t.property
  change transport C c s t (f s) = f t at ht
  rw [segment_apply, ← hfs s, ht, hfs t, fiberCast_chain]
  rfl

theorem advance_velocity : AdvanceVelocityStatement.{u,v} := by
  intro n m M N _ _ S T g h a b γ δ s t A hA
  simp only [advanceValue, segment_transport_symm,
    Specs.Geo0702.Holonomy.PartnerData.TangentIsometry.trans, LinearEquiv.trans_apply]
  rw [segmentTransport_velocity g, hA, segmentTransport_velocity h]


private def onMesh (γ : Broken (leviCivitaConnection g))
    (y : Fin (γ.pieces + 1) → N)
    (e : ∀ i : Fin γ.pieces, Segment (leviCivitaConnection h)
      (γ.node i.castSucc) (γ.node i.succ))
    (hs : ∀ i, ((e i).phase (e i).left).1 = y i.castSucc)
    (ht : ∀ i, ((e i).phase (e i).right).1 = y i.succ) :
    Broken (leviCivitaConnection h) :=
  ⟨γ.pieces, γ.node, γ.increasing, y, e, hs, ht⟩

private theorem partner_onMesh {p : M} {q : N} (I : TangentIsometry g h p q)
    (γ : Broken (leviCivitaConnection g)) (δ : Broken (leviCivitaConnection h))
    (H : IsGeodesicPartner I γ δ) :
    ∃ y e hs ht, δ = onMesh γ y e hs ht := by
  obtain ⟨k, node, hi, y, e, hs, ht⟩ := δ
  have hpieces : γ.pieces = k := H.pieces_eq
  subst k
  have hnode : γ.node = node := funext H.nodes_eq
  subst node
  exact ⟨y, e, hs, ht, rfl⟩

private def nextPhase {p : M} {q : N} (I : TangentIsometry g h p q)
    (γ : Broken (leviCivitaConnection g)) (hp : γ.point 0 = p) (i : Fin γ.pieces)
    (y : N) (P : TangentIsometry h h q y) : Phase T :=
  ⟨y, (TangentIsometry.trans
    (TangentIsometry.trans (TangentIsometry.symm (prefixTransportValue g γ i.castSucc))
      (TangentIsometry.reindex I hp.symm rfl)) P).val (breakVelocityValue γ i)⟩

private theorem nextPhase_partner {p : M} {q : N} (I : TangentIsometry g h p q)
    (γ : Broken (leviCivitaConnection g))
    (y : Fin (γ.pieces + 1) → N)
    (e : ∀ i : Fin γ.pieces, Segment (leviCivitaConnection h)
      (γ.node i.castSucc) (γ.node i.succ))
    (hs : ∀ i, ((e i).phase (e i).left).1 = y i.castSucc)
    (ht : ∀ i, ((e i).phase (e i).right).1 = y i.succ)
    (hp : γ.point 0 = p) (hq : y 0 = q) :
    IsGeodesicPartner I γ (onMesh γ y e hs ht) ↔
      ∀ i : Fin γ.pieces, (e i).phase (e i).left =
        nextPhase I γ hp i (y i.castSucc)
          ((prefixTransportValue h (onMesh γ y e hs ht) i.castSucc).reindex hq rfl) := by
  -- Generalize the marked target to the first mesh point so all casts at that point compute.
  subst q
  constructor
  · intro H i
    have hv := H.velocities i
    change (nextPhase I γ hp i (y i.castSucc)
      (TangentIsometry.reindex (prefixTransportValue h (onMesh γ y e hs ht) i.castSucc)
        rfl rfl)).2 = fiberCast (hs i) ((e i).phase (e i).left).2 at hv
    exact Sigma.ext (hs i) ((fiberCast_heq (hs i) _).symm.trans (heq_of_eq hv.symm))
  · intro H
    refine ⟨hp, rfl, rfl, fun _ => rfl, fun i => ?_⟩
    exact (phase_fiberCast (H i)).symm

private def pushState {q : N} {a b : ℝ} (Z : Σ y : N, TangentIsometry h h q y)
    (d : Segment (leviCivitaConnection h) a b) (hs : (d.phase d.left).1 = Z.1) :
    Σ y : N, TangentIsometry h h q y :=
  ⟨(d.phase d.right).1, TangentIsometry.trans Z.2
    (TangentIsometry.reindex (segmentTransportValue h d d.left d.right) hs rfl)⟩

private theorem pushState_congr {q : N} {a b : ℝ}
    {Z Z' : Σ y : N, TangentIsometry h h q y} (hz : Z = Z')
    {d d' : Segment (leviCivitaConnection h) a b} (hd : d = d')
    (hs : (d.phase d.left).1 = Z.1) (hs' : (d'.phase d'.left).1 = Z'.1) :
    pushState Z d hs = pushState Z' d' hs' := by
  subst Z' d'
  rfl

private theorem transportState_succ {q : N} (δ : Broken (leviCivitaConnection h))
    (hq : δ.point 0 = q) (i : Fin δ.pieces) :
    (⟨δ.point i.succ, TangentIsometry.reindex (prefixTransportValue h δ i.succ) hq rfl⟩ :
      Σ y : N, TangentIsometry h h q y) =
    pushState ⟨δ.point i.castSucc,
      TangentIsometry.reindex (prefixTransportValue h δ i.castSucc) hq rfl⟩
      (δ.segment i) (δ.starts i) := by
  have commute {w x z z' q' : N} (P : TangentIsometry h h w x)
      (Q : TangentIsometry h h x z) (hw : w = q') (hz : z = z') :
      (⟨z', TangentIsometry.reindex
        (TangentIsometry.trans P (TangentIsometry.reindex Q rfl hz)) hw rfl⟩ :
          Σ y : N, TangentIsometry h h q' y) =
      ⟨z, TangentIsometry.trans (TangentIsometry.reindex P hw rfl) Q⟩ := by
    subst q' z'
    rfl
  have hreindex {w x z x' z' : N} (Q : TangentIsometry h h w x)
      (e : w = x') (f : x = z) (k : z = z') :
      TangentIsometry.reindex (TangentIsometry.reindex Q e f) rfl k =
      TangentIsometry.reindex Q e (f.trans k) := by
    subst x' z z'
    rfl
  have hh := commute (prefixTransportValue h δ i.castSucc)
    (TangentIsometry.reindex (segmentTransportValue h (δ.segment i)
      (δ.segment i).left (δ.segment i).right) (δ.starts i) rfl) hq (δ.finishes i)
  rw [hreindex] at hh
  exact hh

private theorem onMesh_congr (γ : Broken (leviCivitaConnection g))
    {y y' : Fin (γ.pieces + 1) → N} (hy : y = y')
    {e e' : ∀ i : Fin γ.pieces, Segment (leviCivitaConnection h)
      (γ.node i.castSucc) (γ.node i.succ)} (he : e = e')
    (hs : ∀ i, ((e i).phase (e i).left).1 = y i.castSucc)
    (ht : ∀ i, ((e i).phase (e i).right).1 = y i.succ)
    (hs' : ∀ i, ((e' i).phase (e' i).left).1 = y' i.castSucc)
    (ht' : ∀ i, ((e' i).phase (e' i).right).1 = y' i.succ) :
    onMesh γ y e hs ht = onMesh γ y' e' hs' ht' := by
  subst y' e'
  rfl

theorem partner_existsUnique : PartnerExistsUniqueStatement.{u,v} := by
  intro n m M N _ _ S T g h _ hc p q I γ hp
  let State := Σ y : N, TangentIsometry h h q y
  let initial : State := ⟨q, TangentIsometry.refl h q⟩
  let stepSegment (i : Fin γ.pieces) (Z : State) :=
    Classical.choose (partnerSegment_existsUnique h hc (γ.segment i).ordered
      (nextPhase I γ hp i Z.1 Z.2)).exists
  have hseg (i : Fin γ.pieces) (Z : State) :
      (stepSegment i Z).phase (stepSegment i Z).left = nextPhase I γ hp i Z.1 Z.2 :=
    Classical.choose_spec (partnerSegment_existsUnique h hc (γ.segment i).ordered
      (nextPhase I γ hp i Z.1 Z.2)).exists
  let step (i : Fin γ.pieces) (Z : State) : State :=
    pushState Z (stepSegment i Z) (congrArg Sigma.fst (hseg i Z))
  let state : Fin (γ.pieces + 1) → State := Fin.induction (motive := fun _ => State) initial step
  have hstep (i : Fin γ.pieces) : state i.succ = step i (state i.castSucc) :=
    rfl
  let y := fun j => (state j).1
  let e := fun i => stepSegment i (state i.castSucc)
  have hs (i : Fin γ.pieces) : ((e i).phase (e i).left).1 = y i.castSucc :=
    congrArg Sigma.fst (hseg i (state i.castSucc))
  have ht (i : Fin γ.pieces) : ((e i).phase (e i).right).1 = y i.succ :=
    (congrArg Sigma.fst (hstep i)).symm
  let δ := onMesh γ y e hs ht
  let pathState (δ' : Broken (leviCivitaConnection h)) (hq : δ'.point 0 = q)
      (j : Fin (δ'.pieces + 1)) : State :=
    ⟨δ'.point j, TangentIsometry.reindex (prefixTransportValue h δ' j) hq rfl⟩
  have hprefix (j : Fin (γ.pieces + 1)) : pathState δ rfl j = state j := by
    refine Fin.induction ?_ (fun i ih => ?_) j
    · rfl
    · exact (transportState_succ δ rfl i).trans
        (pushState_congr ih rfl (hs i) (congrArg Sigma.fst (hseg i (state i.castSucc))))
  have hδ : IsGeodesicPartner I γ δ :=
    (nextPhase_partner I γ y e hs ht hp rfl).mpr (fun i => by
      exact (hseg i (state i.castSucc)).trans
        (congrArg (fun Z : State => nextPhase I γ hp i Z.1 Z.2)
          (hprefix i.castSucc).symm))
  refine ⟨δ, hδ, ?_⟩
  intro η hη
  obtain ⟨y', e', hs', ht', rfl⟩ := partner_onMesh I γ η hη
  have hq' : y' 0 = q := hη.target_start
  have hη' := (nextPhase_partner I γ y' e' hs' ht' hp hq').mp hη
  let δ' := onMesh γ y' e' hs' ht'
  have hinitial : pathState δ' hq' 0 = initial := by
    change (⟨y' 0, TangentIsometry.reindex (TangentIsometry.refl h (y' 0)) hq' rfl⟩ :
      State) = ⟨q, TangentIsometry.refl h q⟩
    have init_cast {y0 q0 : N} (e0 : y0 = q0) :
        (⟨y0, TangentIsometry.reindex (TangentIsometry.refl h y0) e0 rfl⟩ :
          Σ y : N, TangentIsometry h h q0 y) = ⟨q0, TangentIsometry.refl h q0⟩ := by
      subst q0
      rfl
    exact init_cast hq'

  have heq (j : Fin (γ.pieces + 1)) : pathState δ' hq' j = state j := by
    refine Fin.induction hinitial (fun i ih => ?_) j
    have he : e' i = e i :=
      segment_unique _ _ ((hη' i).trans
        ((congrArg (fun Z : State => nextPhase I γ hp i Z.1 Z.2) ih).trans
          (hseg i (state i.castSucc)).symm))
    exact (transportState_succ δ' hq' i).trans
      (pushState_congr ih he (hs' i) (congrArg Sigma.fst (hseg i (state i.castSucc))))
  apply onMesh_congr γ (funext (fun j => congrArg Sigma.fst (heq j)))
  exact funext fun i => segment_unique _ _ ((hη' i).trans
    ((congrArg (fun Z : State => nextPhase I γ hp i Z.1 Z.2) (heq i.castSucc)).trans
      (hseg i (state i.castSucc)).symm))


private def alignSegment {C : Connection (tangentBundle S)} {a b a' b' : ℝ}
    (d : Segment C a b) (ha : a = a') (hb : b = b') : Segment C a' b' := by
  subst a' b'
  exact d

@[simp] private theorem alignSegment_left {C : Connection (tangentBundle S)} {a b a' b' : ℝ}
    (d : Segment C a b) (ha : a = a') (hb : b = b') :
    (alignSegment d ha hb).phase (alignSegment d ha hb).left = d.phase d.left := by
  subst a' b'
  rfl

@[simp] private theorem alignSegment_right {C : Connection (tangentBundle S)} {a b a' b' : ℝ}
    (d : Segment C a b) (ha : a = a') (hb : b = b') :
    (alignSegment d ha hb).phase (alignSegment d ha hb).right = d.phase d.right := by
  subst a' b'
  rfl

private def snocNode {k : ℕ} {A : Type*} (f : Fin k → A) (x : A) :
    Fin (k+1) → A := Fin.snoc (α := fun _ => A) f x

@[simp] private theorem snocNode_cast {k : ℕ} {A : Type*}
    (f : Fin k → A) (x : A) (i : Fin k) : snocNode f x i.castSucc = f i :=
  Fin.snoc_castSucc (α := fun _ => A) x f i

@[simp] private theorem snocNode_last {k : ℕ} {A : Type*}
    (f : Fin k → A) (x : A) : snocNode f x (Fin.last k) = x :=
  Fin.snoc_last (α := fun _ => A) x f

private def snocSegment {C : Connection (tangentBundle S)} (γ : Broken C) {b : ℝ}
    (d : Segment C (γ.node (Fin.last γ.pieces)) b) :
    ∀ i : Fin (γ.pieces + 1),
      Segment C (snocNode γ.node b i.castSucc) (snocNode γ.node b i.succ) :=
  Fin.snoc (α := fun i => Segment C (snocNode γ.node b i.castSucc)
    (snocNode γ.node b i.succ)) (fun i => alignSegment (γ.segment i) (snocNode_cast ..).symm
    (by simpa only [← Fin.castSucc_succ] using (snocNode_cast γ.node b i.succ).symm))
    (alignSegment d (snocNode_cast ..).symm (snocNode_last ..).symm)

private def snocBroken {C : Connection (tangentBundle S)} (γ : Broken C) {b : ℝ}
    (d : Segment C (γ.node (Fin.last γ.pieces)) b)
    (hs : (d.phase d.left).1 = γ.point (Fin.last γ.pieces)) : Broken C where
  pieces := γ.pieces + 1
  node := snocNode γ.node b
  increasing := by
    intro i j hij
    induction i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using (γ.increasing.monotone (Fin.le_last i)).trans_lt d.ordered
      | cast j => simpa using γ.increasing (Fin.castSucc_lt_castSucc_iff.mp hij)
  point := snocNode γ.point (d.phase d.right).1
  segment := snocSegment γ d
  starts := fun i => Fin.lastCases
    (by simp [snocSegment, hs])
    (fun j => by simpa [snocSegment] using γ.starts j) i
  finishes := fun i => Fin.lastCases
    (by simp [snocSegment])
    (fun j => by simpa [snocSegment, ← Fin.castSucc_succ] using γ.finishes j) i

private theorem iso_reindex_reindex
    {p p' p'' : M} {q q' q'' : N} (I : TangentIsometry g h p q)
    (a : p = p') (b : q = q') (c : p' = p'') (d : q' = q'') :
    TangentIsometry.reindex (TangentIsometry.reindex I a b) c d =
      TangentIsometry.reindex I (a.trans c) (b.trans d) := by
  subst p' p'' q' q''
  rfl

private theorem iso_trans_reindex
    {p p' : M} {q q' r r' : N} (I : TangentIsometry g h p q)
    (J : TangentIsometry h h q r) (a : p = p') (b : q = q') (c : r = r') :
    TangentIsometry.trans (TangentIsometry.reindex I a b)
      (TangentIsometry.reindex J b c) =
      TangentIsometry.reindex (TangentIsometry.trans I J) a c := by
  subst p' q' r'
  rfl

private def edgeTransport (g : RiemannianMetric S) (γ : Broken (leviCivitaConnection g))
    (i : Fin γ.pieces) : TangentIsometry g g (γ.point i.castSucc) (γ.point i.succ) :=
  TangentIsometry.reindex (segmentTransportValue g (γ.segment i)
    (γ.segment i).left (γ.segment i).right) (γ.starts i) (γ.finishes i)

private theorem snoc_point_cast {C : Connection (tangentBundle S)}
    (γ : Broken C) {b : ℝ} (d : Segment C (γ.node (Fin.last γ.pieces)) b)
    (hs) (i : Fin (γ.pieces + 1)) :
    (snocBroken γ d hs).point i.castSucc = γ.point i :=
  snocNode_cast ..

private theorem aligned_transport_to (g : RiemannianMetric S) {a b a' b' : ℝ}
    {d : Segment (leviCivitaConnection g) a b} {D : Segment (leviCivitaConnection g) a' b'}
    (ha : a = a') (hb : b = b') (he : D = alignSegment d ha hb)
    {p q : M} (hp : (D.phase D.left).1 = p) (hq : (D.phase D.right).1 = q) :
    TangentIsometry.reindex (segmentTransportValue g D D.left D.right) hp hq =
      TangentIsometry.reindex (segmentTransportValue g d d.left d.right)
        ((congrArg Sigma.fst (alignSegment_left d ha hb)).symm.trans
          ((congrArg (fun E : Segment (leviCivitaConnection g) a' b' =>
            (E.phase E.left).1) he).symm.trans hp))
        ((congrArg Sigma.fst (alignSegment_right d ha hb)).symm.trans
          ((congrArg (fun E : Segment (leviCivitaConnection g) a' b' =>
            (E.phase E.right).1) he).symm.trans hq)) := by
  subst a' b' D
  rfl

private theorem snoc_edge_cast (g : RiemannianMetric S)
    (γ : Broken (leviCivitaConnection g)) {b : ℝ}
    (d : Segment (leviCivitaConnection g) (γ.node (Fin.last γ.pieces)) b)
    (hs) (i : Fin γ.pieces) :
    TangentIsometry.reindex (edgeTransport g (snocBroken γ d hs) i.castSucc)
      (snoc_point_cast γ d hs i.castSucc) (snoc_point_cast γ d hs i.succ) =
        edgeTransport g γ i := by
  unfold edgeTransport
  rw [iso_reindex_reindex]
  apply aligned_transport_to g (snocNode_cast γ.node b i.castSucc).symm
    (snocNode_cast γ.node b i.succ).symm
  simp only [snocBroken, snocSegment, Fin.snoc_castSucc]


private theorem snoc_prefix (g : RiemannianMetric S)
    (γ : Broken (leviCivitaConnection g)) {b : ℝ}
    (d : Segment (leviCivitaConnection g) (γ.node (Fin.last γ.pieces)) b)
    (hs) (i : Fin (γ.pieces + 1)) :
    TangentIsometry.reindex (prefixTransportValue g (snocBroken γ d hs) i.castSucc)
      (snoc_point_cast γ d hs 0) (snoc_point_cast γ d hs i) =
        prefixTransportValue g γ i := by
  refine Fin.induction ?_ (fun k ih => ?_) i
  · have refl_change {x y : M} (e : x = y) :
        TangentIsometry.reindex (TangentIsometry.refl g x) e e =
          TangentIsometry.refl g y := by subst y; rfl
    exact refl_change (snoc_point_cast γ d hs 0)
  · let Γ := snocBroken γ d hs
    change TangentIsometry.reindex
      (TangentIsometry.trans (prefixTransportValue g Γ k.castSucc.castSucc)
        (edgeTransport g Γ k.castSucc)) (snoc_point_cast γ d hs 0)
          (snoc_point_cast γ d hs k.succ) =
      TangentIsometry.trans (prefixTransportValue g γ k.castSucc) (edgeTransport g γ k)
    rw [← iso_trans_reindex _ _ _ (snoc_point_cast γ d hs k.castSucc), ih, snoc_edge_cast]

private theorem pointPair_change {p p' x x' : M} {q q' y y' : N}
    (P : TangentIsometry g g p x) (Q : TangentIsometry h h q y)
    (I : TangentIsometry g h p' q') (hp : p = p') (hq : q = q')
    (hx : x = x') (hy : y = y') :
    TangentIsometry.reindex (TangentIsometry.trans (TangentIsometry.trans
      (TangentIsometry.symm P) (TangentIsometry.reindex I hp.symm hq.symm)) Q) hx hy =
    TangentIsometry.trans (TangentIsometry.trans
      (TangentIsometry.symm (TangentIsometry.reindex P hp hx)) I)
      (TangentIsometry.reindex Q hq hy) := by
  subst p' q' x' y'
  rfl

private theorem phase_match {p p' : M} {q q' : N} (I : TangentIsometry g h p q)
    (a : p = p') (b : q = q') (v : TangentSpace S p) (w : TangentSpace T q) :
    (TangentIsometry.reindex I a b).val (fiberCast a v) = fiberCast b w ↔ I.val v = w := by
  subst p' q'
  rfl

private theorem snoc_phase_old {C : Connection (tangentBundle S)} (γ : Broken C) {b : ℝ}
    (d : Segment C (γ.node (Fin.last γ.pieces)) b) (hs) (i : Fin γ.pieces) :
    let e := (snocBroken γ d hs).segment i.castSucc
    e.phase e.left = (γ.segment i).phase (γ.segment i).left := by
  simp [snocBroken, snocSegment]

private theorem snoc_phase_last {C : Connection (tangentBundle S)} (γ : Broken C) {b : ℝ}
    (d : Segment C (γ.node (Fin.last γ.pieces)) b) (hs) :
    let e := (snocBroken γ d hs).segment (Fin.last γ.pieces)
    e.phase e.left = d.phase d.left := by
  simp [snocBroken, snocSegment]

private theorem snoc_terminal (g : RiemannianMetric S)
    (γ : Broken (leviCivitaConnection g)) {b : ℝ}
    (d : Segment (leviCivitaConnection g) (γ.node (Fin.last γ.pieces)) b)
    (hs) :
    let Γ := snocBroken γ d hs
    let j := Fin.last γ.pieces
    let Q := prefixTransportValue g Γ (Fin.last Γ.pieces)
    TangentIsometry.reindex Q (snoc_point_cast γ d hs 0)
      (snocNode_last γ.point (d.phase d.right).1) =
        TangentIsometry.trans (prefixTransportValue g γ j)
          (TangentIsometry.reindex (segmentTransportValue g d d.left d.right) hs rfl) := by
  dsimp only
  let Γ := snocBroken γ d hs
  let j := Fin.last γ.pieces
  change TangentIsometry.reindex (TangentIsometry.trans
    (prefixTransportValue g Γ j.castSucc) (edgeTransport g Γ j))
    (snoc_point_cast γ d hs 0) (snocNode_last _ _) = _
  rw [← iso_trans_reindex _ _ _ (snoc_point_cast γ d hs j), snoc_prefix]
  unfold edgeTransport
  rw [iso_reindex_reindex]
  apply congrArg (TangentIsometry.trans (prefixTransportValue g γ j))
  apply aligned_transport_to g (snocNode_cast γ.node b j).symm (snocNode_last γ.node b).symm
  simp only [Γ, j, snocBroken, snocSegment, Fin.snoc_last]


private def mapsPhase {x : M} {y : N} (A : TangentIsometry g h x y)
    (z : Phase S) (w : Phase T) (hz : z.1 = x) (hw : w.1 = y) : Prop :=
  A.val (fiberCast hz z.2) = fiberCast hw w.2

private theorem mapsPhase_congr {x x' : M} {y y' : N}
    (A : TangentIsometry g h x y) (A' : TangentIsometry g h x' y')
    (hx : x = x') (hy : y = y') (hA : TangentIsometry.reindex A hx hy = A')
    (z z' : Phase S) (w w' : Phase T) (hz : z = z') (hw : w = w')
    (h1 : z.1 = x) (h2 : w.1 = y) (h1' : z'.1 = x') (h2' : w'.1 = y') :
    mapsPhase A z w h1 h2 ↔ mapsPhase A' z' w' h1' h2' := by
  subst x' y' z' w' A'
  rfl

set_option maxHeartbeats 800000 in
private theorem transported_change {p : M} {q : N} (I : TangentIsometry g h p q)
    (γ Γ : Broken (leviCivitaConnection g)) (δ Δ : Broken (leviCivitaConnection h))
    (hp : γ.point 0 = p) (hq : δ.point 0 = q)
    (hP : Γ.point 0 = p) (hQ : Δ.point 0 = q)
    (i : Fin (γ.pieces+1)) (j : Fin (δ.pieces+1))
    (k : Fin (Γ.pieces+1)) (l : Fin (Δ.pieces+1))
    (hx : Γ.point k = γ.point i) (hy : Δ.point l = δ.point j)
    (hs : TangentIsometry.reindex (prefixTransportValue g Γ k) (hP.trans hp.symm) hx =
      prefixTransportValue g γ i)
    (ht : TangentIsometry.reindex (prefixTransportValue h Δ l) (hQ.trans hq.symm) hy =
      prefixTransportValue h δ j) :
    TangentIsometry.reindex (transportedIsometryValue I Γ Δ hP hQ k l) hx hy =
      transportedIsometryValue I γ δ hp hq i j := by
  calc
    _ = TangentIsometry.trans (TangentIsometry.trans
          (TangentIsometry.symm (TangentIsometry.reindex (prefixTransportValue g Γ k) hP hx)) I)
          (TangentIsometry.reindex (prefixTransportValue h Δ l) hQ hy) :=
      pointPair_change (prefixTransportValue g Γ k) (prefixTransportValue h Δ l) I hP hQ hx hy
    _ = _ := by
      have hS : TangentIsometry.reindex (prefixTransportValue g Γ k) hP hx =
          TangentIsometry.reindex (prefixTransportValue g γ i) hp rfl :=
        (iso_reindex_reindex (prefixTransportValue g Γ k) (hP.trans hp.symm) hx hp rfl).symm.trans
          (congrArg (fun A => TangentIsometry.reindex A hp rfl) hs)
      have hT : TangentIsometry.reindex (prefixTransportValue h Δ l) hQ hy =
          TangentIsometry.reindex (prefixTransportValue h δ j) hq rfl :=
        (iso_reindex_reindex (prefixTransportValue h Δ l) (hQ.trans hq.symm) hy hq rfl).symm.trans
          (congrArg (fun A => TangentIsometry.reindex A hq rfl) ht)
      rw [hS, hT]
      exact (pointPair_change (prefixTransportValue g γ i) (prefixTransportValue h δ j) I hp hq rfl rfl).symm

private theorem snoc_partner {p : M} {q : N} (I : TangentIsometry g h p q)
    (γ : Broken (leviCivitaConnection g))
    (y : Fin (γ.pieces + 1) → N)
    (e : ∀ i : Fin γ.pieces, Segment (leviCivitaConnection h)
      (γ.node i.castSucc) (γ.node i.succ))
    (hs' : ∀ i, ((e i).phase (e i).left).1 = y i.castSucc)
    (ht' : ∀ i, ((e i).phase (e i).right).1 = y i.succ)
    {b : ℝ}
    (d : Segment (leviCivitaConnection g) (γ.node (Fin.last γ.pieces)) b)
    (f : Segment (leviCivitaConnection h) (γ.node (Fin.last γ.pieces)) b)
    (hs : (d.phase d.left).1 = γ.point (Fin.last γ.pieces))
    (ht : (f.phase f.left).1 = y (Fin.last γ.pieces))
    (H : IsGeodesicPartner I γ (onMesh γ y e hs' ht')) :
    mapsPhase (transportedIsometryValue I γ (onMesh γ y e hs' ht')
        H.source_start H.target_start (Fin.last γ.pieces) (Fin.last γ.pieces))
      (d.phase d.left) (f.phase f.left) hs ht →
    IsGeodesicPartner I (snocBroken γ d hs) (snocBroken (onMesh γ y e hs' ht') f ht) := by
  let δ := onMesh γ y e hs' ht'
  let Γ := snocBroken γ d hs
  let Δ := snocBroken δ f ht
  intro hmatch
  have hx := snoc_point_cast γ d hs
  have hy := snoc_point_cast δ f ht
  have hP : Γ.point 0 = p := (hx 0).trans H.source_start
  have hQ : Δ.point 0 = q := (hy 0).trans H.target_start
  have hbreak (i : Fin (γ.pieces+1)) :
      TangentIsometry.reindex (transportedIsometryValue I Γ Δ hP hQ i.castSucc i.castSucc)
        (hx i) (hy i) =
          transportedIsometryValue I γ δ H.source_start H.target_start i i :=
    transported_change I γ Γ δ Δ H.source_start H.target_start hP hQ i i _ _
      (hx i) (hy i) (snoc_prefix g γ d hs i) (snoc_prefix h δ f ht i)
  refine ⟨hP, hQ, rfl, fun _ => rfl, fun i => ?_⟩
  change mapsPhase (transportedIsometryValue I Γ Δ hP hQ i.castSucc i.castSucc)
    ((Γ.segment i).phase (Γ.segment i).left) ((Δ.segment i).phase (Δ.segment i).left)
    (Γ.starts i) (Δ.starts i)
  induction i using Fin.lastCases with
  | last =>
    exact (mapsPhase_congr _ _ _ _ (hbreak (Fin.last γ.pieces)) _ _ _ _
      (snoc_phase_last γ d hs) (snoc_phase_last δ f ht)
      _ _ hs ht).mpr hmatch
  | cast j =>
    exact (mapsPhase_congr _ _ _ _ (hbreak j.castSucc) _ _ _ _
      (snoc_phase_old γ d hs j) (snoc_phase_old δ f ht j)
      _ _ (γ.starts j) (δ.starts j)).mpr (H.velocities j)


private theorem conjugation_comp {p x z : M} {q y w : N}
    (P : TangentIsometry g g p x) (Q : TangentIsometry h h q y)
    (U : TangentIsometry g g x z) (V : TangentIsometry h h y w)
    (I : TangentIsometry g h p q) :
    TangentIsometry.trans (TangentIsometry.trans
      (TangentIsometry.symm (TangentIsometry.trans P U)) I) (TangentIsometry.trans Q V) =
    TangentIsometry.trans (TangentIsometry.trans (TangentIsometry.symm U)
      (TangentIsometry.trans (TangentIsometry.trans (TangentIsometry.symm P) I) Q)) V := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro X
  rfl

private theorem conjugation_reindex {p p' x x' : M} {q q' y y' : N}
    (P : TangentIsometry g g p x) (Q : TangentIsometry h h q y)
    (I : TangentIsometry g h p q)
    (hp : p = p') (hq : q = q') (hx : x = x') (hy : y = y') :
    TangentIsometry.reindex (TangentIsometry.trans
      (TangentIsometry.trans (TangentIsometry.symm P) I) Q) hx hy =
    TangentIsometry.trans (TangentIsometry.trans
      (TangentIsometry.symm (TangentIsometry.reindex P hp hx))
      (TangentIsometry.reindex I hp hq)) (TangentIsometry.reindex Q hq hy) := by
  subst p' q' x' y'
  rfl

private theorem attainable_reindex {p x x' : M} {q y y' : N} {I : TangentIsometry g h p q}
    (A : TangentIsometry g h x y) (hx : x = x') (hy : y = y') :
    IsAttainablePair I x y A → IsAttainablePair I x' y' (TangentIsometry.reindex A hx hy) := by
  subst x' y'
  exact id

private theorem attainable_snoc {p : M} {q : N} (I : TangentIsometry g h p q)
    (γ : Broken (leviCivitaConnection g))
    (y : Fin (γ.pieces + 1) → N)
    (e : ∀ i : Fin γ.pieces, Segment (leviCivitaConnection h)
      (γ.node i.castSucc) (γ.node i.succ))
    (hs' : ∀ i, ((e i).phase (e i).left).1 = y i.castSucc)
    (ht' : ∀ i, ((e i).phase (e i).right).1 = y i.succ)
    {b : ℝ}
    (d : Segment (leviCivitaConnection g) (γ.node (Fin.last γ.pieces)) b)
    (f : Segment (leviCivitaConnection h) (γ.node (Fin.last γ.pieces)) b)
    (hs : (d.phase d.left).1 = γ.point (Fin.last γ.pieces))
    (ht : (f.phase f.left).1 = y (Fin.last γ.pieces))
    (H : IsGeodesicPartner I γ (onMesh γ y e hs' ht')) :
    let j := Fin.last γ.pieces
    let A := transportedIsometryValue I γ (onMesh γ y e hs' ht') H.source_start H.target_start j j
    let B := TangentIsometry.reindex A hs.symm ht.symm
    B.val (d.phase d.left).2 = (f.phase f.left).2 →
    IsAttainablePair I (d.phase d.right).1 (f.phase f.right).1
      (advanceValue d f d.left d.right B) := by
  let δ := onMesh γ y e hs' ht'
  let j := Fin.last γ.pieces
  let A := transportedIsometryValue I γ δ H.source_start H.target_start j j
  dsimp only
  intro hv
  change (TangentIsometry.reindex A hs.symm ht.symm).val _ = _ at hv
  have hm : mapsPhase A (d.phase d.left) (f.phase f.left) hs ht :=
    (phase_match A hs.symm ht.symm (fiberCast hs (d.phase d.left).2)
      (fiberCast ht (f.phase f.left).2)).mp (by
        rw [fiberCast_chain, fiberCast_identity, fiberCast_chain, fiberCast_identity]
        exact hv)
  let Γ := snocBroken γ d hs
  let Δ := snocBroken δ f ht
  have H' := snoc_partner I γ y e hs' ht' d f hs ht H hm
  let hx := snocNode_last γ.point (d.phase d.right).1
  let hy := snocNode_last δ.point (f.phase f.right).1
  refine ⟨Γ, Δ, H', hx, hy, ?_⟩
  let P := prefixTransportValue g γ j
  let Q := prefixTransportValue h δ j
  let D := segmentTransportValue g d d.left d.right
  let E := segmentTransportValue h f f.left f.right
  let I₀ := TangentIsometry.reindex I H.source_start.symm H.target_start.symm
  calc
    _ = TangentIsometry.trans (TangentIsometry.trans
        (TangentIsometry.symm (TangentIsometry.trans P (TangentIsometry.reindex D hs rfl))) I₀)
        (TangentIsometry.trans Q (TangentIsometry.reindex E ht rfl)) := by
      have hconj := conjugation_reindex
        (prefixTransportValue g Γ (Fin.last Γ.pieces))
        (prefixTransportValue h Δ (Fin.last Δ.pieces))
        (TangentIsometry.reindex I H'.source_start.symm H'.target_start.symm)
        (snoc_point_cast γ d hs 0) (snoc_point_cast δ f ht 0) hx hy
      rw [snoc_terminal, snoc_terminal, iso_reindex_reindex] at hconj
      exact hconj
    _ = _ := by
      have hh := conjugation_reindex D E (TangentIsometry.reindex A hs.symm ht.symm)
        hs ht rfl rfl
      rw [iso_reindex_reindex] at hh
      exact (conjugation_comp P Q _ _ I₀).trans hh.symm


private theorem translated_prefix (g : RiemannianMetric S) {a b : ℝ}
    (γ : Segment (leviCivitaConnection g) a b) (t : Icc a b) (ha : a < t.val) (L : ℝ) :
    ∃ (d : Segment (leviCivitaConnection g) L (L+(t.val-a)))
      (hs : d.phase d.left = γ.phase γ.left)
      (ht : d.phase d.right = γ.phase t),
    TangentIsometry.reindex (segmentTransportValue g d d.left d.right)
      (congrArg Sigma.fst hs) (congrArg Sigma.fst ht) = segmentTransportValue g γ γ.left t := by
  obtain ⟨J, z, hz, hg, he⟩ := γ.extends_geodesic
  let φ := fun r : ℝ => r + (a-L)
  let K := affineInterval J 1 (a-L) one_ne_zero
  let B := L+(t.val-a)
  have hm : MapsTo φ (Icc L B) (Icc a b) := by
    intro r hr
    exact ⟨by dsimp [φ]; linarith [hr.1], by
      have hh := hr.2
      dsimp [φ, B] at *
      linarith [t.property.2]⟩
  have hk : Icc L B ⊆ K.carrier := by
    intro r hr
    change 1*r + (a-L) ∈ J.carrier
    rw [one_mul]
    exact hz (hm hr)
  let d := restrictSegmentValue (leviCivitaConnection g) K (affineCurve S z 1 (a-L))
    (geodesic_affine _ 1 (a-L) hg) (show L < B by dsimp [B]; linarith) hk
  have phase (s : Icc L B) : d.phase s = γ.phase ⟨φ s, hm s.property⟩ := by
    change affineCurve S z 1 (a-L) s = _
    have E (r : ℝ) : affineCurve S z 1 (a-L) r = z (φ r) := by
      simp only [affineCurve, one_mul, one_smul, Sigma.eta, φ]
    rw [E]
    exact he ⟨φ s, hm s.property⟩
  have hl : (⟨φ d.left, hm d.left.property⟩ : Icc a b) = γ.left :=
    Subtype.ext (by change L+(a-L)=a; ring)
  have hr : (⟨φ d.right, hm d.right.property⟩ : Icc a b) = t :=
    Subtype.ext (by change B+(a-L)=t.val; dsimp [B]; ring)
  have hleft := (phase d.left).trans (congrArg γ.phase hl)
  have hright := (phase d.right).trans (congrArg γ.phase hr)
  refine ⟨d, hleft, hright, ?_⟩
  have H := segment_transport_reparam g γ d φ hm (fun s => congrArg Sigma.fst (phase s))
    (Differentiable.add differentiable_id (differentiable_const _))
    (Or.inl (fun x y hh => show x+(a-L) ≤ y+(a-L) by linarith)) d.left d.right
  have eqh {s s' r r' : Icc a b} (es : s = s') (er : r = r') :
      TangentIsometry.reindex (segmentTransportValue g γ s r)
        (congrArg (fun v => (γ.phase v).1) es) (congrArg (fun v => (γ.phase v).1) er) =
      segmentTransportValue g γ s' r' := by
    subst s' r'
    rfl
  exact (iso_reindex_reindex _ _ _ _ _).symm.trans
    ((congrArg (fun P => TangentIsometry.reindex P
        (congrArg (fun v => (γ.phase v).1) hl) (congrArg (fun v => (γ.phase v).1) hr)) H).trans
      (eqh hl hr))

private theorem attainable_advance_from_witness {p : M} {q : N}
    (I : TangentIsometry g h p q)
    (γ₀ : Broken (leviCivitaConnection g)) (δ₀ : Broken (leviCivitaConnection h))
    (H : IsGeodesicPartner I γ₀ δ₀) {a b : ℝ}
    (γ : Segment (leviCivitaConnection g) a b) (δ : Segment (leviCivitaConnection h) a b)
    (hs : (γ.phase γ.left).1 = γ₀.point (Fin.last γ₀.pieces))
    (ht : (δ.phase δ.left).1 = δ₀.point (Fin.last δ₀.pieces)) :
    let A := transportedIsometryValue I γ₀ δ₀ H.source_start H.target_start
      (Fin.last γ₀.pieces) (Fin.last δ₀.pieces)
    let B := TangentIsometry.reindex A hs.symm ht.symm
    B.val (γ.phase γ.left).2 = (δ.phase δ.left).2 →
    ∀ t : Icc a b, IsAttainablePair I (γ.phase t).1 (δ.phase t).1
      (advanceValue γ δ γ.left t B) := by
  obtain ⟨y, e, hs', ht', rfl⟩ := partner_onMesh I γ₀ δ₀ H
  let δ₀ := onMesh γ₀ y e hs' ht'
  let j := Fin.last γ₀.pieces
  let A := transportedIsometryValue I γ₀ δ₀ H.source_start H.target_start j j
  let B := TangentIsometry.reindex A hs.symm ht.symm
  dsimp only
  intro hv t
  rcases eq_or_lt_of_le t.property.1 with ha | ha
  · have heq : t = γ.left := Subtype.ext ha.symm
    subst t
    change IsAttainablePair I (γ.phase γ.left).1 (δ.phase δ.left).1
      (advanceValue γ δ γ.left γ.left B)
    rw [advance_refl g h γ δ γ.left B]
    exact ⟨γ₀, δ₀, H, hs.symm, ht.symm, rfl⟩
  let L := γ₀.node j
  obtain ⟨d, hd, hd', hdP⟩ := translated_prefix g γ t ha L
  obtain ⟨f, hf, hf', hfP⟩ := translated_prefix h δ t ha L
  let hd₁ := congrArg Sigma.fst hd
  let hf₁ := congrArg Sigma.fst hf
  let hd₂ := congrArg Sigma.fst hd'
  let hf₂ := congrArg Sigma.fst hf'
  let dS := hd₁.trans hs
  let fS := hf₁.trans ht
  let C := TangentIsometry.reindex A dS.symm fS.symm
  have hc : C.val (d.phase d.left).2 = (f.phase f.left).2 := by
    apply (phase_match C hd₁ hf₁ (d.phase d.left).2 (f.phase f.left).2).mp
    rw [phase_fiberCast hd, phase_fiberCast hf, iso_reindex_reindex]
    exact hv
  have he := attainable_snoc I γ₀ y e hs' ht' d f dS fS H hc
  have he' := attainable_reindex (advanceValue d f d.left d.right C) hd₂ hf₂ he
  have hh := conjugation_reindex (segmentTransportValue g d d.left d.right)
    (segmentTransportValue h f f.left f.right) C hd₁ hf₁ hd₂ hf₂
  rw [hdP, hfP, iso_reindex_reindex] at hh
  exact (congrArg (fun X => IsAttainablePair I (γ.phase t).1 (δ.phase t).1 X) hh).mp he'

theorem attainable_advance : AttainableAdvanceStatement.{u,v} := by
  intro n m M N _ _ S T g h p x q y I A hA a b γ δ hx hy B hv t
  obtain ⟨γ₀, δ₀, H, hX, hY, rfl⟩ := hA
  have hb := attainable_advance_from_witness I γ₀ δ₀ H γ δ (hx.trans hX.symm) (hy.trans hY.symm)
  dsimp only [B] at hv ⊢
  simp only [iso_reindex_reindex] at hv ⊢
  exact hb hv t


abbrev advanceIsometry := @advanceValue
abbrev GeodesicSegment.subsegment := @restrictValue

theorem advance_restrict : AdvanceRestrictStatement.{u,v} := by
  intro n m M N _ _ S T g h a b c d γ δ hcd hs s t A
  unfold advanceValue
  rw [segmentTransport_restrict g γ hcd hs s t, segmentTransport_restrict h δ hcd hs s t]

private theorem reindex_time {a b : ℝ} (g : RiemannianMetric S)
    (τ : Segment (leviCivitaConnection g) a b) {s s' t t' : Icc a b}
    (hs : s = s') (ht : t = t') :
    TangentIsometry.reindex (segmentTransportValue g τ s t)
      (congrArg (fun z => (τ.phase z).1) hs) (congrArg (fun z => (τ.phase z).1) ht) =
      segmentTransportValue g τ s' t' := by
  subst s' t'
  rfl

theorem advance_reverse : AdvanceReverseStatement.{u,v} := by
  intro n m M N _ _ S T g h a b γ δ A ha
  obtain ⟨ρ, hg, hvg, hgP⟩ := segmentTransport_reverse g γ
  obtain ⟨σ, hh, hvh, hhP⟩ := segmentTransport_reverse h δ
  have eg (s : Icc a b) : ρ.phase s =
      ⟨(γ.phase (reverseTime s)).1, -(γ.phase (reverseTime s)).2⟩ :=
    Sigma.ext (hg s) (hvg s)
  have eh (s : Icc a b) : σ.phase s =
      ⟨(δ.phase (reverseTime s)).1, -(δ.phase (reverseTime s)).2⟩ :=
    Sigma.ext (hh s) (hvh s)
  have rl : reverseTime ρ.left = γ.right := Subtype.ext (by change a+b-a=b; ring)
  have rr : reverseTime ρ.right = γ.left := Subtype.ext (by change a+b-b=a; ring)
  have hg₀ : (ρ.phase ρ.left).1 = (γ.phase γ.right).1 :=
    (hg ρ.left).trans (congrArg (fun s => (γ.phase s).1) rl)
  have hh₀ : (σ.phase σ.left).1 = (δ.phase δ.right).1 :=
    (hh σ.left).trans (congrArg (fun s => (δ.phase s).1) rl)
  have hg₁ : (ρ.phase ρ.right).1 = (γ.phase γ.left).1 :=
    (hg ρ.right).trans (congrArg (fun s => (γ.phase s).1) rr)
  have hh₁ : (σ.phase σ.right).1 = (δ.phase δ.left).1 :=
    (hh σ.right).trans (congrArg (fun s => (δ.phase s).1) rr)
  let C := advanceValue γ δ γ.left γ.right A
  let B := TangentIsometry.reindex C hg₀.symm hh₀.symm
  refine ⟨ρ, σ, eg, eh, hg₀, hh₀, hg₁, hh₁, ?_, ?_⟩
  · change B.val (ρ.phase ρ.left).2 = (σ.phase σ.left).2
    have hgV : fiberCast hg₀ (ρ.phase ρ.left).2 = -(γ.phase γ.right).2 := by
      exact phase_fiberCast ((eg ρ.left).trans
        (congrArg (fun s => (⟨(γ.phase s).1, -(γ.phase s).2⟩ : Phase S)) rl))
    have hhV : fiberCast hh₀ (σ.phase σ.left).2 = -(δ.phase δ.right).2 := by
      exact phase_fiberCast ((eh σ.left).trans
        (congrArg (fun s => (⟨(δ.phase s).1, -(δ.phase s).2⟩ : Phase T)) rl))
    apply (phase_match B hg₀ hh₀ (ρ.phase ρ.left).2 (σ.phase σ.left).2).mp
    rw [hgV, hhV]
    change (TangentIsometry.reindex (TangentIsometry.reindex C hg₀.symm hh₀.symm)
      hg₀ hh₀).val _ = _
    rw [iso_reindex_reindex]
    change C.val (-(γ.phase γ.right).2) = _
    exact (map_neg C.val _).trans
      (congrArg Neg.neg (advance_velocity g h γ δ γ.left γ.right A ha))
  · change TangentIsometry.reindex (advanceValue ρ σ ρ.left ρ.right B) hg₁ hh₁ = A
    have hgR : TangentIsometry.reindex (segmentTransportValue g ρ ρ.left ρ.right) hg₀ hg₁ =
        segmentTransportValue g γ γ.right γ.left :=
      (iso_reindex_reindex _ _ _ _ _).symm.trans
        ((congrArg (fun P => TangentIsometry.reindex P
            (congrArg (fun z => (γ.phase z).1) rl) (congrArg (fun z => (γ.phase z).1) rr))
          (hgP ρ.left ρ.right)).trans (reindex_time g γ rl rr))
    have hhR : TangentIsometry.reindex (segmentTransportValue h σ σ.left σ.right) hh₀ hh₁ =
        segmentTransportValue h δ δ.right δ.left :=
      (iso_reindex_reindex _ _ _ _ _).symm.trans
        ((congrArg (fun P => TangentIsometry.reindex P
            (congrArg (fun z => (δ.phase z).1) rl) (congrArg (fun z => (δ.phase z).1) rr))
          (hhP σ.left σ.right)).trans (reindex_time h δ rl rr))
    have H := conjugation_reindex (segmentTransportValue g ρ ρ.left ρ.right)
      (segmentTransportValue h σ σ.left σ.right) B hg₀ hh₀ hg₁ hh₁
    rw [hgR, hhR] at H
    change _ = TangentIsometry.trans (TangentIsometry.trans
      (TangentIsometry.symm (segmentTransportValue g γ γ.right γ.left))
      (TangentIsometry.reindex (TangentIsometry.reindex C hg₀.symm hh₀.symm) hg₀ hh₀))
      (segmentTransportValue h δ δ.right δ.left) at H
    rw [iso_reindex_reindex] at H
    exact H.trans ((advance_comp g h γ δ γ.left γ.right γ.left A).trans
      (advance_refl g h γ δ γ.left A))

theorem attainable_curvatureAlong : AttainableCurvatureAlongStatement.{u,v} := by
  intro n m M N _ _ S T g h p x q y I A hc hA a b γ δ hx hy B hv t X Y Z
  exact hc _ _ _ (attainable_advance g h I A hA γ δ hx hy hv t) X Y Z


theorem partner_attainableAtBreak : PartnerAttainableAtBreakStatement.{u,v} := by
  intro n m M N _ _ S T g h p q I γ δ H i
  obtain ⟨y, e, hs, ht, rfl⟩ := partner_onMesh I γ δ H
  let δ := onMesh γ y e hs ht
  let A (j : Fin (γ.pieces+1)) := transportedIsometryValue I γ δ H.source_start H.target_start j j
  change IsAttainablePair I (γ.point i) (δ.point i) (A i)
  refine Fin.induction ?_ (fun j hj => ?_) i
  · have reflConj {x : M} {z : N} (C : TangentIsometry g h x z) :
        TangentIsometry.trans (TangentIsometry.trans
          (TangentIsometry.symm (TangentIsometry.refl g x)) C) (TangentIsometry.refl h z) = C := by
        apply Subtype.ext
        apply LinearEquiv.ext
        intro X
        rfl
    have h0 : A 0 = TangentIsometry.reindex I H.source_start.symm H.target_start.symm :=
      reflConj _
    rw [h0]
    exact attainable_reindex I H.source_start.symm H.target_start.symm (attainable_initial I)
  · let d := γ.segment j
    let f := e j
    let hs₀ := γ.starts j
    let ht₀ := δ.starts j
    let hs₁ := γ.finishes j
    let ht₁ := δ.finishes j
    let B := TangentIsometry.reindex (A j.castSucc) hs₀.symm ht₀.symm
    have hv₀ : mapsPhase (A j.castSucc) (d.phase d.left) (f.phase f.left) hs₀ ht₀ :=
      H.velocities j
    have hv : B.val (d.phase d.left).2 = (f.phase f.left).2 := by
      apply (phase_match B hs₀ ht₀ (d.phase d.left).2 (f.phase f.left).2).mp
      change (TangentIsometry.reindex (TangentIsometry.reindex (A j.castSucc)
        hs₀.symm ht₀.symm) hs₀ ht₀).val _ = _
      rw [iso_reindex_reindex]
      exact hv₀
    have hAtt := attainable_advance g h I (A j.castSucc) hj d f hs₀ ht₀ hv d.right
    have Hrew := conjugation_reindex (segmentTransportValue g d d.left d.right)
      (segmentTransportValue h f f.left f.right) B hs₀ ht₀ hs₁ ht₁
    change _ = TangentIsometry.trans (TangentIsometry.trans
      (TangentIsometry.symm (edgeTransport g γ j))
      (TangentIsometry.reindex (TangentIsometry.reindex (A j.castSucc) hs₀.symm ht₀.symm) hs₀ ht₀))
      (edgeTransport h δ j) at Hrew
    rw [iso_reindex_reindex] at Hrew
    have hrel : TangentIsometry.reindex (advanceValue d f d.left d.right B) hs₁ ht₁ = A j.succ :=
      Hrew.trans (conjugation_comp (prefixTransportValue g γ j.castSucc)
        (prefixTransportValue h δ j.castSucc) (edgeTransport g γ j) (edgeTransport h δ j)
        (TangentIsometry.reindex I H.source_start.symm H.target_start.symm)).symm
    rw [← hrel]
    exact attainable_reindex _ hs₁ ht₁ hAtt


theorem advance_subdivide : SubdivideAdvanceStatement.{u,v} := by
  intro n m M N _ _ S T g h a b c γ δ hac hcb A hv
  let γ₁ := restrictValue γ hac (Icc_subset_Icc le_rfl hcb.le)
  let δ₁ := restrictValue δ hac (Icc_subset_Icc le_rfl hcb.le)
  let γ₂ := restrictValue γ hcb (Icc_subset_Icc hac.le le_rfl)
  let δ₂ := restrictValue δ hcb (Icc_subset_Icc hac.le le_rfl)
  let r : Icc a b := ⟨c, hac.le, hcb.le⟩
  let B := advanceValue γ₁ δ₁ γ₁.left γ₁.right A
  have hB : B = advanceValue γ δ γ.left r A :=
    advance_restrict g h γ δ hac (Icc_subset_Icc le_rfl hcb.le) γ₁.left γ₁.right A
  change B.val (γ.phase r).2 = (δ.phase r).2 ∧
    advanceValue γ₂ δ₂ γ₂.left γ₂.right B = advanceValue γ δ γ.left γ.right A
  constructor
  · rw [hB]
    exact advance_velocity g h γ δ γ.left r A hv
  · calc
      _ = advanceValue γ δ r γ.right B :=
        advance_restrict g h γ δ hcb (Icc_subset_Icc hac.le le_rfl) γ₂.left γ₂.right B
      _ = _ := hB ▸ advance_comp g h γ δ γ.left r γ.right A

theorem attainable_extend : AttainableExtendStatement.{u,v} := by
  intro n m M N _ _ S T _ g h hc p x q y I A hA a b γ hx
  let U := TangentIsometry.reindex A hx.symm rfl
  let w : Phase T := ⟨y, U.val (γ.phase γ.left).2⟩
  obtain ⟨δ, hδ, _⟩ := partnerSegment_existsUnique h hc γ.ordered w
  let hy := congrArg Sigma.fst hδ
  let B := TangentIsometry.reindex A hx.symm hy.symm
  have hv : B.val (γ.phase γ.left).2 = (δ.phase δ.left).2 := by
    apply (phase_match B rfl hy (γ.phase γ.left).2 (δ.phase δ.left).2).mp
    change (TangentIsometry.reindex (TangentIsometry.reindex A hx.symm hy.symm) rfl hy).val _ = _
    rw [iso_reindex_reindex]
    exact (phase_fiberCast hδ).symm
  exact ⟨δ, hy, hv, attainable_advance g h I A hA γ δ hx hy hv⟩

end Geo0702
