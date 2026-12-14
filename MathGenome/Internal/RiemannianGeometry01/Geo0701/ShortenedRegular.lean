import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShortenedRegular
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.JacobiSegments
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Geo0701.GeodesicSegments

import MathGenome.Internal.RiemannianGeometry01.Geo0701.JacobiSegments
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.ShortenedRegular

open Set
open scoped ENNReal
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CurveData P202.ConnectionData P202.CurveConnectionData
  P202.LeviCivitaData P202.GeodesicData P202.CurvatureData P202.ExponentialData
  P202.CompletenessData P202.CompleteExponentialData P202.CutTimeData
  P202.MinimizingIndexData P202.SecondVariationData P202.JacobiData
  P202.ExponentialJacobiData P202.NoInteriorConjugateData
open P202.Geometry
open CompleteExponentialMinimizers (lengthDistance_le_length lengthDistance_comm
  lengthDistance_triangle geodesicRepresentative radial_segment shifted_unit_segment minimizing_two_geodesics_phase_match)
open _root_.D13Unified (OpenTimeInterval)

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem distance_le_geodesic_duration [ConnectedSpace M]
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (I : OpenTimeInterval) (q : ℝ → Phase S) (hq : IsGeodesicOn S C I.carrier q)
    {a b : ℝ} (hab : a < b) (hdom : Icc a b ⊆ I.carrier)
    (hunit : tangentNorm g (q a).1 (q a).2 = 1) :
    lengthDistance g (q a).1 (q b).1 ≤ b - a := by
  let c := geodesicRepresentative C I q hq hab.le hdom
  have hlen : length g c = b - a := by
    change (∫ s in a..b, speed g c s) = _
    rw [GeodesicCriticalityCorners.geodesic_piece_length_of_eqOn g C hC I q hq
      hab hdom c (fun _ _ => rfl), hunit, one_mul]
  have hle := lengthDistance_le_length g c
  rw [hlen] at hle
  exact hle

/-- Time reversal of the Jacobi equation, with the reversed velocity and the
negative of the transported derivative field. -/
private theorem conjugate_reverse
    (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
    (I : OpenTimeInterval) (q : ℝ → Phase S) {L : ℝ}
    (h0 : 0 ∈ I.carrier) (hL : L ∈ I.carrier)
    (h : ConjugateAlong S C R I q ⟨0,h0⟩ ⟨L,hL⟩) :
    let I' := GeodesicIVP.affineInterval I (-1) L (by norm_num)
    ConjugateAlong S C R I' (affineCurve S q (-1) L)
      ⟨0, by simpa [I', GeodesicIVP.affineInterval, affineDomain] using hL⟩
      ⟨L, by simpa [I', GeodesicIVP.affineInterval, affineDomain] using h0⟩ := by
  rintro I'
  let φ (s : ℝ) := (-1 : ℝ) * s + L
  have hφφ (s : ℝ) : φ (φ s) = s := by dsimp [φ]; ring
  have hφ0 : φ 0 = L := by simp [φ]
  have hφL : φ L = 0 := by simp [φ]
  obtain ⟨J, ⟨⟨K, ⟨D,hD⟩, hKJ⟩, hJ0, hJL⟩, hne⟩ := h
  let Kr (s : ℝ) : TangentSpace S ((affineCurve S q (-1) L s).1) := K (φ s)
  let mapBack (s : I'.carrier) : I.carrier := ⟨φ s.val, s.property⟩
  let Jr : RestrictedField S I' (affineCurve S q (-1) L) := fun s => J (mapBack s)
  have hKr : IsJacobiField C R I'.carrier (affineCurve S q (-1) L) Kr := by
    refine ⟨fun s => -D (φ s), ?_⟩
    intro s hs
    have hφ : HasDerivAt φ (-1) s := by
      simpa only [φ, mul_one, id_eq] using
        (((hasDerivAt_id s).const_mul (-1 : ℝ)).add_const L)
    have ⟨hd, hdd⟩ := hD (φ s) hs
    constructor
    · change HasCovariantDerivativeAt C ((fun s => (q s).1) ∘ φ)
        (fun s => K (φ s)) s (-D (φ s))
      simpa only [neg_one_smul] using CurveCovariantDerivative.ordinary_reparam C hd hφ
    · have hdd' := CurveCovariantDerivative.derivative_const_smul C
        (CurveCovariantDerivative.ordinary_reparam C hdd hφ) (-1)
      let X := (q (φ s)).2
      let A := R.val (q (φ s)).1 (K (φ s))
      have hcurv : A ((-1 : ℝ) • X) ((-1 : ℝ) • X) = A X X := by
        simp only [map_smul, LinearMap.smul_apply, smul_smul, neg_mul_neg, one_mul, one_smul]
      change HasCovariantDerivativeWithinAt C ((fun s => (q s).1) ∘ φ)
        (fun s => -D (φ s)) univ s (-(A ((-1 : ℝ) • X) ((-1 : ℝ) • X)))
      rw [hcurv]
      have hdd'' : HasCovariantDerivativeWithinAt C ((fun s => (q s).1) ∘ φ)
          (fun s => (-1 : ℝ) • D (φ s)) univ s
          ((-1 : ℝ) • ((-1 : ℝ) • (-(A X X)))) := hdd'
      rw [smul_smul, neg_mul_neg, one_mul, one_smul] at hdd''
      have hneg : (fun x => (-1 : ℝ) • D (φ x)) = (fun x => -D (φ x)) :=
        funext fun x => neg_one_smul ℝ (D (φ x))
      rw [hneg] at hdd''
      exact hdd''
  refine ⟨Jr, ⟨⟨Kr,hKr,fun s => hKJ (mapBack s)⟩, ?_, ?_⟩, ?_⟩
  · change J ⟨φ 0, _⟩ = 0
    generalize_proofs hp
    revert hp
    rw [hφ0]
    exact fun _ => hJL
  · change J ⟨φ L, _⟩ = 0
    generalize_proofs hp
    revert hp
    rw [hφL]
    exact fun _ => hJ0
  · intro hz
    apply hne
    funext s
    have hs : φ s.val ∈ I'.carrier := by
      change φ (φ s.val) ∈ I.carrier
      rw [hφφ]
      exact s.property
    have hmap : mapBack ⟨φ s.val, hs⟩ = s := Subtype.ext (hφφ s.val)
    have he := congrFun hz ⟨φ s.val, hs⟩
    change J (mapBack ⟨φ s.val, hs⟩) = 0 at he
    rw [hmap] at he
    exact he

theorem shortened_regular_conditional
    (conjugate_iff : Specs.Geo0701.JacobiSegments.conjugateIffType.{u}) :
    Specs.Geo0701.ShortenedRegular.shortened_regularType.{u} := by
  intro n M _ _ S g hc C hC R hR F hF ε t hε hεt γ hγ hmin hunit
  have ht : 0 < t := hε.trans hεt
  obtain ⟨I,q,hdom,hq,htrace⟩ := (Geo0701.GeodesicSegments.affine_iff_extension C γ ht).mp hγ
  have he0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl,ht.le⟩
  have heε : ε ∈ Icc 0 t := ⟨hε.le,hεt.le⟩
  have het : t ∈ Icc 0 t := ⟨ht.le,le_rfl⟩
  have hpos (s : ℝ) (hs : s ∈ Icc 0 t) : (q s).1 = γ s :=
    congrArg Sigma.fst (htrace hs)
  have hu (s : ℝ) (hs : s ∈ Icc 0 t) : tangentNorm g (q s).1 (q s).2 = 1 := by
    exact (congrArg (fun z : Phase S => tangentNorm g z.1 z.2) (htrace hs)).trans (hunit s hs)
  have hfull (p : M) : FullExponentialAt F p :=
    HopfRinow.full_exponential_of_geodesicallyComplete C
      ((HopfRinow.hopf_rinow S g C hC).1.mp hc) F hF p
  have hlen : length g γ = t := by
    change (∫ s in 0..t, speed g γ s) = t
    rw [GeodesicCriticalityCorners.geodesic_piece_length_of_eqOn g C hC I q hq ht hdom γ
      (fun s hs => (hpos s hs).symm), hu 0 he0, one_mul, sub_zero]
  have hd : lengthDistance g (q 0).1 (q t).1 = t := by
    rw [hpos 0 he0, hpos t het]
    apply le_antisymm
    · simpa only [hlen] using lengthDistance_le_length g γ
    · obtain ⟨w,hw⟩ := CutCriterion.minimizing_initial_vector_exists g C hC hc F hF (γ 0) (γ t)
      obtain ⟨c,hc0,hc1,_,_,_,hcL⟩ :=
        radial_segment g C hC F hF (γ 0) (hfull (γ 0)) w
      simpa only [hlen,hcL,hw.2] using hmin c hc0 (hc1.trans hw.1)
  have hn : 0 < n := by
    by_contra! hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    have heq : (q t).1 ∈ connectedComponent (q 0).1 := by simp
    rw [LengthDistance.zero_dimension S (q 0).1] at heq
    change (q t).1 = (q 0).1 at heq
    rw [heq, CompleteExponentialMinimizers.lengthDistance_self] at hd
    exact ht.ne hd
  let L := t - ε
  have hL : 0 < L := sub_pos.mpr hεt
  have htL : ε + L = t := by dsimp [L]; ring
  -- Both subsegments realize distance because their lengths sum to the total distance.
  have hd₁le := distance_le_geodesic_duration g C hC I q hq hε
    (fun _ hs => hdom ⟨hs.1,hs.2.trans hεt.le⟩) (hu 0 he0)
  have hd₂le := distance_le_geodesic_duration g C hC I q hq hεt
    (fun _ hs => hdom ⟨hε.le.trans hs.1,hs.2⟩) (hu ε heε)
  have htri := lengthDistance_triangle g (q 0).1 (q ε).1 (q t).1
  have hd₁ : lengthDistance g (q 0).1 (q ε).1 = ε := by dsimp [L] at *; linarith
  have hd₂ : lengthDistance g (q ε).1 (q t).1 = L := by dsimp [L] at *; linarith
  let v : UnitDirection g (q ε).1 := ⟨(q ε).2, hu ε heε⟩
  let w : UnitDirection g (q t).1 := ⟨-(q t).2, by rw [SmoothMetrics.tangentNorm_neg, hu t het]⟩
  let If := F.interval ⟨(q ε).1,v.val⟩
  let Ir := F.interval ⟨(q t).1,w.val⟩
  let f := F.curve ⟨(q ε).1,v.val⟩
  let r := F.curve ⟨(q t).1,w.val⟩
  let Jf := GeodesicIVP.affineInterval I 1 ε one_ne_zero
  let Jr := GeodesicIVP.affineInterval I (-1) t (by norm_num)
  have hfdom : Icc 0 L ⊆ Jf.carrier := by
    intro s hs
    change 1*s + ε ∈ I.carrier
    apply hdom
    simp only [one_mul]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hrdom : Icc 0 t ⊆ Jr.carrier := by
    intro s hs
    change (-1)*s + t ∈ I.carrier
    exact hdom ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hf0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl,hL.le⟩
  have hfL : L ∈ Icc 0 L := ⟨hL.le,le_rfl⟩
  have hfinit : affineCurve S q 1 ε 0 = ⟨(q ε).1,v.val⟩ := by simp [affineCurve,v]
  have hrinit : affineCurve S q (-1) t 0 = ⟨(q t).1,w.val⟩ := by
    change (⟨(q ((-1 : ℝ) * 0 + t)).1, (-1 : ℝ) • (q ((-1 : ℝ) * 0 + t)).2⟩ : Phase S) =
      ⟨(q t).1, -(q t).2⟩
    rw [show (-1 : ℝ) * 0 + t = t by ring]
    exact congrArg (fun z : TangentSpace S (q t).1 => (⟨(q t).1, z⟩ : Phase S))
      (neg_one_smul ℝ (q t).2)
  obtain ⟨hfsub,hfmatch⟩ := (hF ⟨(q ε).1,v.val⟩).2.2.2 Jf _
    (hfdom hf0) hfinit (GeodesicIVP.geodesic_affine C 1 ε hq)
  obtain ⟨hrsub,hrmatch⟩ := (hF ⟨(q t).1,w.val⟩).2.2.2 Jr _
    (hrdom he0) hrinit (GeodesicIVP.geodesic_affine C (-1) t hq)
  have hFtrace (s : ℝ) (hs : s ∈ Icc 0 L) : (f s).1 = (q (s + ε)).1 := by
    simpa only [affineCurve,one_mul] using congrArg Sigma.fst (hfmatch (hfdom hs))
  have hRtrace (s : ℝ) (hs : s ∈ Icc 0 t) : (r s).1 = (q (-s + t)).1 := by
    simpa only [affineCurve,neg_one_mul] using congrArg Sigma.fst (hrmatch (hrdom hs))
  have hfexp : fiberExponential F (q ε).1 (L • v.val) = (q t).1 :=
    (ExponentialNormalCoordinates.radial_identity_at C F hF _ _ L (hfsub (hfdom hfL))).2.trans
      (by rw [hFtrace L hfL, add_comm L ε, htL])
  have hrexp : fiberExponential F (q t).1 (t • w.val) = (q 0).1 :=
    (ExponentialNormalCoordinates.radial_identity_at C F hF _ _ t (hrsub (hrdom het))).2.trans
      (by rw [hRtrace t het, neg_add_cancel])
  have hrmin : t ∈ minimizingTimes g F (q t).1 w :=
    ⟨ht.le, by rw [hrexp, lengthDistance_comm, hd]⟩
  have hrcut : ENNReal.ofReal L < cutTime g F (q t).1 w :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL.le |>.mpr (by dsimp [L]; linarith))
      |>.trans_le ((Geo0701.C0210Fixed.minimizing_interval S g hn hc C hC F hF
        (q t).1 w).2.2.2.1 t |>.mp hrmin).2
  obtain ⟨_,_,hrL,hrnc⟩ := Geo0701.C0210Fixed.interior S g hn hc C hC R hR F hF
    (q t).1 w L hL hrcut
  have hfc : IsGeodesicOn S C If.carrier f := (hF ⟨(q ε).1,v.val⟩).2.2.1
  have hrc : IsGeodesicOn S C Ir.carrier r := (hF ⟨(q t).1,w.val⟩).2.2.1
  have hfd : Icc 0 L ⊆ If.carrier := fun _ hs => hfsub (hfdom hs)
  have hrd : Icc 0 L ⊆ Ir.carrier := fun _ hs =>
    hrsub (hrdom ⟨hs.1,hs.2.trans (by dsimp [L]; linarith)⟩)
  -- On the common reversed trace, the shorter segment ends before the reversed cut time.
  have hfnc : ¬ ConjugateAlong S C R If f ⟨0,hfd hf0⟩ ⟨L,hfd hfL⟩ := by
    intro h
    let K := GeodesicIVP.affineInterval If (-1) L (by norm_num)
    let k := affineCurve S f (-1) L
    have hk : IsGeodesicOn S C K.carrier k := GeodesicIVP.geodesic_affine C (-1) L hfc
    have hkd : Icc 0 L ⊆ K.carrier := by
      intro s hs
      change (-1)*s + L ∈ If.carrier
      exact hfd ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hkc := conjugate_reverse C R If f (hfd hf0) (hfd hfL) h
    have heq : EqOn (fun s => (k s).1) (fun s => (r s).1) (Icc 0 L) := by
      intro s hs
      change (f ((-1)*s+L)).1 = (r s).1
      rw [hFtrace _ ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        hRtrace s ⟨hs.1, hs.2.trans (by dsimp [L]; linarith)⟩]
      congr 2
      linarith
    have hseg := (conjugate_iff g C hC R hR K k hk hL hkd
      (fun s => (k s).1) (fun _ _ => rfl)).mpr hkc
    exact hrnc ((conjugate_iff g C hC R hR Ir r hrc hL hrd (fun s => (k s).1) heq).mp hseg)
  -- Prepending the original initial arc forces the competing outgoing phase at the join.
  have huniq (z : TangentSpace S (q ε).1)
      (hz : P202.CutCriterionData.MinimizingInitialVector g F (q ε).1 (q t).1 z) :
      z = L • v.val := by
    have hnz := hz.2.trans hd₂
    obtain ⟨J,α,_,hα,hαdom,hαinit,hαend,hαunit,_,_⟩ :=
      shifted_unit_segment g C hC F hF (q ε).1 z L ε hL hnz (hfull _ z)
    have hm := minimizing_two_geodesics_phase_match g C hC I J q α hq hα hε hL
      (fun _ hs => hdom ⟨hs.1,hs.2.trans hεt.le⟩) hαdom
      (congrArg Sigma.fst hαinit).symm (hu ε heε)
      (hαunit ε (hαdom ⟨le_rfl,by linarith⟩)) hd₁ (by rw [hαend,hz.1,htL,hd])
    have hv : v.val = L⁻¹ • z := eq_of_heq (Sigma.mk.inj_iff.mp (hm.trans hαinit)).2
    rw [hv, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hm : L ∈ minimizingTimes g F (q ε).1 v := ⟨hL.le, hfexp ▸ hd₂⟩
  have hle := ((Geo0701.C0210Fixed.minimizing_interval S g hn hc C hC F hF
    (q ε).1 v).2.2.2.1 L |>.mp hm).2
  have hstrict : ENNReal.ofReal L < cutTime g F (q ε).1 v := by
    apply lt_of_le_of_ne hle
    intro heq
    have hfin : cutTime g F (q ε).1 v ≠ ⊤ := by rw [← heq]; exact ENNReal.ofReal_ne_top
    have hcret : (cutTime g F (q ε).1 v).toReal = L := by
      rw [← heq, ENNReal.toReal_ofReal hL.le]
    have hcut := (Geo0701.C0210Fixed.finite_cut S g hn hc C hC R hR F hF (q ε).1 v hfin).2
    have hcutpos : cutPoint g F (q ε).1 v hfin = (q t).1 := by
      unfold cutPoint
      rw [hcret,hfexp]
    rw [hcutpos] at hcut
    rw [hcret] at hcut
    rcases hcut with ⟨_,hconj⟩ | ⟨z,hne,hz⟩
    · exact hfnc hconj
    · exact hne (huniq z hz)
  have hout (z : Phase S) (u : UnitDirection g z.1) (hu : u.val = z.2)
      (hx : fiberExponential F z.1 (L • u.val) = γ t)
      (hd : lengthDistance g z.1 (γ t) = L)
      (hs : ENNReal.ofReal L < cutTime g F z.1 u)
      (he : z = ⟨γ ε,segmentTangent S γ 0 t ε⟩) :
      ∃ u' : UnitDirection g (γ ε),
        u'.val = segmentTangent S γ 0 t ε ∧
        fiberExponential F (γ ε) (L • u'.val) = γ t ∧
        lengthDistance g (γ ε) (γ t) = L ∧
        ENNReal.ofReal L < cutTime g F (γ ε) u' := by
    subst z
    exact ⟨u, hu, hx, hd, hs⟩
  exact hout (q ε) v rfl (hfexp.trans (hpos t het))
    (by rw [← hpos t het]; exact hd₂) hstrict (htrace heε)

end Geo0701.ShortenedRegular

universe v8_closure_1493c64ff7c654fe_u0
theorem _root_.«Geo0701».«ShortenedRegular».«shortened_regular» : _root_.«Specs».«Geo0701».«ShortenedRegular».«shortened_regularType».{v8_closure_1493c64ff7c654fe_u0} :=
  @_root_.«Geo0701».«ShortenedRegular».«shortened_regular_conditional».{v8_closure_1493c64ff7c654fe_u0} (@_root_.«Geo0701».«JacobiSegments».«conjugate_iff».{v8_closure_1493c64ff7c654fe_u0})
