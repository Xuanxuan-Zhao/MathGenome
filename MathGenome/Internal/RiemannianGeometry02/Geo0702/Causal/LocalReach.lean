import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.LocalReach
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.RadialInequality
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules

set_option autoImplicit false

namespace Geo0702.Causal.LocalReach

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.CurveData P202.GeodesicData P202.MetricData
  P202.ExponentialData P202.ExponentialJacobiData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
  Specs.Geo0702.Causal.RadialInequality Specs.Geo0702.Causal.LocalReach
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {g : LorentzMetric S} {C : Connection (tangentBundle S)}
  {F : CurveFamily (Phase S)} {U : Set M}
  (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g)

private theorem future_closed {p : M} {v : TangentSpace S p} (hv : v ∈ o.future p) :
    v ∈ o.closedFuture p :=
  @subset_closure _ (fiberTopology S p) _ v hv

private theorem zero_closed (p : M) : (0 : TangentSpace S p) ∈ o.closedFuture p := by
  obtain ⟨e, _, _, _, he, _⟩ := ConeAlgebra.adaptedCoordinates o p
  exact (he 0).2 (by simp)

private theorem closed_energy_nonpos {p : M} {v : TangentSpace S p}
    (hv : v ∈ o.closedFuture p) : g.toPseudoMetric.form p v v ≤ 0 := by
  obtain ⟨e, hB, _, _, he, _⟩ := ConeAlgebra.adaptedCoordinates o p
  have h := (he v).1 hv
  rw [hB, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (e v).2]

private theorem future_of_closed_energy_neg {p : M} {v : TangentSpace S p}
    (hv : v ∈ o.closedFuture p) (hneg : g.toPseudoMetric.form p v v < 0) :
    v ∈ o.future p := by
  obtain ⟨e, hB, hf, _, he, _⟩ := ConeAlgebra.adaptedCoordinates o p
  apply (hf v).2
  rcases lt_or_eq_of_le ((he v).1 hv) with h | h
  · exact h
  · rw [hB, real_inner_self_eq_norm_sq, h] at hneg
    nlinarith

private theorem future_pos_smul {p : M} {v : TangentSpace S p}
    (hv : v ∈ o.future p) {r : ℝ} (hr : 0 < r) : r • v ∈ o.future p := by
  obtain ⟨e, _, hf, _, _, _⟩ := ConeAlgebra.adaptedCoordinates o p
  apply (hf _).2
  simpa [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr] using
    mul_lt_mul_of_pos_left ((hf v).1 hv) hr

private theorem log_continuousAt {p q : M} (hp : p ∈ U) (hq : q ∈ U) :
    ContinuousAt (fun z : M × M => (⟨z.1, N.log z.1 z.2⟩ : Phase S)) (p, q) :=
  (N.logSmooth (p, q) ⟨hp, hq⟩).1

private theorem energy_continuousAt {p q : M} (hp : p ∈ U) (hq : q ∈ U) :
    ContinuousAt (fun z : M × M => N.logEnergy g.toPseudoMetric z.1 z.2) (p, q) :=
  ConeTopology.continuousAt_pairing g.toPseudoMetric Prod.fst
    (fun z : M × M => N.log z.1 z.2) (fun z : M × M => N.log z.1 z.2)
    (log_continuousAt N hp hq) (log_continuousAt N hp hq)

private theorem time_continuousAt {p q : M} (hp : p ∈ U) (hq : q ∈ U) :
    ContinuousAt (fun z : M × M => Real.sqrt (-N.logEnergy g.toPseudoMetric z.1 z.2)) (p, q) :=
  Real.continuous_sqrt.continuousAt.comp (energy_continuousAt (g := g) N hp hq).neg

private theorem length_nonneg {c : ℝ → M} {a b : ℝ} (hab : a ≤ b) :
    0 ≤ lorentzianLength g.toPseudoMetric c a b :=
  intervalIntegral.integral_nonneg hab (fun _ _ => Real.sqrt_nonneg _)

/-- A positive lower bound for the radial time prevents departure from
the future-timelike logarithm region. -/
private theorem stays_in_future_log (hC : IsLeviCivita g.toPseudoMetric C)
    (p : U) {c : ℝ → M} {a b : ℝ} (hc : IsFutureCausalOn o c a b)
    (hm : MapsTo c (Icc a b) U) (ha : c a ∈ futureLogRegion N o p) :
    MapsTo c (Icc a b) (futureLogRegion N o p) := by
  let L : ℝ → Phase S := fun t => ⟨p.val, N.log p (c t)⟩
  let T : ℝ → ℝ := radialTimeFun N g p ∘ c
  let K : Set ℝ := {t | N.log p (c t) ∈ o.closedFuture p ∧ T a ≤ T t}
  have hTa : 0 < T a := (RadialInequality.radial_geometry N o p hC (c a) ha).1
  have hT : ContinuousOn T (Icc a b) := by
    intro t ht
    exact (time_continuousAt (g := g) N p.property (hm ht)).comp_continuousWithinAt_of_eq
      (continuousWithinAt_const.prodMk (hc.2.1.1 t ht)) rfl
  have hL : ContinuousOn L (Icc a b) := by
    intro t ht
    exact (log_continuousAt N p.property (hm ht)).comp_continuousWithinAt_of_eq
      (continuousWithinAt_const.prodMk (hc.2.1.1 t ht)) rfl
  have hK : IsClosed (K ∩ Icc a b) := by
    have h₁ := hL.preimage_isClosed_of_isClosed isClosed_Icc
      (ConeTopology.closedTimeCones o).1
    have h₂ := hT.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Ici (a := T a))
    convert h₁.inter h₂ using 1
    ext t
    simp [K, L, and_left_comm, and_comm, and_assoc]
  have hregion {t : ℝ} (ht : t ∈ Icc a b) (h : t ∈ K) :
      c t ∈ futureLogRegion N o p := by
    have hpos : 0 < T t := hTa.trans_le h.2
    exact ⟨hm ht, future_of_closed_energy_neg o h.1
      (neg_pos.mp (Real.sqrt_pos.mp hpos))⟩
  apply fun t ht => hregion ht (hK.Icc_subset_of_forall_mem_nhdsWithin
    (show a ∈ K from ⟨future_closed o ha.2, le_rfl⟩) ?_ ht)
  intro x hx
  have hxI : x ∈ Icc a b := Ico_subset_Icc_self hx.2
  have hopen : c ⁻¹' futureLogRegion N o p ∈ 𝓝[Icc a b] x :=
    (hc.2.1.1 x hxI).eventually
      ((RadialInequality.open_region N o p).mem_nhds (hregion hxI hx.1))
  obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hopen
  obtain ⟨l, r, ⟨hlx, hxr⟩, hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  have hlt : x < min r b := lt_min hxr hx.2.2
  filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
  have hyb : y ≤ b := hy.2.le.trans (min_le_right _ _)
  have hrange : MapsTo c (Icc x y) (futureLogRegion N o p) := by
    intro t ht
    apply hsub
    exact ⟨hr ⟨hlx.trans_le ht.1, ht.2.trans_lt (hy.2.trans_le (min_le_left _ _))⟩,
      hx.2.1.trans ht.1, ht.2.trans hyb⟩
  have hcausal := Geo0702.Causal.causal_restrict hc hx.2.1 hy.1.le hyb
  have hbound := (RadialInequality.integrated N o p hC c x y hcausal hrange).2.2
  exact ⟨future_closed o (hrange (right_mem_Icc.mpr hy.1.le)).2,
    hx.1.2.trans (sub_nonneg.mp ((length_nonneg (g := g) hy.1.le).trans hbound))⟩

private theorem geodesic_velocity {I : Set ℝ} {γ : ℝ → Phase S}
    (hγ : IsGeodesicOn S C I γ) {t : ℝ} (ht : t ∈ I) :
    HasVelocityAt S (fun s => (γ s).1) t (γ t).2 :=
  P202.Geometry.CurveCovariantDerivative.ordinary_velocity_iff.mp (hγ t ht).1

include N in
private theorem geodesic_sq {w : Phase S} {t : ℝ}
    (hC : IsLeviCivita g.toPseudoMetric C) (ht : t ∈ (F.interval w).carrier) :
    g.toPseudoMetric.form (F.curve w t).1 (F.curve w t).2 (F.curve w t).2 =
      g.toPseudoMetric.form w.1 w.2 w.2 := by
  have hw := N.maximalFamily w
  have h := PairingAlongMaps.constant_pairing g.toPseudoMetric C hC (F.interval w)
    (F.curve w) hw.2.2.1 t ht 0 hw.1
  rwa [hw.2.1] at h

include N in
private theorem geodesic_closed {w : Phase S} (hw : w.2 ∈ o.closedFuture w.1)
    (hC : IsLeviCivita g.toPseudoMetric C) {t : ℝ} (ht : t ∈ (F.interval w).carrier) :
    (F.curve w t).2 ∈ o.closedFuture (F.curve w t).1 := by
  have hmax := N.maximalFamily w
  by_cases hz : w.2 = 0
  · have hz' : (F.curve w 0).2 = 0 := by rw [hmax.2.1]; exact hz
    have heq := AffineGeodesics.zero_velocity C (F.interval w) (F.curve w)
      hmax.2.2.1 0 hmax.1 hz' ht
    rw [heq]
    exact zero_closed o _
  · have hc : IsCausal g.toPseudoMetric (F.curve w 0).2 := by
      rw [hmax.2.1]
      rcases lt_or_eq_of_le (closed_energy_nonpos o hw) with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    have hd := (AffineGeodesics.causal_direction o C hC (F.interval w) (F.curve w)
      hmax.2.2.1 0 hmax.1 hc t ht).2.1
    exact (hd.mpr (by rw [hmax.2.1]; exact ⟨hw, hz⟩)).1

/-- Centers whose logarithm to the original center is future timelike
accumulate at the original center. -/
private theorem past_centers (hC : IsLeviCivita g.toPseudoMetric C) (p : U) :
    p.val ∈ closure {x | x ∈ U ∧ N.log x p ∈ o.future x} := by
  obtain ⟨v, hv, he⟩ := o.component p
  have hvf : v ∈ o.future p := by
    rw [he]
    exact @mem_connectedComponentIn _ (fiberTopology S p) v _ hv
  let w : Phase S := ⟨p.val, v⟩
  let γ := F.curve w
  let I := F.interval w
  let x : ℝ → M := fun t => (γ t).1
  have hmax : IsMaximalThrough S C w I γ := N.maximalFamily w
  have hx0 : x 0 = p.val := congrArg (fun z : Phase S => z.1) hmax.2.1
  have hcont : ContinuousAt x 0 := (geodesic_velocity hmax.2.2.1 hmax.1).1
  have hnear : I.carrier ∩ x ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    inter_mem (I.isOpen.mem_nhds hmax.1)
      (hcont.eventually (N.isOpen.mem_nhds (show x 0 ∈ U by rw [hx0]; exact p.property)))
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  have hpred {t : ℝ} (ht : t ∈ Ioo l 0) : x t ∈ U ∧ N.log (x t) p ∈ o.future (x t) := by
    have htI : t ∈ I.carrier := (hsub ⟨ht.1, ht.2.trans hr⟩).1
    have htU : x t ∈ U := (hsub ⟨ht.1, ht.2.trans hr⟩).2
    let η := affineCurve S γ (-t) t
    obtain ⟨J, hJ, hη⟩ := AffineGeodesics.maximal_affine C w I γ hmax
      (-t) t (neg_ne_zero.mpr ht.2.ne) htI
    have htime : MapsTo (fun s : ℝ => -t * s + t) (Icc 0 1) (Ioo l r) := by
      intro s hs
      have hnonneg := mul_nonneg (neg_nonneg.mpr ht.2.le) hs.1
      have hle := mul_le_mul_of_nonneg_left hs.2 (neg_nonneg.mpr ht.2.le)
      constructor <;> linarith [ht.1]
    have hunit : Icc (0 : ℝ) 1 ⊆ J.carrier := by
      intro s hs
      rw [hJ]
      exact (hsub (htime hs)).1
    have hseg : IsAffineSegmentIn C U (x t) p η := by
      refine ⟨?_, ?_, fun s hs => (hsub (htime hs)).2, J, η, hunit, hη.2.2.1,
        fun _ _ => rfl⟩
      · simp [η, affineCurve, x]
      · simpa [η, affineCurve, x] using hx0
    have heq := N.segment_unique (x t) htU p p.property η hseg
      (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    rw [(N.maximalFamily (⟨x t, N.log (x t) p⟩ : Phase S)).2.1] at heq
    have hinit : η 0 = (⟨x t, (-t) • (γ t).2⟩ : Phase S) := by
      change (fun s : ℝ => (⟨(γ s).1, (-t) • (γ s).2⟩ : Phase S)) (-t * 0 + t) = _
      rw [mul_zero, zero_add]
    rw [hinit] at heq
    have heqv : N.log (x t) p = (-t) • (γ t).2 := by
      exact eq_of_heq (Sigma.mk.inj heq).2 |>.symm
    refine ⟨htU, heqv.symm ▸ future_pos_smul o (v := (γ t).2) ?_ (neg_pos.mpr ht.2)⟩
    apply future_of_closed_energy_neg o
      (geodesic_closed N o (future_closed o hvf : w.2 ∈ o.closedFuture w.1) hC htI)
    exact (geodesic_sq N hC htI).trans_lt hv.2
  have hlim : Tendsto x (𝓝[<] (0 : ℝ)) (𝓝 p.val) :=
    hx0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsLT hl) fun _ ht => hpred ht)

theorem causal_comparison : CausalComparisonType.{u} := by
  intro n M inst S g C F U N o hC c a b hc hm
  let p : U := ⟨c a, hm (left_mem_Icc.mpr hc.1)⟩
  let A : Set M := {x | x ∈ U ∧ N.log x p ∈ o.future x}
  have : NeBot (𝓝[A] p.val) := mem_closure_iff_nhdsWithin_neBot.mp (past_centers N o hC p)
  have hstay {x : M} (hx : x ∈ A) :
      MapsTo c (Icc a b) (futureLogRegion N o ⟨x, hx.1⟩) :=
    stays_in_future_log N o hC ⟨x, hx.1⟩ hc hm ⟨p.property, hx.2⟩
  constructor
  · intro t ht
    have h := (log_continuousAt N p.property (hm ht)).comp_of_eq
      (continuous_id.prodMk (continuous_const (y := c t))).continuousAt rfl
    change (⟨p.val, N.log p (c t)⟩ : Phase S) ∈ {z | z.2 ∈ o.closedFuture z.1}
    have hlim : Tendsto (fun x : M => (⟨x, N.log x (c t)⟩ : Phase S))
        (𝓝[A] p.val) (𝓝 (⟨p.val, N.log p (c t)⟩ : Phase S)) :=
      h.tendsto.mono_left nhdsWithin_le_nhds
    apply (ConeTopology.closedTimeCones o).1.mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact future_closed o (hstay hx ht).2
  · have h := (time_continuousAt (g := g) N p.property (hm (right_mem_Icc.mpr hc.1))).comp_of_eq
      (continuous_id.prodMk (continuous_const (y := c b))).continuousAt rfl
    change Real.sqrt (-N.logEnergy g.toPseudoMetric p (c b)) ∈
      Ici (lorentzianLength g.toPseudoMetric c a b)
    have hlim : Tendsto (fun x : M => Real.sqrt (-N.logEnergy g.toPseudoMetric x (c b)))
        (𝓝[A] p.val) (𝓝 (Real.sqrt (-N.logEnergy g.toPseudoMetric p (c b)))) :=
      h.tendsto.mono_left nhdsWithin_le_nhds
    apply isClosed_Ici.mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hle := (RadialInequality.integrated N o ⟨x, hx.1⟩ hC c a b hc (hstay hx)).2.2
    change lorentzianLength g.toPseudoMetric c a b ≤
      Real.sqrt (-N.logEnergy g.toPseudoMetric x (c b))
    exact hle.trans (sub_le_self _ (Real.sqrt_nonneg _))

private theorem segment_in_interval (p q : U) :
    Icc (0 : ℝ) 1 ⊆ (F.interval (⟨p.val, N.log p q⟩ : Phase S)).carrier :=
  (F.interval (⟨p.val, N.log p q⟩ : Phase S)).ordConnected.out
    (N.maximalFamily _).1 (N.timeOne p p.property q q.property)

private theorem cast_closed {p q : M} (h : p = q) {v : TangentSpace S p}
    (hv : v ∈ o.closedFuture p) : castTangent S h v ∈ o.closedFuture q := by
  subst q
  exact hv

theorem radial_vector_closed (hC : IsLeviCivita g.toPseudoMetric C) (p q : U)
    (hv : N.log p q ∈ o.closedFuture p) :
    N.radialVector p q ∈ o.closedFuture q := by
  let w : Phase S := ⟨p.val, N.log p q⟩
  have ht := N.timeOne p p.property q q.property
  have hq := (N.segment p p.property q q.property).2.1
  change castTangent S hq (fiberDifferential S F p (N.log p q) (N.log p q)) ∈ _
  rw [PseudoGauss.terminal_velocity C F N.maximalFamily p (N.log p q) ht]
  exact cast_closed o hq (geodesic_closed N o (w := w) hv hC ht)

include N in
private theorem position_lipschitz {w : Phase S} {a b : ℝ}
    (hI : Icc a b ⊆ (F.interval w).carrier) :
    LocallyLipschitzInChartsOn S (fun t => (F.curve w t).1) (Icc a b) := by
  let c : ℝ → M := fun t => (F.curve w t).1
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : PositionSmoothAt S F (t, w) :=
    ((Geo0701.C0105.domain_open_smooth S C F N.maximalFamily).2 (t, w) (hI ht)).2
  have hc (t : ℝ) (ht : t ∈ Icc a b) : ContinuousAt c t :=
    (hpos t ht).1.comp_of_eq (continuous_id.prodMk (continuous_const (y := w))).continuousAt rfl
  refine ⟨fun t ht => (hc t ht).continuousWithinAt, fun t ht => ?_⟩
  obtain ⟨e, he, hw⟩ := (phaseManifold S).smoothStructure.property.1.1 w
  obtain ⟨d, hd, hp⟩ := S.smoothStructure.property.1.1 (c t)
  obtain ⟨W, hW, htW, H, hH, hrep⟩ := (hpos t ht).2 e he d hd hw hp
  let f : ℝ → ℝ × Euclidean (n + n) := fun s => (s, (e w).val)
  have hf : ContDiff ℝ 1 f := contDiff_id.prodMk contDiff_const
  have hD : ContDiffAt ℝ 1 (H ∘ f) t :=
    ((hH.contDiffAt (hW.mem_nhds htW)).of_le (by simp)).comp t hf.contDiffAt
  obtain ⟨K, V, hV, hK⟩ := hD.exists_lipschitzOnWith
  have heq : H ∘ f =ᶠ[𝓝 t] fun s => (d (c s)).val :=
    hrep.comp_tendsto (show Tendsto (fun s : ℝ => (s, w)) (𝓝 t) (𝓝 (t, w)) from
      (continuous_id.prodMk continuous_const).continuousAt)
  let Z := V ∩ {s | (H ∘ f) s = (d (c s)).val} ∩ c ⁻¹' d.source
  refine ⟨d, hd, hp, Z, nhdsWithin_le_nhds (inter_mem (inter_mem hV heq)
    ((hc t ht).eventually (d.open_source.mem_nhds hp))), fun _ hz => hz.2, K, ?_⟩
  intro x hx y hy
  change edist (d (c x)).val (d (c y)).val ≤ _
  rw [← hx.1.2, ← hy.1.2]
  exact hK hx.1.1 hy.1.1

theorem radial_connector : RadialConnectorType.{u} := by
  intro n M inst S g C F U N o hC p q hv
  let w : Phase S := ⟨p.val, N.log p q⟩
  let c : ℝ → M := fun t => (F.curve w t).1
  have hI : Icc (0 : ℝ) 1 ⊆ (F.interval w).carrier := segment_in_interval N p q
  have hseg := N.segment p p.property q q.property
  have hmax := N.maximalFamily w
  have hvelocity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : HasVelocityAt S c t (F.curve w t).2 :=
    geodesic_velocity hmax.2.2.1 (hI ht)
  refine ⟨⟨zero_le_one, position_lipschitz N hI, ?_⟩, hseg.2.2.1, hseg.1, hseg.2.1, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    have h := hvelocity ht'
    rw [P202.Geometry.PiecewiseCurves.velocity_eq h]
    exact ⟨h, geodesic_closed N o (w := w) hv hC (hI ht')⟩
  · let L := Real.sqrt (-N.logEnergy g.toPseudoMetric p q)
    change (∫ t in (0 : ℝ)..1, lorentzianSpeed g.toPseudoMetric c t) = L
    calc
      (∫ t in (0 : ℝ)..1, lorentzianSpeed g.toPseudoMetric c t) =
          ∫ _t : ℝ in (0 : ℝ)..1, L := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        intro t ht
        unfold lorentzianSpeed
        rw [P202.Geometry.PiecewiseCurves.velocity_eq (hvelocity ht)]
        exact congrArg (fun z : ℝ => Real.sqrt (-z)) (geodesic_sq N hC (hI ht))
      _ = L := by simp

theorem reachability : ReachabilityType.{u} := by
  intro n M inst S g C F U N o hC p q
  constructor
  · rintro ⟨c, a, b, hc, hm, ha, hb⟩
    rw [← ha, ← hb]
    exact (causal_comparison N o hC c a b hc hm).1 b (right_mem_Icc.mpr hc.1)
  · intro hv
    obtain ⟨hc, hm, ha, hb, _⟩ := radial_connector N o hC p q hv
    exact ⟨_, 0, 1, hc, hm, ha, hb⟩

private theorem energy_smooth (p : U) {q : M} (hq : q ∈ U) :
    SmoothManifolds.ScalarContDiffAt ⊤ S.smoothStructure.val
      (N.logEnergy g.toPseudoMetric p) q := by
  let K := selectedCoordinates S p
  let B := ((g.toPseudoMetric.form p).compl₁₂ K.symm.toLinearMap
    K.symm.toLinearMap).toContinuousBilinearMap
  apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
  refine ⟨(energy_continuousAt (g := g) N p.property hq).comp_of_eq
    ((continuous_const (y := p.val)).prodMk continuous_id).continuousAt rfl, ?_⟩
  intro e he hqe
  obtain ⟨W, hW, hqW, L, hL, hrep⟩ :=
    (N.fiberSmooth p p.property).2.2.1 e he q ⟨hq, hqe⟩
  refine ⟨W, hW, hqW, fun x => B (L x) (L x),
    B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hL.prodMk hL), ?_⟩
  filter_upwards [hrep] with z hz
  change g.toPseudoMetric.form p (K.symm (L (e z).val)) (K.symm (L (e z).val)) = _
  rw [hz, LinearEquiv.symm_apply_apply]
  rfl

private theorem energy_derivative (hC : IsLeviCivita g.toPseudoMetric C)
    (p : U) {c : ℝ → M} {t : ℝ} (ht : c t ∈ U)
    (hv : HasVelocityAt S c t (velocity S c t)) :
    HasDerivAt (N.logEnergy g.toPseudoMetric p ∘ c)
      (2 * g.toPseudoMetric.form (c t) (N.radialVector p ⟨c t, ht⟩) (velocity S c t)) t := by
  obtain ⟨e, he, hqe⟩ := S.smoothStructure.property.1.1 (c t)
  have hcoord := P202.Geometry.PiecewiseCurves.hasVelocityAt_coordinates hv e he hqe
  have henergy := (PseudoGauss.energy g.toPseudoMetric hC N p ⟨c t, ht⟩).2 e he hqe
  have hchain := henergy.comp_hasDerivAt t hcoord
  have hrep : (fun s => N.logEnergy g.toPseudoMetric p
      (e.symm ⟨(e (c s)).val, mem_univ _⟩)) =ᶠ[𝓝 t]
        (N.logEnergy g.toPseudoMetric p ∘ c) := by
    filter_upwards [hv.1.eventually_mem (e.open_source.mem_nhds hqe)] with s hs
    rw [show (⟨(e (c s)).val, mem_univ _⟩ : ModelSpace n .euclidean) = e (c s)
      from Subtype.ext rfl, e.left_inv hs]
    rfl
  convert hchain.congr_of_eventuallyEq hrep.symm using 1
  simp

theorem energy_monotonicity : EnergyMonotonicityType.{u} := by
  intro n M inst S g C F U N o hC c a b hc hm
  let p : U := ⟨c a, hm (left_mem_Icc.mpr hc.1)⟩
  let E := N.logEnergy g.toPseudoMetric p ∘ c
  have hlogs := (causal_comparison N o hC c a b hc hm).1
  have hzero : E a = 0 := by
    obtain ⟨d, hd, hp⟩ := S.smoothStructure.property.1.1 p.val
    have hlog := (PseudoGauss.log_differential_at_center N p d hd hp).1
    change g.toPseudoMetric.form p (N.log p p) (N.log p p) = 0
    simp [hlog]
  have hmono : AntitoneOn E (Icc a b) := by
    intro x hx y hy hxy
    have hsub := Icc_subset_Icc hx.1 hy.2
    have hc' := Geo0702.Causal.causal_restrict hc hx.1 hxy hy.2
    let hsm (t : ℝ) (ht : t ∈ Icc x y) := energy_smooth (g := g) N p (hm (hsub ht))
    obtain ⟨_, hder, _, heq⟩ := Geo0702.Causal.scalar_calculus hxy hc'.2.1
      (N.logEnergy g.toPseudoMetric p) hsm
    have hnonpos : ∀ᵐ t ∂volume.restrict (Ioc x y),
        Specs.Geo0702.Causal.LipschitzCalculus.scalarVelocity c x y
          (N.logEnergy g.toPseudoMetric p) hsm t ≤ 0 := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [hder, hc'.2.2, ae_restrict_mem measurableSet_Ioo] with t h₁ h₂ ht
      have ht' := hsub (Ioo_subset_Icc_self ht)
      let q : U := ⟨c t, hm ht'⟩
      rw [h₁.unique (energy_derivative N hC p (hm ht') h₂.1)]
      have hpair := ConeAlgebra.reverseCauchySchwarz o (c t) (N.radialVector p q)
        (velocity S c t) (radial_vector_closed N o hC p q (hlogs t ht')) h₂.2
      linarith [mul_nonneg (Real.sqrt_nonneg
        (-g.toPseudoMetric.form (c t) (N.radialVector p q) (N.radialVector p q)))
        (Real.sqrt_nonneg (-g.toPseudoMetric.form (c t) (velocity S c t) (velocity S c t)))]
    apply sub_nonpos.mp
    change N.logEnergy g.toPseudoMetric p (c y) - N.logEnergy g.toPseudoMetric p (c x) ≤ 0
    rw [← heq, intervalIntegral.integral_of_le hxy]
    exact integral_nonpos_of_ae hnonpos
  change AntitoneOn E (Icc a b) ∧ E a = 0 ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → E t = 0 → E s = 0
  refine ⟨hmono, hzero, fun s hs t ht hst het => le_antisymm ?_ ?_⟩
  · simpa only [hzero] using hmono (left_mem_Icc.mpr hc.1) hs hs.1
  · simpa only [het] using hmono hs ht hst

end Geo0702.Causal.LocalReach
