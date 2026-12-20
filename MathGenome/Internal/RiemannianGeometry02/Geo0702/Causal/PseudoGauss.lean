import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.PseudoGauss
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.PairingAlongMaps
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0106
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GaussLemma

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

namespace Geo0702.Causal.PseudoGauss

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData SmoothManifolds.MapData SmoothManifolds.BundleOperationsData
  SmoothManifolds.BundleData SmoothManifolds.FrameData
open P202.ConnectionData P202.GeodesicData P202.ExponentialData
  P202.ExponentialJacobiData P202.MetricData P202.TorsionMetricData P202.Geometry
open P202.Geometry.GaussLemma hiding gauss_lemma
open Geo0701.PseudoMetricData.Specs (PseudoMetric IsLeviCivita)
open Specs.Geo0702.Causal.PseudoGauss
open Set Filter
open scoped Topology

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

theorem terminal_velocity : TerminalVelocityType.{u} := by
  intro n M _ S C F hF p v hv
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨d, hd, hq⟩ := S.smoothStructure.property.1.1 (fiberExponential F p v)
  rw [Geo0701.C0106.differential_eq_gauss S C F hF p v hv e d he hd hp hq]
  exact fiberDifferential_radial C F hF p v hv e he hp d hd hq

private theorem pullback_pairing_smooth {N : Type u} [TopologicalSpace N]
    {R : SmoothManifold 2 .euclidean N} (g : PseudoMetric S)
    (f : N → M) (hf : IsSmoothMap R S f) (P : PullbackBundle (tangentBundle S) R f) :
    letI := P.space.topology
    ∀ (V W : Section P.space.bundle) (q : N),
      VectorSmoothAt R.smoothStructure.val (fun x => g.form (f x) (V.val x) (W.val x)) q := by
  letI := P.space.topology
  intro V W q
  obtain ⟨a, e, he⟩ := PullbackConnections.exists_expansion (tangentBundle S) f hf P V q
  obtain ⟨b, d, hd⟩ := PullbackConnections.exists_expansion (tangentBundle S) f hf P W q
  have hs (h : GlobalSmooth R) : VectorSmoothAt R.smoothStructure.val h.val q :=
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff R _).mp h.property q)
  have hsum : VectorSmoothAt R.smoothStructure.val
      (fun x => ∑ i : Fin n, ∑ j : Fin n,
        (a i).val x * ((b j).val x * g.form (f x) ((e i).val (f x)) ((d j).val (f x)))) q := by
    apply VectorSmoothAt.sum
    intro i
    apply VectorSmoothAt.sum
    intro j
    have hg : VectorSmoothAt S.smoothStructure.val
        (fun x => g.form x ((e i).val x) ((d j).val x)) (f q) :=
      (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp
        (Geo0701.PseudoDuality.pairing_smooth g (e i) (d j)) (f q))
    exact ((hs (a i)).prod (((hs (b j)).prod
      (hg.comp S.smoothStructure.property.1.1 (hf q))).postcomp
      (contDiff_fst.mul contDiff_snd))).postcomp (contDiff_fst.mul contDiff_snd)
  apply hsum.congr
  filter_upwards [he, hd] with x hx hy
  rw [hx, hy]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem initial_pairing_derivative (g : PseudoMetric S) (p : M)
    (v w : TangentSpace S p) :
    HasDerivAt (fun s : ℝ => g.form p (v + s • w) (v + s • w))
      (2 * g.form p v w) 0 := by
  let b := g.form p v w
  let c := g.form p w w
  have hlin : HasDerivAt (fun s : ℝ => s * b) b 0 := by
    simpa only [id_eq, one_mul] using! (hasDerivAt_id (0 : ℝ)).mul_const b
  have hquad : HasDerivAt (fun s : ℝ => s * s * c) 0 0 := by
    simpa only [Pi.mul_apply, id_eq, mul_zero, zero_mul, add_zero] using!
      ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const c
  convert ((hasDerivAt_const (0 : ℝ) (g.form p v v)).add (hlin.add hlin)).add hquad using 1
  · funext s
    simp only [Pi.add_apply, b, c, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      g.symmetric p w v]
    ring
  · dsimp only [b]
    ring

private theorem variation_speed (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (v w : TangentSpace S p) (z : VariationParameter F p v w) :
    let R := variationManifold C F hF p v w
    let f := variationSurface F p v w
    let hf := variationSurface_smooth C F hF p v w
    let T := SmoothManifolds.differential R S f hf z ((variationDt C F hF p v w).val z)
    g.form (f z) T T = g.form p (v + z.down.val 0 • w) (v + z.down.val 0 • w) := by
  let init : Phase S := ⟨p, v + z.down.val 0 • w⟩
  let read := fun q : Phase S => g.form q.1 q.2 q.2
  have hej := congrArg read (variationSurface_time_phase C F hF p v w z)
  have hconst := PairingAlongMaps.constant_pairing g C hC (F.interval init) (F.curve init)
    (hF init).2.2.1 (z.down.val 1) z.down.property 0 (hF init).1
  have hi := congrArg read (hF init).2.1
  exact hej.trans (hconst.trans hi)

private theorem variation_endpoint (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (v w : TangentSpace S p)
    (hv : (⟨p, v⟩ : Phase S) ∈ exponentialDomain F) :
    let R := variationManifold C F hF p v w
    let f := variationSurface F p v w
    let hf := variationSurface_smooth C F hF p v w
    let ds := variationDs C F hF p v w
    let dt := variationDt C F hF p v w
    let c := variationTimeCurve F hF p v w 0
    g.form (f (c 1))
      (SmoothManifolds.differential R S f hf (c 1) (dt.val (c 1)))
      (SmoothManifolds.differential R S f hf (c 1) (ds.val (c 1))) = g.form p v w := by
  let R := variationManifold C F hF p v w
  let a := variationChart C F hF p v w
  have ha : a ∈ R.smoothStructure.val := variationChart_mem C F hF p v w
  have hfull : a.source = univ := variationChart_source C F hF p v w
  let f := variationSurface F p v w
  let hf := variationSurface_smooth C F hF p v w
  let ds := variationDs C F hF p v w
  let dt := variationDt C F hF p v w
  let c := variationTimeCurve F hF p v w 0
  let I := F.interval ⟨p, v⟩
  have h0 : 0 ∈ I.carrier := (hF ⟨p, v⟩).1
  have htime (t : ℝ) (ht : t ∈ I.carrier) :
      t ∈ (F.interval ⟨p, v + (0 : ℝ) • w⟩).carrier := by
    simpa only [zero_smul, add_zero] using ht
  have hc (t : ℝ) (ht : t ∈ I.carrier) : ContinuousAt c t :=
    variationTimeCurve_continuousAt F hF p v w 0 t (htime t ht)
  have hcoords (t : ℝ) (ht : t ∈ I.carrier) :
      HasDerivAt (fun s => (a (c s)).val) (Pi.single (1 : Fin 2) 1) t :=
    variationTimeCurve_derivative C F hF p v w 0 t (htime t ht)
  let P := P202.PullbackData.bundle (tangentBundle S) R f hf
  letI := P.space.topology
  let CP := PullbackConnections.pullback (tangentBundle S) f hf P C
  have hCP := PullbackConnections.pullback_isPullback (tangentBundle S) f hf P C
  let V := TorsionAndMetric.differentialAlong f hf P ds
  let T := TorsionAndMetric.differentialAlong f hf P dt
  have hmix (z) : (CP.cov ds T).val z = (CP.cov dt V).val z :=
    TorsionAndMetric.two_parameter_torsion_free a ha hfull C hC.1 f hf P CP hCP V T
      (fun _ => rfl) (fun _ => rfl) z
  have hacc (t : ℝ) (ht : t ∈ I.carrier) : (CP.cov dt T).val (c t) = 0 := by
    have hvel := fullChart_velocity a ha hfull (Pi.single (1 : Fin 2) 1)
      c t (hc t ht) (hcoords t ht)
    have heq : F.curve ⟨p, v⟩ =ᶠ[𝓝 t]
        (fun s => (⟨f (c s), T.val (c s)⟩ : Phase S)) := by
      filter_upwards [variationTimeCurve_germ F hF p v w 0 t (htime t ht)] with s hs
      have hh := variationSurface_time_phase C F hF p v w (c s)
      change (⟨f (c s), T.val (c s)⟩ : Phase S) = _ at hh
      simpa only [c, hs, variationPhase, variationPoint_zero, variationPoint_one,
        zero_smul, add_zero] using hh.symm
    exact pullback_cov_zero_of_geodesic_germ C f hf P CP hCP T dt c t
      (F.curve ⟨p, v⟩) hvel heq ((hF ⟨p, v⟩).2.2.1 t ht)
  have hcoord (t : ℝ) (ht : t ∈ I.carrier) : (c t).down.val = variationPoint 0 t :=
    (variationTimeCurve_germ F hF p v w 0 t (htime t ht)).eq_of_nhds
  have henergy (t : ℝ) (ht : t ∈ I.carrier) :
      scalarDerivative R (fun z => g.form (f z) (T.val z) (T.val z))
        (c t) (ds.val (c t)) = 2 * g.form p v w := by
    let b := variationHorizontalCurve F p v w (c t)
    have hb0 : b 0 = c t := variationHorizontalCurve_at F p v w (c t)
    have he : (fun s => g.form (f (b s)) (T.val (b s)) (T.val (b s))) =ᶠ[𝓝 0]
        (fun s => g.form p (v + s • w) (v + s • w)) := by
      filter_upwards [variationHorizontalCurve_germ C F hF p v w (c t)] with s hs
      have hh := variation_speed g C hC F hF p v w (b s)
      change g.form (f (b s)) (T.val (b s)) (T.val (b s)) = _ at hh
      change (b s).down.val = variationPoint ((c t).down.val 0 + s) ((c t).down.val 1) at hs
      simpa only [hs, hcoord t ht, variationPoint_zero, zero_add] using hh
    have h := fullChart_scalarDerivative a ha hfull (Pi.single (0 : Fin 2) 1) b 0
      (variationHorizontalCurve_continuousAt C F hF p v w (c t))
      (variationHorizontalCurve_derivative C F hF p v w (c t)) _
      (pullback_pairing_smooth g f hf P T T (b 0)) _
      ((initial_pairing_derivative g p v w).congr_of_eventuallyEq he)
    change scalarDerivative R (fun z => g.form (f z) (T.val z) (T.val z))
      (b 0) (ds.val (b 0)) = _ at h
    rwa [hb0] at h
  let h := fun t : ℝ => g.form (f (c t)) (T.val (c t)) (V.val (c t))
  have hder (t : ℝ) (ht : t ∈ I.carrier) : HasDerivAt h (g.form p v w) t := by
    have hchain := CurveCovariantDerivative.scalar_chain
      (fullChart_velocity a ha hfull (Pi.single (1 : Fin 2) 1) c t (hc t ht) (hcoords t ht))
      (fun z => g.form (f z) (T.val z) (V.val z))
      (pullback_pairing_smooth g f hf P T V (c t))
    rw [hasDerivWithinAt_univ] at hchain
    change HasDerivAt h
      (scalarDerivative R (fun z => g.form (f z) (T.val z) (V.val z))
        (c t) (dt.val (c t))) t at hchain
    have he := PairingAlongMaps.map_pairing g C hC f hf P CP hCP ds T T (c t)
    have hp := PairingAlongMaps.map_pairing g C hC f hf P CP hCP dt T V (c t)
    rw [henergy t ht, g.symmetric _ ((CP.cov ds T).val (c t)), hmix] at he
    rw [hacc t ht, map_zero, LinearMap.zero_apply, zero_add] at hp
    rw [hp] at hchain
    convert hchain using 1
    linarith only [he]
  have hz : h 0 = 0 := by
    have htt : (c 0).down.val 1 = 0 := by rw [hcoord 0 h0, variationPoint_one]
    have hV : V.val (c 0) = 0 := variationSurface_initial_differential C F hF p v w (c 0) htt
    simp only [h, hV, map_zero]
  exact pairing_at_one_of_hasDerivAt I h0 hv h (g.form p v w) hder hz

theorem pairing : PairingType.{u} := by
  intro n M _ S g C hC F hF p v hv w
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨d, hd, hq⟩ := S.smoothStructure.property.1.1 (fiberExponential F p v)
  let c := variationTimeCurve F hF p v w 0
  have h1 : 1 ∈ (F.interval ⟨p, v + (0 : ℝ) • w⟩).carrier := by
    rw [zero_smul, add_zero]
    exact hv
  have hx : (c 1).down.val = variationPoint 0 1 :=
    (variationTimeCurve_germ F hF p v w 0 1 h1).eq_of_nhds
  have hx0 : (c 1).down.val 0 = 0 := by rw [hx, variationPoint_zero]
  have hx1 : (c 1).down.val 1 = 1 := by rw [hx, variationPoint_one]
  have hV := variationSurface_terminal_differential C F hF p v hv
    e he hp d hd hq w (c 1) hx0 hx1
  rw [← Geo0701.C0106.differential_eq_gauss S C F hF p v hv e d he hd hp hq] at hV
  have hT := variationSurface_time_phase C F hF p v w (c 1)
  rw [hx, variationPhase, variationPoint_zero, variationPoint_one, zero_smul, add_zero] at hT
  have hterminal : F.curve ⟨p, v⟩ 1 =
      (⟨fiberExponential F p v, fiberDifferential S F p v v⟩ : Phase S) := by
    rw [terminal_velocity C F hF p v hv]
    rfl
  have transfer {x y : M} {a b : TangentSpace S x} {c d : TangentSpace S y}
      (ha : (⟨x, a⟩ : Phase S) = ⟨y, c⟩)
      (hb : (⟨x, b⟩ : Phase S) = ⟨y, d⟩) :
      g.form x a b = g.form y c d := by
    cases ha
    rw [eq_of_heq (Sigma.mk.inj_iff.mp hb).2]
  exact (transfer (hT.trans hterminal) hV).symm.trans (variation_endpoint g C hC F hF p v w hv)

section Normal

variable {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)} {U : Set M}
  (N : Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood C F U)
  (p q : U) (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
  (hq : q.val ∈ d.source)

private theorem log_chart_derivative :
    let D := (tangentStructure S).fiberCoordinates.equiv d hd q hq
    let K := selectedCoordinates S p
    let v := N.log p q
    let h := (N.segment p p.property q q.property).2.1
    ∃ L : Euclidean n →L[ℝ] Euclidean n,
      HasFDerivAt (fun x : Euclidean n => K (N.log p (d.symm ⟨x, mem_univ x⟩)))
        L (d q).val ∧
      ∀ x, castTangent S h (fiberDifferential S F p v (K.symm (L x))) = D.symm x := by
  let D := (tangentStructure S).fiberCoordinates.equiv d hd q hq
  let e := selectedChart S p
  let K := selectedCoordinates S p
  let v := N.log p q
  let h : fiberExponential F p v = q.val := (N.segment p p.property q q.property).2.1
  have hexp_d : fiberExponential F p v ∈ d.source := h ▸ hq
  let x₀ := (d q).val
  let lift : Euclidean n → ModelSpace n .euclidean := fun x => ⟨x, mem_univ x⟩
  have hx₀ : lift x₀ = d q := Subtype.ext rfl
  have hLift : Continuous lift := continuous_id.subtype_mk _
  have hinv : d.symm (lift x₀) = q.val := hx₀ ▸ d.left_inv hq
  have hc : ContinuousAt (fun x => d.symm (lift x)) x₀ :=
    (d.continuousAt_symm (hx₀.symm ▸ d.map_source hq)).comp hLift.continuousAt
  obtain ⟨A, hA, hxA, J, hJ, hEq⟩ :=
    (N.fiberSmooth p p.property).2.2.1 d hd q ⟨q.property, hq⟩
  let logCoord := fun x => K (N.log p (d.symm (lift x)))
  let expCoord := fun x => (d (fiberExponential F p (K.symm x))).val
  have htarget : ∀ᶠ x in 𝓝 x₀, lift x ∈ d.target :=
    hLift.continuousAt.eventually_mem (d.open_target.mem_nhds (hx₀.symm ▸ d.map_source hq))
  have hlogEq : logCoord =ᶠ[𝓝 x₀] J := by
    have he := (show Filter.Tendsto (fun x => d.symm (lift x)) (𝓝 x₀) (𝓝 q.val) by
      simpa only [ContinuousAt, hinv] using hc).eventually hEq
    filter_upwards [he, htarget] with x he hx
    change J (d (d.symm (lift x))).val = logCoord x at he
    rw [d.right_inv hx] at he
    exact he.symm
  have hlog := ((hJ.contDiffAt (hA.mem_nhds hxA)).differentiableAt (by simp)).hasFDerivAt
    |>.congr_of_eventuallyEq hlogEq
  let L := fderiv ℝ J x₀
  have hv := N.timeOne p p.property q q.property
  have hexp : HasFDerivAt expCoord (fderiv ℝ expCoord (K v)) (K v) :=
    fiberDifferential_hasFDerivAt C F N.maximalFamily p v hv
      e.val e.property.1 e.property.2 d hd hexp_d
  have hbase : logCoord x₀ = K v := by simp only [logCoord, hinv, v]
  have hcom : (fun x => expCoord (logCoord x)) =ᶠ[𝓝 x₀] id := by
    have hnear : ∀ᶠ x in 𝓝 x₀, d.symm (lift x) ∈ U :=
      hc.eventually_mem (N.isOpen.mem_nhds (hinv.symm ▸ q.property))
    filter_upwards [hnear, htarget] with x hu hx
    change (d (fiberExponential F p (K.symm (K (N.log p (d.symm (lift x))))))).val = x
    have heq : fiberExponential F p (N.log p (d.symm (lift x))) = d.symm (lift x) :=
      (N.segment p p.property _ hu).2.1
    rw [LinearEquiv.symm_apply_apply, heq, d.right_inv hx]
  have hexp' : HasFDerivAt expCoord (fderiv ℝ expCoord (K v)) (logCoord x₀) := by
    convert hexp using 1
  have hchain := (hexp'.comp x₀ hlog).congr_of_eventuallyEq hcom.symm
  have hlin := hchain.unique (hasFDerivAt_id x₀)
  refine ⟨L, hlog, fun x => D.injective ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  have hcast := ExponentialJacobi.coordinates_cast h d hd hexp_d hq
    (fiberDifferential S F p v (K.symm (L x)))
  have hcoords := Geo0701.C0106.differential_coordinates S C F N.maximalFamily
    p v hv e.val d e.property.1 hd e.property.2 hexp_d (K.symm (L x))
  change _ = fderiv ℝ expCoord (K v) (K (K.symm (L x))) at hcoords
  rw [LinearEquiv.apply_symm_apply] at hcoords
  exact hcast.trans (hcoords.trans
    (congrArg (fun A : Euclidean n →L[ℝ] Euclidean n => A x) hlin))

private theorem cast_pairing (g : PseudoMetric S) {x y : M} (h : x = y)
    (a b : TangentSpace S x) :
    g.form y (castTangent S h a) (castTangent S h b) = g.form x a b := by
  subst y
  rfl

theorem energy : EnergyType.{u} := by
  intro n M _ S g C hC F U N p q
  let v := N.log p q
  let h : fiberExponential F p v = q.val := (N.segment p p.property q q.property).2.1
  have hv := N.timeOne p p.property q q.property
  let Lexp := fiberDifferential S F p v
  have hpair (w : TangentSpace S p.val) :
      g.form q (N.radialVector p q) (castTangent S h (Lexp w)) = g.form p v w :=
    (cast_pairing g h (Lexp v) (Lexp w)).trans (pairing g C hC F N.maximalFamily p v hv w)
  refine ⟨hpair v, ?_⟩
  intro d hd hq
  obtain ⟨L, hL, hinv⟩ := log_chart_derivative N p q d hd hq
  let K := selectedCoordinates S p
  let D := (tangentStructure S).fiberCoordinates.equiv d hd q hq
  let l := fun x : Euclidean n => K (N.log p (d.symm ⟨x, mem_univ x⟩))
  let B := ((g.form p).compl₁₂ K.symm.toLinearMap K.symm.toLinearMap).toContinuousBilinearMap
  change HasFDerivAt l L (d q).val at hL
  have hder := B.hasFDerivAt_of_bilinear hL hL
  have hb : (fun x => B (l x) (l x)) =
      (fun x : Euclidean n => N.logEnergy g p (d.symm ⟨x, mem_univ x⟩)) := by
    funext x
    change g.form p (K.symm (l x)) (K.symm (l x)) = _
    simp only [l, LinearEquiv.symm_apply_apply]
    rfl
  rw [hb] at hder
  convert hder using 1
  apply ContinuousLinearMap.ext
  intro x
  have hl : K.symm (l (d q).val) = v := by
    simp only [l, LinearEquiv.symm_apply_apply]
    rw [show (⟨(d q).val, mem_univ _⟩ : ModelSpace n .euclidean) = d q from Subtype.ext rfl,
      d.left_inv hq]
  rw [two_nsmul, add_apply]
  change g.form q (N.radialVector p q) (D.symm x) +
    g.form q (N.radialVector p q) (D.symm x) =
    g.form p (K.symm (l (d q).val)) (K.symm (L x)) +
      g.form p (K.symm (L x)) (K.symm (l (d q).val))
  have heq : g.form q (N.radialVector p q) (D.symm x) = g.form p v (K.symm (L x)) :=
    (congrArg (g.form q (N.radialVector p q)) (hinv x)).symm.trans (hpair (K.symm (L x)))
  rw [hl, g.symmetric p (K.symm (L x)) v, heq]

theorem log_differential_at_center : LogDifferentialAtCenterType.{u} := by
  intro n M _ S C F U N p d hd hp
  obtain ⟨q, hq, hlog⟩ := N.fiberZero p p.property
  have he := (Geo0701.C0106.zero_section S C F N.maximalFamily p).2
  have hq' : q = p.val := ((N.segment p p.property q hq).2.1).symm.trans (hlog ▸ he)
  subst q
  refine ⟨hlog, ?_⟩
  obtain ⟨L, hL, hinv⟩ := log_chart_derivative N p p d hd hp
  let K := selectedCoordinates S p
  let D := (tangentStructure S).fiberCoordinates.equiv d hd p hp
  have H (v : TangentSpace S p.val) (hv : v = 0) (h : fiberExponential F p v = p.val)
      (w : TangentSpace S p.val) :
      castTangent S h (fiberDifferential S F p v w) = w := by
    subst v
    exact Geo0701.C0106.fiber_differential_zero S C F N.maximalFamily p h w
  have hLeq : L = (D.symm.trans K).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    have hi := (H (N.log p p) hlog _ (K.symm (L x))).symm.trans (hinv x)
    exact (K.apply_symm_apply (L x)).symm.trans (congrArg K hi)
  rwa [← hLeq]

end Normal

end Geo0702.Causal.PseudoGauss
