import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.FrameInterpolation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.FrameCharts
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NormalCoordinates
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GeodesicNaturality
import Batteries.Tactic.OpenPrivate

open scoped Manifold ContDiff Topology Bundle
open Set Bundle Filter
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.FrameInterpolation
open Specs.GeoEleven.IsometryFrames Specs.GeoEleven.NormalCoordinates
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.GeodesicDefs

namespace GeoEleven.FrameInterpolation

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IE" => 𝓘(ℝ, E)
local notation "B" => frameModel E
local notation "TM" => TangentBundle IE M
local notation "Metric" => RiemannianMetricData (M := M) IE
local notation "Conn" => AffineConnectionValue (M := M) IE

open private moving_smooth zero_and_derivative chart_deriv_self from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NormalCoordinates

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] in
private theorem smooth_fixed_fiber (p : M) (L : E →L[ℝ] TangentSpace IE p) :
    ContMDiff IE (IE).tangent ∞ (fun a => (⟨p, L a⟩ : TM)) := by
  intro a
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_const, ?_⟩
  let T := trivializationAt E (TangentSpace IE) p
  change ContMDiffAt IE IE ∞ (fun y => (T (⟨p, L y⟩ : TM)).2) a
  convert ((T.continuousLinearMapAt ℝ p).comp L).contDiff.contMDiff.contMDiffAt using 1
  ext y
  exact (T.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (FiberBundle.mem_baseSet_trivializationAt' p) (L y)).symm

private theorem exp_fiber_derivative (g : Metric) (C : Conn)
    (hC : IsLeviCivitaValue g C) (p : M) (L : E →L[ℝ] TangentSpace IE p) :
    HasMFDerivAt IE IE (fun a => expAt C p (L a)) 0 L := by
  obtain ⟨hdom, hzero, hd⟩ := zero_and_derivative g C hC p
  let A := (tangentSpaceCastModel IE p).toContinuousLinearMap.comp L
  let F : E → M := fun a => expAt C p (L a)
  have h0 : F 0 = p := by simp [F, hzero]
  have hsm : ContMDiffAt IE IE ∞ F 0 := by
    let J : E → TM := fun a => ⟨p, L a⟩
    have hJ := smooth_fixed_fiber p L
    have hj : J 0 ∈ expDomain C := by simpa only [J, map_zero] using hdom
    have hm := moving_smooth C
    exact (contMDiffAt_snd.comp _ ((hm.2 _ hj).contMDiffAt (hm.1.mem_nhds hj))).comp _ (hJ 0)
  have hD : HasFDerivAt (fun a => chartAt E p (F a)) A 0 := by
    have hd' : HasFDerivAt (fun v : E => chartAt E p
        (expAt C p ((tangentSpaceCastModel IE p).symm v))) (ContinuousLinearMap.id ℝ E)
        (A 0) := by simpa only [map_zero] using hd
    have hh := hd'.comp 0 A.hasFDerivAt
    rw [ContinuousLinearMap.id_comp] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards with y
    change chartAt E p (F y) =
      chartAt E p (expAt C p ((tangentSpaceCastModel IE p).symm (A y)))
    simp only [F, A, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have hF := hsm.mdifferentiableAt (by simp)
  have hchart : MDifferentiableAt IE IE (chartAt E p) (F 0) := by
    rw [h0]
    exact (hasMFDerivAt_extChartAt (I := IE) (mem_chart_source E p)).mdifferentiableAt
  have hEq := (hchart.hasMFDerivAt.comp 0 hF.hasMFDerivAt).mfderiv.symm.trans
    hD.hasMFDerivAt.mfderiv
  rw [h0, chart_deriv_self] at hEq
  apply hF.hasMFDerivAt.congr_mfderiv
  exact hEq

omit [T2Space M] [SecondCountableTopology M] in
private theorem smooth_frame_apply {h : IsOpen (frameSet E M)} {W : Set M} {k : M → E}
    (hk : ContMDiffOn IE IE ∞ k W) :
    ContMDiffOn ((B).prod IE) (IE).tangent ∞
      (fun q : frameOpen h × M => (⟨q.1.val.1, q.1.val.2 (k q.2)⟩ : TM))
      (univ ×ˢ W) := by
  have hframes := (GeoEleven.FrameCharts.frameProjection_smooth h).2.1.comp
    (contMDiff_fst : ContMDiff ((B).prod IE) B ∞ (Prod.fst : frameOpen h × M → frameOpen h))
  have hbase := (GeoEleven.FrameCharts.frameProjection_smooth h).1.comp
    (contMDiff_fst : ContMDiff ((B).prod IE) B ∞ (Prod.fst : frameOpen h × M → frameOpen h))
  have harg : ContMDiffOn ((B).prod IE) IE ∞ (fun q : frameOpen h × M => k q.2) (univ ×ˢ W) :=
    hk.comp contMDiffOn_snd (fun _ hq => hq.2)
  have htriv : ContMDiffOn ((B).prod IE) ((IE).prod IE) ∞
      (fun q : frameOpen h × M => (⟨q.1.val.1, k q.2⟩ :
        TotalSpace E (Bundle.Trivial M E))) (univ ×ˢ W) := by
    intro q hq
    rw [contMDiffWithinAt_totalSpace]
    exact ⟨hbase.contMDiffOn q hq, harg q hq⟩
  exact hframes.contMDiffOn.clm_bundle_apply htriv

private theorem exp_natural (g : Metric) (C : Conn) (hC : IsLeviCivitaValue g C)
    (f : isometryGroupValue g) (p : M) (a : TangentSpace IE p)
    (ha : (⟨p, a⟩ : TM) ∈ expDomain C) :
    expAt C (f.val p) (mfderiv IE IE f.val p a) = f.val (expAt C p a) := by
  obtain ⟨hf, heq⟩ := GeoEleven.GeodesicNaturality.exponential hC hC f.val f.property p ⟨a, ha⟩
  have ha' : a ∈ geodesicExpDomainValue C p := ha
  rw [expAt, dite_eq_left hf, expAt, dite_eq_left ha']
  exact heq

/-- A single normal coordinate formula works at any point in a moving
exponential chart based at the input frame's foot point. -/
private theorem interpolateInChart (g : Metric) (C : Conn) (hC : IsLeviCivitaValue g C)
    {h : IsOpen (frameSet E M)} (u : frameOpen h) (x₀ : M)
    (b : PartialDiffeomorph (IE).tangent ((IE).prod IE) TM (M × M) ∞)
    (hsub : b.source ⊆ expDomain C) (hb : EqOn b (movingExp C) b.source)
    (hx₀ : (u.val.1, x₀) ∈ b.target) :
    ∃ (U : Set (frameOpen h)) (V : Set M) (Φ : frameOpen h × M → M),
      IsOpen U ∧ u ∈ U ∧ IsOpen V ∧ x₀ ∈ V ∧ IsInterpolation (g := g) u U V Φ ∧
      (x₀ = u.val.1 → (⟨u.val.1, 0⟩ : TM) ∈ b.source →
        ∀ v ∈ U, spatialJet (fun x => Φ (v, x)) u.val = v.val) := by
  let p := u.val.1
  obtain ⟨e, he⟩ := (u.property : u.val.2.IsInvertible)
  let W : Set M := (fun x => (p, x)) ⁻¹' b.target
  have hW : IsOpen W := b.open_target.preimage (continuous_const.prodMk continuous_id)
  let log : M → TM := fun x => b.symm (p, x)
  have hlog : ContMDiffOn IE (IE).tangent ∞ log W :=
    b.symm.contMDiffOn.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hx => hx)
  have hsource {x} (hx : x ∈ W) : log x ∈ b.source := b.map_target hx
  have hcoords {x} (hx : x ∈ W) : movingExp C (log x) = (p, x) :=
    (hb (hsource hx)).symm.trans (b.right_inv hx)
  have hbase {x} (hx : x ∈ W) : (log x).1 = p := congrArg Prod.fst (hcoords hx)
  let T := trivializationAt E (TangentSpace IE) p
  have hpT : p ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let L := T.continuousLinearEquivAt ℝ p hpT
  let k : M → E := fun x => e.symm (L.symm (T (log x)).2)
  have hk : ContMDiffOn IE IE ∞ k W := by
    have hT : MapsTo log W T.source := fun x hx => by
      rw [T.mem_source, hbase hx]
      exact hpT
    let K : E →L[ℝ] E := e.symm.toContinuousLinearMap.comp L.symm.toContinuousLinearMap
    exact (K.contDiff.contMDiff : ContMDiff IE IE ∞ K).comp_contMDiffOn
      ((contMDiff_snd : ContMDiff ((IE).prod IE) IE ∞ (Prod.snd : M × E → E)).comp_contMDiffOn
        (T.contMDiffOn.comp hlog hT))
  have hlog_apply {x} (hx : x ∈ W) : (⟨p, u.val.2 (k x)⟩ : TM) = log x := by
    generalize hz : log x = z
    have hzp : z.1 = p := hz ▸ hbase hx
    cases z with
    | mk q a =>
      change q = p at hzp
      subst q
      change (⟨p, u.val.2 (e.symm (L.symm (T (log x)).2))⟩ : TM) = ⟨p, a⟩
      rw [hz, ← he]
      change (⟨p, e (e.symm (L.symm (T (⟨p, a⟩ : TM)).2))⟩ : TM) = ⟨p, a⟩
      rw [e.apply_symm_apply, ← T.continuousLinearMapAt_apply_of_mem (R := ℝ) hpT a,
        ← T.coe_continuousLinearEquivAt_eq' (R := ℝ) hpT]
      exact congrArg (fun a => (⟨p, a⟩ : TM)) (L.symm_apply_apply a)
  let w : frameOpen h × M → TM := fun q => ⟨q.1.val.1, q.1.val.2 (k q.2)⟩
  have hw := smooth_frame_apply (h := h) hk
  have hD := moving_smooth C
  let S := (univ ×ˢ W) ∩ w ⁻¹' expDomain C
  have hS : IsOpen S := hw.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hW) hD.1
  have hux : (u, x₀) ∈ S := by
    refine ⟨⟨mem_univ _, hx₀⟩, ?_⟩
    change (⟨p, u.val.2 (k x₀)⟩ : TM) ∈ expDomain C
    rw [hlog_apply hx₀]
    exact hsub (hsource hx₀)
  obtain ⟨U, V, hU, hu, hV, hx, hUV⟩ := mem_nhds_prod_iff'.mp (hS.mem_nhds hux)
  have hVW : V ⊆ W := fun x hx => (hUV (show (u, x) ∈ U ×ˢ V from ⟨hu, hx⟩)).1.2
  let Φ : frameOpen h × M → M := fun q => (movingExp C (w q)).2
  have hΦ : ContMDiffOn ((B).prod IE) IE ∞ Φ (U ×ˢ V) :=
    (contMDiff_snd : ContMDiff ((IE).prod IE) IE ∞ (Prod.snd : M × M → M)).comp_contMDiffOn
      (hD.2.comp (hw.mono (fun _ hz => (hUV hz).1)) (fun _ hz => (hUV hz).2))
  have hId : ∀ x ∈ V, Φ (u, x) = x := by
    intro x hx
    change (movingExp C (⟨p, u.val.2 (k x)⟩ : TM)).2 = x
    rw [hlog_apply (hVW hx), hcoords (hVW hx)]
  refine ⟨U, V, Φ, hU, hu, hV, hx, ⟨hΦ, hId, ?_⟩, ?_⟩
  · intro f v hv _ x hx
    have hdom : (⟨p, u.val.2 (k x)⟩ : TM) ∈ expDomain C := by
      rw [hlog_apply (hVW hx)]
      exact hsub (hsource (hVW hx))
    have heq := exp_natural g C hC f p (u.val.2 (k x)) hdom
    have hv' : w (v, x) = (⟨f.val p, mfderiv IE IE f.val p (u.val.2 (k x))⟩ : TM) :=
      congrArg (fun v : FrameHom E M => (⟨v.1, v.2 (k x)⟩ : TM)) hv
    change (movingExp C (w (v, x))).2 = f.val x
    rw [hv']
    exact heq.trans (congrArg f.val (hId x hx))
  · intro hxp hzero v hv
    subst x₀
    let F : E → M := fun a => expAt C p (u.val.2 a)
    let G : E → M := fun a => expAt C v.val.1 (v.val.2 a)
    let j : E → TM := fun a => ⟨p, u.val.2 a⟩
    have hF := exp_fiber_derivative g C hC p u.val.2
    have hG := exp_fiber_derivative g C hC v.val.1 v.val.2
    change HasMFDerivAt IE IE F 0 u.val.2 at hF
    change HasMFDerivAt IE IE G 0 v.val.2 at hG
    have hF₀ : F 0 = p := by simp [F, (zero_and_derivative g C hC p).2.1]
    have hG₀ : G 0 = v.val.1 := by simp [G, (zero_and_derivative g C hC v.val.1).2.1]
    have hnear : (fun a => Φ (v, F a)) =ᶠ[𝓝 0] G := by
      have hJ : ContinuousAt j 0 := (smooth_fixed_fiber p u.val.2).continuous.continuousAt
      have hJ₀ : j 0 ∈ b.source := by simpa only [j, map_zero] using hzero
      have hFV : ∀ᶠ a in 𝓝 0, F a ∈ V :=
        hF.continuousAt (hV.mem_nhds (by rw [hF₀]; exact hx))
      filter_upwards [hJ (b.open_source.mem_nhds hJ₀), hFV] with a ha haV
      have hba : b (j a) = (p, F a) := hb ha
      have hla : log (F a) = j a := by
        change b.symm (p, F a) = j a
        rw [← hba]
        exact b.left_inv ha
      have hk' : k (F a) = a := by
        have ht := hlog_apply (hVW haV)
        rw [hla] at ht
        have ht' : u.val.2 (k (F a)) = u.val.2 a := by
          injection ht
        exact e.injective (by simpa only [← he, ContinuousLinearEquiv.coe_coe] using ht')
      change expAt C v.val.1 (v.val.2 (k (F a))) = G a
      rw [hk']
    have hval : Φ (v, p) = v.val.1 := by
      simpa only [hF₀, hG₀] using hnear.self_of_nhds
    have hs : MDifferentiableAt IE IE (fun x => Φ (v, x)) p := by
      have hvp : (v, p) ∈ U ×ˢ V := ⟨hv, hx⟩
      exact (((hΦ _ hvp).contMDiffAt ((hU.prod hV).mem_nhds hvp)).comp p
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have hs' : MDifferentiableAt IE IE (fun x => Φ (v, x)) (F 0) := by rwa [hF₀]
    have hcomp := HasMFDerivAt.comp 0 hs'.hasMFDerivAt hF
    have hG' : HasMFDerivAt IE IE ((fun x => Φ (v, x)) ∘ F) 0 v.val.2 :=
      hG.congr_of_eventuallyEq_abuse hnear
    have hEq := hcomp.mfderiv.symm.trans hG'.mfderiv
    apply Bundle.TotalSpace.ext hval
    apply heq_of_eq
    change (mfderiv IE IE (fun x => Φ (v, x)) p).comp u.val.2 = v.val.2
    rwa [hF₀] at hEq

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold IE ∞ M] in
private theorem jet_congr (a : FrameHom E M) {f k : M → M}
    (he : f =ᶠ[𝓝 a.1] k) : spatialJet f a = spatialJet k a := by
  apply Bundle.TotalSpace.ext he.self_of_nhds
  apply heq_of_eq
  change (mfderiv IE IE f a.1).comp a.2 = (mfderiv IE IE k a.1).comp a.2
  exact congrArg (fun D : E →L[ℝ] E => D.comp a.2) he.mfderiv_eq

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold IE ∞ M] in
private theorem jet_id (a : FrameHom E M) : spatialJet id a = a := by
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [spatialJet, mfderiv_id]; rfl))

private theorem smooth_jet_at {h : IsOpen (frameSet E M)} {Φ : frameOpen h × M → M}
    {v : frameOpen h} (a : FrameHom E M)
    (hf : ContMDiffAt ((B).prod IE) IE ∞ Φ (v, a.1)) :
    ContMDiffAt B B ∞ (fun v' => spatialJet (fun x => Φ (v', x)) a) v := by
  let J : frameOpen h → FrameHom E M := fun v' => spatialJet (fun x => Φ (v', x)) a
  let T := trivializationAt E (TangentSpace IE) a.1
  have hT := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace IE) a.1
  have hinc : ContMDiffAt B ((B).prod IE) ∞ (fun v' : frameOpen h => (v', a.1)) v :=
    contMDiffAt_id.prodMk contMDiffAt_const
  change ContMDiffAt B B ∞ J v
  rw [contMDiffAt_hom_bundle J]
  refine ⟨?_, ?_⟩
  · change ContMDiffAt B IE ∞ (fun v' => Φ (v', a.1)) v
    exact hf.comp v hinc
  · let : IsManifold B ∞ (frameOpen h) := (GeoEleven.FrameCharts.frameGeometry h).1
    have hd := ContMDiffAt.mfderiv (fun (v' : frameOpen h) (y : M) => Φ (v', y))
      (fun _ => a.1) hf (contMDiffAt_const (I := B)) (m := ∞) (by simp)
    let L := T.continuousLinearEquivAt ℝ a.1 hT
    apply (hd.clm_comp (contMDiffAt_const (c := L.toContinuousLinearMap.comp a.2))).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro v'
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.symmL_trivialization]
    have heq : T.symmL ℝ a.1 = L.symm.toContinuousLinearMap :=
      (T.symm_continuousLinearEquivAt_eq' hT).symm
    change _ = (_ : E →L[ℝ] E)
    rw [show (trivializationAt E (TangentSpace IE) a.1).symmL ℝ a.1 =
      L.symm.toContinuousLinearMap from heq]
    ext x
    simp only [J, spatialJet, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    rfl

/-- Compose the next normal-coordinate formula with the value and spatial
differential of an interpolant already constructed near its new center. -/
private theorem extendInterpolation {g : Metric} {h : IsOpen (frameSet E M)}
    {u a : frameOpen h}
    {U : Set (frameOpen h)} {V : Set M} {Φ : frameOpen h × M → M}
    (hU : IsOpen U) (hu : u ∈ U) (hV : IsOpen V) (ha : a.val.1 ∈ V)
    (hΦ : IsInterpolation (g := g) u U V Φ)
    {U' : Set (frameOpen h)} {V' : Set M} {Ψ : frameOpen h × M → M}
    (hU' : IsOpen U') (ha' : a ∈ U')
    (hΨ : IsInterpolation (g := g) a U' V' Ψ) :
    ∃ (U'' : Set (frameOpen h)) (Φ' : frameOpen h × M → M),
      IsOpen U'' ∧ u ∈ U'' ∧ IsInterpolation (g := g) u U'' V' Φ' := by
  classical
  let J : frameOpen h → FrameHom E M := fun v => spatialJet (fun y => Φ (v, y)) a.val
  have hJet {v : frameOpen h} (hv : v ∈ U) : ContMDiffAt B B ∞ J v :=
    smooth_jet_at a.val ((hΦ.1 (v, a.val.1) ⟨hv, ha⟩).contMDiffAt
      ((hU.prod hV).mem_nhds ⟨hv, ha⟩))
  have hJu : J u = a.val := by
    rw [show J u = spatialJet id a.val from jet_congr a.val (eventually_of_mem
      (hV.mem_nhds ha) hΦ.2.1), jet_id]
  let K : frameOpen h → frameOpen h := fun v =>
    if hv : J v ∈ frameSet E M then ⟨J v, hv⟩ else a
  have hKu : K u = a := by
    have ha'' : J u ∈ frameSet E M := hJu ▸ a.property
    exact Subtype.ext (by simpa only [K, dite_eq_left ha''] using hJu)
  let D := U ∩ J ⁻¹' frameSet E M
  have hD : IsOpen D :=
    ContinuousOn.isOpen_inter_preimage (s := U) (f := J)
      (fun _ hv => (hJet hv).continuousAt.continuousWithinAt) hU h
  have hDu : u ∈ D := ⟨hu, show J u ∈ frameSet E M by rw [hJu]; exact a.property⟩
  have hK {v} (hv : v ∈ D) : ContMDiffAt B B ∞ K v := by
    apply (ContMDiffAt.subtypeVal_comp_iff (frameOpen h) _ _).mp
    apply (hJet hv.1).congr_of_eventuallyEq
    filter_upwards [hD.mem_nhds hv] with z hz
    show (K z).val = J z
    exact congrArg Subtype.val (dite_eq_left hz.2)
  let U'' := D ∩ K ⁻¹' U'
  have hU'' : IsOpen U'' :=
    ContinuousOn.isOpen_inter_preimage (s := D) (f := K)
      (fun _ hv => (hK hv).continuousAt.continuousWithinAt) hD hU'
  have hu'' : u ∈ U'' := ⟨hDu, show K u ∈ U' by rwa [hKu]⟩
  let Ξ : frameOpen h × M → M := fun z => Ψ (K z.1, z.2)
  refine ⟨U'', Ξ, hU'', hu'', ⟨?_, ?_, ?_⟩⟩
  · have hmapping : MapsTo (fun z : frameOpen h × M => (K z.1, z.2))
        (U'' ×ˢ V') (U' ×ˢ V') := fun _ ht => ⟨ht.1.2, ht.2⟩
    intro z hz
    have hm : (K z.1, z.2) ∈ U' ×ˢ V' := ⟨hz.1.2, hz.2⟩
    exact (hΨ.1 _ hm).comp z
      (((hK hz.1.1).comp z contMDiffAt_fst).prodMk contMDiffAt_snd).contMDiffWithinAt
      hmapping
  · intro y hy
    change Ψ (K u, y) = y
    rw [hKu, hΨ.2.1 y hy]
  · intro f v hv hv'' y hy
    have hvU : v ∈ U := hv''.1.1
    have he : (fun z => Φ (v, z)) =ᶠ[𝓝 a.val.1] f.val := eventually_of_mem
      (hV.mem_nhds ha) (hΦ.2.2 f v hv hvU)
    have hKv : (K v).val = spatialJet f.val a.val := by
      rw [show (K v).val = J v from congrArg Subtype.val (dite_eq_left hv''.1.2)]
      exact jet_congr a.val he
    exact hΨ.2.2 f (K v) hKv hv''.2 y hy

/-- A frame near the reference frame determines a smooth local family at any
spatial point, realizing the prescribed first jet at the reference base. -/
theorem localInterpolation : localInterpolationType := by
  intro E M _ _ _ _ _ _ _ _ _ g h u x₀
  obtain ⟨C, hC, _⟩ := GeoEleven.LeviCivitaBasic.existsUnique g
  obtain ⟨b, _, _, _, _, _, hz, hbp, hsub, hb, _⟩ :=
    GeoEleven.NormalCoordinates.movingInverse g C hC u.val.1
  have hp : (u.val.1, u.val.1) ∈ b.target := hbp ▸ b.map_source hz
  obtain ⟨U, V, Φ, hU, hu, hV, hpV, hΦ, hj⟩ := interpolateInChart g C hC u u.val.1 b hsub hb hp
  by_cases he : x₀ = u.val.1
  · subst x₀
    exact ⟨U, V, Φ, hU, hu, hV, hpV, hΦ, fun _ => hj rfl hz⟩
  let Good : Set M := {x | ∃ (U : Set (frameOpen h)) (V : Set M) (Ψ : frameOpen h × M → M),
    IsOpen U ∧ u ∈ U ∧ IsOpen V ∧ x ∈ V ∧ IsInterpolation (g := g) u U V Ψ}
  have hpGood : u.val.1 ∈ Good := ⟨U, V, Φ, hU, hu, hV, hpV, hΦ⟩
  have ho : IsOpen Good := isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨A, W, Ψ, hA, huA, hW, hxW, hΨ⟩ := hx
    exact mem_of_superset (hW.mem_nhds hxW) (fun y hy => ⟨A, W, Ψ, hA, huA, hW, hy, hΨ⟩)
  -- A moving normal chart at a closure point reaches it from a nearby good center.
  have hc : IsClosed Good := by
    apply closure_subset_iff_isClosed.mp
    intro x hx
    obtain ⟨d, _, _, _, _, _, hd0, hdx, hdsub, hd, _⟩ :=
      GeoEleven.NormalCoordinates.movingInverse g C hC x
    have hxx : (x, x) ∈ d.target := hdx ▸ d.map_source hd0
    let W := (fun y : M => (y, x)) ⁻¹' d.target
    have hW : IsOpen W := d.open_target.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨y, hyW, hy⟩ := mem_closure_iff.mp hx W hW hxx
    obtain ⟨A, N, Ψ, hA, huA, hN, hyN, hΨ⟩ := hy
    let T := trivializationAt E (TangentSpace 𝓘(ℝ, E)) y
    let L := T.continuousLinearEquivAt ℝ y (FiberBundle.mem_baseSet_trivializationAt' y)
    let a : frameOpen h := ⟨(⟨y, L.symm.toContinuousLinearMap⟩ : FrameHom E M),
      ContinuousLinearMap.isInvertible_equiv (f := L.symm)⟩
    obtain ⟨A', N', Ψ', hA', ha', hN', hxN', hΨ', _⟩ :=
      interpolateInChart g C hC a x d hdsub hd hyW
    obtain ⟨A'', Ξ, hA'', hu'', hΞ⟩ :=
      extendInterpolation hA huA hN hyN hΨ hA' ha' hΨ'
    exact ⟨A'', N', Ξ, hA'', hu'', hN', hxN', hΞ⟩
  have hAll := IsClopen.eq_univ ⟨hc, ho⟩ ⟨u.val.1, hpGood⟩
  have hx : x₀ ∈ Good := hAll ▸ mem_univ _
  obtain ⟨A, W, Ψ, hA, huA, hW, hxW, hΨ⟩ := hx
  exact ⟨A, W, Ψ, hA, huA, hW, hxW, hΨ, fun hxp => (he hxp).elim⟩

end
end GeoEleven.FrameInterpolation
