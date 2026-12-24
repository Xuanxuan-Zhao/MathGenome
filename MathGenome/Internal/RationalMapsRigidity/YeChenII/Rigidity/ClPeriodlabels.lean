import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClPeriodlabels
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClNeutral
import Mathlib.Topology.UniformSpace.CompactConvergence
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Metric Function D12Complex
open scoped Topology unitInterval

namespace YeChenII

open DiskSpec (S)
open RatdefsSpec (Rat ratIterate)
open ClBallSpec (ParameterBall)
open ClParamdefsSpec (ParameterSpace)
open ClRootcoverSpec (IsRootLabel)
open ClPeriodlabelsSpec

open private continuous_isRootLabel rootChart rootChart_equiv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRootcover
open private chordalTopology ratUniformInducing from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Params

private abbrev chartParam {d : ℕ} (B : ParameterBall d) (t : B.ball) :
    ClParamdefsSpec.rationalChartDomain B.chart :=
  ⟨t.val, B.ball_subset_chart t.property⟩

private theorem fixedWeightPositive {d m : ℕ} (B : ParameterBall d)
    (hm : 0 < m) (t : B.ball) (z : S) :
    0 < ClRootsSpec.fixedWeight B.chart m t.val z ↔ ratIterate (B.rat t) m z = z :=
  ((fixedRootVariation B.degree_ge_two hm B.chart).2.2 (chartParam B t) z).1

private theorem fixedWeightSimple {d m : ℕ} (B : ParameterBall d) (hm : 0 < m)
    (t : ParameterSpace (2 * d + 1)) (ht : t ∈ B.ball) (z : S)
    (hz : 0 < ClRootsSpec.fixedWeight B.chart m t z) :
    ClRootsSpec.fixedWeight B.chart m t z = 1 := by
  let b : B.ball := ⟨t, ht⟩
  have hle : ¬ 1 < ClRootsSpec.fixedWeight B.chart m t z := by
    intro h
    have hmul := (((fixedRootVariation B.degree_ge_two hm B.chart).2.2
      (chartParam B b) z).2.mp h).2
    have hfix := (fixedWeightPositive B hm b z).mp hz
    change ClDivisorSpec.fixedPointMultiplier (ratIterate (B.rat b) m) z = 1 at hmul
    exact parameterBall_noNeutral B b m hm z hfix (show ‖ClDivisorSpec.fixedPointMultiplier
      (ratIterate (B.rat b) m) z‖ = 1 by rw [hmul, norm_one])
  omega

private theorem fixedLabels {d m : ℕ} (B : ParameterBall d) (hm : 0 < m) (t₀ : B.ball) :
    ∃ g : ReturnPoints B t₀ m → B.ball → S,
      (∀ x, IsRootLabel (U := B.ball)
        (fun t z => ∀ ht : t ∈ B.ball, ratIterate (B.rat ⟨t, ht⟩) m z = z)
        (g x) ∧ g x t₀ = x.val) ∧
      ∀ t, Injective (fun x => g x t) ∧
        ∀ z, ratIterate (B.rat t) m z = z → ∃ x, g x t = z := by
  let R := ClRootsSpec.rootRelation (ClRootsSpec.fixedWeight B.chart m)
  obtain ⟨g, ⟨hg, hbij⟩, _⟩ := (fixedRootVariation B.degree_ge_two hm B.chart).2.1.2.2
    B.center B.radius B.ball_subset_chart (fixedWeightSimple B hm) t₀
  let toRoot (x : ReturnPoints B t₀ m) : {z : S // R t₀.val z} :=
    ⟨x.val, (fixedWeightPositive B hm t₀ x.val).mpr x.property⟩
  refine ⟨fun x => g (toRoot x), ?_, ?_⟩
  · intro x
    refine ⟨⟨?_, (hg (toRoot x)).1.2⟩, (hg (toRoot x)).2⟩
    intro t ht
    exact (fixedWeightPositive B hm t _).mp ((hg (toRoot x)).1.1 t)
  · intro t
    refine ⟨fun x y hxy => Subtype.ext (congrArg (fun w : {z : S // R t₀.val z} => w.val) ((hbij t).1 hxy)), ?_⟩
    intro z hz
    obtain ⟨w, hw⟩ := (hbij t).2 z ((fixedWeightPositive B hm t z).mpr hz)
    exact ⟨⟨w.val, (fixedWeightPositive B hm t₀ w.val).mp w.property⟩, hw⟩

set_option maxHeartbeats 500000 in
/-- Two continuous sections of a simple return equation that meet agree on the ball. -/
private theorem fixedSectionsEqual {d m : ℕ} (B : ParameterBall d) (hm : 0 < m)
    {f g : B.ball → S} (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ t, ratIterate (B.rat t) m (f t) = f t)
    (hG : ∀ t, ratIterate (B.rat t) m (g t) = g t)
    {a : B.ball} (ha : f a = g a) (b : B.ball) : f b = g b := by
  let R := ClRootsSpec.rootRelation (ClRootsSpec.fixedWeight B.chart m)
  have hball : IsOpen B.ball := isOpen_ball
  obtain ⟨_, _, _, _, lift⟩ := (fixedRootVariation B.degree_ge_two hm B.chart).2.1.2.1
    B.ball hball B.ball_subset_chart (fixedWeightSimple B hm)
  let : PathConnectedSpace B.ball := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_ball B.center B.radius).isPathConnected ⟨a.val, a.property⟩)
  let γ := PathConnectedSpace.somePath a b
  let u : C(I, S) := ⟨fun s => f (γ s), hf.comp γ.continuous⟩
  let v : C(I, S) := ⟨fun s => g (γ s), hg.comp γ.continuous⟩
  have haRoot : R a.val (f a) := (fixedWeightPositive B hm a _).mpr (hF a)
  have hstart : R (γ.toContinuousMap 0).val (f a) := by
    simpa only [Path.coe_toContinuousMap, γ.source] using haRoot
  obtain ⟨p, _, huniq⟩ := lift γ.toContinuousMap (f a) hstart
  have hu : u = p := huniq u ⟨by simp [u], fun s =>
    (fixedWeightPositive B hm (γ s) _).mpr (hF (γ s))⟩
  have hv : v = p := huniq v ⟨by simpa [v] using ha.symm, fun s =>
    (fixedWeightPositive B hm (γ s) _).mpr (hG (γ s))⟩
  simpa only [u, v, ContinuousMap.coe_mk, γ.target] using
    congrArg (fun k : C(I, S) => k 1) (hu.trans hv.symm)

private theorem ratEvaluationContinuous {d : ℕ} (B : ParameterBall d) :
    Continuous (fun p : B.ball × S => (B.rat p.1).val p.2) := by
  let : TopologicalSpace (Rat d) := RatdefsSpec.ratTopology d
  have hr : Continuous B.rat :=
    ((rat_coefficient_charts B.degree_ge_two).2.1 B.chart).continuous.comp
      (continuous_subtype_val.subtype_mk fun t => B.ball_subset_chart t.property)
  have hc (f : Rat d) : Continuous f.val :=
    continuous_iff_continuousAt.mpr fun z => (rat_holomorphic f).2 z (mem_univ z) |>.1
  let originalTopology : TopologicalSpace S := inferInstance
  have htop : RatdefsSpec.chordalMetric.toUniformSpace.toTopologicalSpace = originalTopology :=
    chordalTopology
  have hcompact : @CompactSpace S originalTopology := inferInstance
  let := RatdefsSpec.chordalMetric
  let : TopologicalSpace S := RatdefsSpec.chordalMetric.toUniformSpace.toTopologicalSpace
  have hc' (f : Rat d) : Continuous f.val :=
    (congrArg (fun T => @Continuous S S T T f.val) htop).mpr (hc f)
  let : CompactSpace S := (congrArg (fun T => @CompactSpace S T) htop).mpr hcompact
  let F : B.ball → C(S, S) := fun t => ⟨(B.rat t).val, hc' _⟩
  have hF : Continuous F := (ContinuousMap.continuous_iff_continuous_uniformFun F).mpr
    ((ratUniformInducing d).continuous.comp hr)
  have he : Continuous (fun p : B.ball × S => (B.rat p.1).val p.2) :=
    (hF.comp continuous_fst).eval continuous_snd
  exact (congrArg (fun T : TopologicalSpace S =>
    letI := T
    Continuous (fun p : B.ball × S => (B.rat p.1).val p.2)) htop).mp he

set_option maxHeartbeats 1000000 in
theorem periodicRootLabels : periodicRootLabels_type := by
  classical
  intro d B t₀
  choose g hg hbij using fun m hm => fixedLabels (m := m) B hm t₀
  have hc m hm x : Continuous (g m hm x) := continuous_isRootLabel (hg m hm x).1
  have hfix m hm x (t : B.ball) : ratIterate (B.rat t) m (g m hm x t) = g m hm x t :=
    (hg m hm x).1.1 t t.property
  have hmeet m n hm hn (x : ReturnPoints B t₀ m) (y : ReturnPoints B t₀ n)
      (a b : B.ball) (he : g m hm x a = g n hn y a) :
      g m hm x b = g n hn y b := by
    apply fixedSectionsEqual B (m := m * n) (Nat.mul_pos hm hn)
      (hc m hm x) (hc n hn y) _ _ he b
    · intro t
      exact IsPeriodicPt.mul_const (hfix m hm x t) n
    · intro t
      exact IsPeriodicPt.const_mul (hfix n hn y t) m
  have hcoinc m n hm hn (x : ReturnPoints B t₀ m) (y : ReturnPoints B t₀ n) t :
      g m hm x t = g n hn y t ↔ x.val = y.val := by
    constructor
    · intro h
      simpa only [(hg m hm x).2, (hg n hn y).2] using hmeet m n hm hn x y t t₀ h
    · intro h
      apply hmeet m n hm hn x y t₀ t
      simpa only [(hg m hm x).2, (hg n hn y).2] using h
  have hret m hm (x : ReturnPoints B t₀ m) t n (hn : 0 < n) :
      ratIterate (B.rat t) n (g m hm x t) = g m hm x t ↔
        ratIterate (B.rat t₀) n x.val = x.val := by
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (hbij n hn t).2 _ h
      have he := (hcoinc m n hm hn x y t).mp hy.symm
      rw [he]
      exact y.property
    · intro h
      let y : ReturnPoints B t₀ n := ⟨x.val, h⟩
      rw [(hcoinc m n hm hn x y t).mpr rfl]
      exact hfix n hn y t
  refine ⟨g, hg, hbij, hcoinc, ?_, ?_⟩
  · intro m hm x t n
    constructor
    · rintro ⟨hn, h, hmin⟩
      exact ⟨hn, (hret m hm x t n hn).mp h, fun k hk hkn =>
        (hret m hm x t k hk).mpr.mt (hmin k hk hkn)⟩
    · rintro ⟨hn, h, hmin⟩
      exact ⟨hn, (hret m hm x t n hn).mpr h, fun k hk hkn =>
        (hret m hm x t k hk).mp.mt (hmin k hk hkn)⟩
  · intro m hm x y hxy t
    let F (s : B.ball) : S := (B.rat s).val (g m hm x s)
    have hF : Continuous F :=
      (ratEvaluationContinuous B).comp (f := fun s => (s, g m hm x s))
        (continuous_id.prodMk (hc m hm x))
    have hFfix (s : B.ball) : ratIterate (B.rat s) m (F s) = F s :=
      IsPeriodicPt.apply (hfix m hm x s)
    have hbase : F t₀ = g m hm y t₀ :=
      (congrArg (B.rat t₀).val (hg m hm x).2).trans (hxy.trans (hg m hm y).2.symm)
    exact fixedSectionsEqual B hm hF (hc m hm y) hFfix (hfix m hm y) hbase t

open private jointReturnInChart derivativeInReturnChart multiplierNorm returnNorm_on_orbit
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClNeutral
open private holomorphicCoordinateDerivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWeighted

private theorem continuousReturnNorm {d m : ℕ} (B : ParameterBall d) {g : B.ball → S}
    (hg : Continuous g) (hfix : ∀ t, ratIterate (B.rat t) m (g t) = g t) :
    Continuous (fun t => ‖ClDivisorSpec.fixedPointMultiplier (ratIterate (B.rat t) m) (g t)‖) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  let c := DegreeDefsSpec.degreeCoordinate (g t₀)
  let e := rootChart c
  have he : e.toPartialEquiv = sphereCoordinate c := rootChart_equiv c
  have hsrc : g t₀ ∈ e.source := by
    rw [he]
    exact Germs.chart_valid .sphere (g t₀)
  have hinput : ratIterate (B.rat t₀) m ((sphereCoordinate c).symm (e (g t₀))) ∈
      (sphereCoordinate c).source := by
    rw [← he]
    change ratIterate (B.rat t₀) m (e.symm (e (g t₀))) ∈ e.source
    rwa [e.left_inv hsrc, hfix]
  obtain ⟨U, V, G, hU, hV, htU, hzV, _, hG, hcoord⟩ :=
    jointReturnInChart (le_trans (by decide : 1 ≤ 2) B.degree_ge_two)
      B.chart m c (chartParam B t₀) (e (g t₀)) hinput
  have hparam : ContinuousAt (fun t : B.ball => t.val) t₀ := continuous_subtype_val.continuousAt
  have hroot : ContinuousAt (fun t => e (g t)) t₀ :=
    (e.continuousAt hsrc).comp hg.continuousAt
  have hD : ContinuousAt (fun t : B.ball => deriv (G t.val) (e (g t))) t₀ :=
    ((holomorphicCoordinateDerivative hU hV hG).continuousOn.continuousAt
      ((hU.prod hV).mem_nhds (show (t₀.val, e (g t₀)) ∈ U ×ˢ V from ⟨htU, hzV⟩))).comp (f := fun t : B.ball => (t.val, e (g t)))
        (hparam.prodMk hroot)
  refine hD.norm.congr ?_
  filter_upwards [hparam.eventually (hU.mem_nhds htU), hroot.eventually (hV.mem_nhds hzV),
    hg.continuousAt.eventually (e.open_source.mem_nhds hsrc)] with t htU' hzV' hsrc'
  have hinv : (sphereCoordinate c).symm (e (g t)) = g t := by
    rw [← he]
    exact e.left_inv hsrc'
  have hfixed : ratIterate (B.rat t) m ((sphereCoordinate c).symm (e (g t))) =
      (sphereCoordinate c).symm (e (g t)) := by rw [hinv, hfix]
  have heq := derivativeInReturnChart (B.rat t) c hV hzV'
    (fun v hv => (hcoord (chartParam B t) htU' v hv).2) hfixed
  rwa [hinv] at heq

private theorem repellingReturnIff {d m : ℕ} (B : ParameterBall d) (hm : 0 < m)
    {g : B.ball → S} (hg : Continuous g) (hfix : ∀ t, ratIterate (B.rat t) m (g t) = g t)
    (a b : B.ball) :
    (1 < ‖ClDivisorSpec.fixedPointMultiplier (ratIterate (B.rat a) m) (g a)‖) ↔
      (1 < ‖ClDivisorSpec.fixedPointMultiplier (ratIterate (B.rat b) m) (g b)‖) := by
  let M (t : B.ball) := ‖ClDivisorSpec.fixedPointMultiplier (ratIterate (B.rat t) m) (g t)‖
  have hM : Continuous M := continuousReturnNorm B hg hfix
  let : PreconnectedSpace B.ball :=
    Subtype.preconnectedSpace (convex_ball B.center B.radius).isPreconnected
  have forward (s t : B.ball) (hs : 1 < M s) : 1 < M t := by
    by_contra! ht
    obtain ⟨u, hu⟩ := intermediate_value_univ t s hM (show 1 ∈ Icc (M t) (M s) from ⟨ht, hs.le⟩)
    exact parameterBall_noNeutral B u m hm _ (hfix u) hu
  exact ⟨forward a b, forward b a⟩

private theorem mapsTo_repellingPeriodicPoints {d : ℕ} (f : Rat d) :
    MapsTo f.val (repellingPeriodicPoints f) (repellingPeriodicPoints f) := by
  rintro x ⟨m, hp, hr⟩
  have hx : IsPeriodicPt f.val m x := hp.2.1
  have hy : IsPeriodicPt f.val m (f.val x) := hx.apply
  have he : HasExactPeriod f (f.val x) m := by
    refine ⟨hp.1, hy, ?_⟩
    intro k hk hkm h
    apply hp.2.2 k hk hkm
    have h' : IsPeriodicPt f.val k (f.val^[1] x) := h
    exact isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate
      (mk_mem_periodicPts hp.1 hx) h'
  refine ⟨m, he, ?_⟩
  rw [multiplierNorm hy, returnNorm_on_orbit f hp.1 hx (i := 1) (by rw [iterate_one]),
    ← multiplierNorm hx]
  exact hr

theorem repellingPeriodicMotion : repellingPeriodicMotion_type := by
  classical
  intro d B t₀ E
  obtain ⟨g, hg, hbij, hcoinc, hexact, haction⟩ := periodicRootLabels B t₀
  let m (x : E) := x.property.choose
  have hm (x : E) : HasExactPeriod (B.rat t₀) x.val (m x) := x.property.choose_spec.1
  let xRoot (x : E) : ReturnPoints B t₀ (m x) := ⟨x.val, (hm x).2.1⟩
  let h (t : ParameterSpace (2 * d + 1)) (x : E) : S :=
    if ht : t ∈ B.ball then g (m x) (hm x).1 (xRoot x) ⟨t, ht⟩ else sphereInfty
  have hball (t : B.ball) (x : E) : h t.val x = g (m x) (hm x).1 (xRoot x) t :=
    dite_eq_left t.property
  have hrep (n : ℕ) (hn : 0 < n) (x : ReturnPoints B t₀ n) (t : B.ball) :
      (1 < ‖ClDivisorSpec.fixedPointMultiplier (ratIterate (B.rat t₀) n) x.val‖) ↔
      (1 < ‖ClDivisorSpec.fixedPointMultiplier (ratIterate (B.rat t) n) (g n hn x t)‖) := by
    have he := repellingReturnIff B hn (continuous_isRootLabel (hg n hn x).1)
      (fun s => (hg n hn x).1.1 s s.property) t₀ t
    rwa [(hg n hn x).2] at he
  let hf : MapsTo (B.rat t₀).val E E := mapsTo_repellingPeriodicPoints _
  refine ⟨h, hf, ⟨t₀.property, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht x y hxy
    let b : B.ball := ⟨t, ht⟩
    change h b.val x = h b.val y at hxy
    rw [hball, hball] at hxy
    exact Subtype.ext ((hcoinc _ _ _ _ _ _ b).mp hxy)
  · intro x
    exact (hball t₀ x).trans (hg _ _ _).2
  · intro x
    exact (hg (m x) (hm x).1 (xRoot x)).1.2
  · intro t
    constructor
    · ext z
      constructor
      · rintro ⟨x, rfl⟩
        rw [hball]
        exact ⟨m x, (hexact _ _ _ _ _).mpr (hm x),
          (hrep _ _ _ _).mp x.property.choose_spec.2⟩
      · rintro ⟨n, hn, hmul⟩
        obtain ⟨x, hx⟩ := (hbij n hn.1 t).2 z hn.2.1
        rw [← hx] at hn hmul
        let y : E := ⟨x.val, ⟨n, (hexact n hn.1 x t n).mp hn, (hrep n hn.1 x t).mpr hmul⟩⟩
        exact ⟨y, (hball t y).trans (((hcoinc (m y) n (hm y).1 hn.1 (xRoot y) x t).mpr rfl).trans hx)⟩
    · intro x
      let y : E := ⟨(B.rat t₀).val x.val, hf x.property⟩
      let yRoot : ReturnPoints B t₀ (m x) := ⟨y.val, IsPeriodicPt.apply (hm x).2.1⟩
      change (B.rat t).val (h t.val x) = h t.val y
      rw [hball, hball]
      exact (haction (m x) (hm x).1 (xRoot x) yRoot rfl t).trans
        ((hcoinc _ _ _ _ _ _ t).mpr rfl)

end YeChenII
