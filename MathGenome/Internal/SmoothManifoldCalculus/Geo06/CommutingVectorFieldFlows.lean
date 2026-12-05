import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CommutingVectorFieldFlows
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FlowBracketDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.MaximalSmoothFlow
import Mathlib.Analysis.Calculus.MeanValue

namespace Geo06.CommutingVectorFieldFlows

open SmoothManifolds (ModelKind exists_germChartExtension germOfChart mem_smoothGermAlgebra_iff)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BoundaryData
  SmoothManifolds.MapData SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.VectorFieldData SmoothManifolds.LieBracketData SmoothManifolds.BracketFlowData
open Specs.Geo06.MaximalIntegralCurves (IsIntegralCurveOnValue)
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily flowDomain flow)
open Specs.Geo06.FlowBracketDerivative (asMathGenomeFamily pullbackValue)
open Specs.Geo06.CommutingVectorFieldFlows
open Set Filter
open scoped Topology

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
variable {S : SmoothManifold n a M} {B : TangentBundleStructure S}

private theorem pullback_eq_of_bracket_zero (hS : intrinsicBoundary S = ∅)
    (b : SmoothField B → SmoothField B → SmoothField B) (hb : BracketOperation b)
    {X Y : SmoothField B} (hbr : ∀ q, (b X Y).val q = 0)
    {F : CurveFamily M} (hF : IsMaximalFamily X F)
    (p : M) (s : ℝ) (hs : s ∈ (F.interval p).carrier) :
    pullbackValue F Y.val s p = Y.val p := by
  classical
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  let c : ℝ → Euclidean n := fun t => pullbackCoefficients B (asMathGenomeFamily F) Y.val e he (t, p)
  have hd (t : ℝ) (ht : t ∈ (F.interval p).carrier) : HasDerivAt c 0 t := by
    have h := FlowBracketDerivative.derivative_at_time S B hS b hb X Y F hF p t ht e he hp
    have hz : pullbackValue F (b X Y).val t p = 0 := by
      let L := inverseTimeDifferential S (asMathGenomeFamily F) t p
      exact (congrArg L (hbr ((asMathGenomeFamily F).curve p t))).trans (map_zero L)
    change HasDerivAt c (coefficients B (pullbackValue F (b X Y).val t) e he p) t at h
    simpa only [coefficients, dite_eq_left hp, hz, map_zero] using h
  have hc : c s = c 0 := (F.interval p).isOpen.is_const_of_deriv_eq_zero
    (F.interval p).ordConnected.isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hs (hF p).1
  have hzero := (FlowBracketDerivative.pullback_boundaryless S B hS X F hF).2 Y p
  apply (B.fiberCoordinates.equiv e he p hp).injective
  change (B.fiberCoordinates.equiv e he p hp) (pullbackValue F Y.val s p) =
    (B.fiberCoordinates.equiv e he p hp) (Y.val p)
  rw [← hzero]
  simpa only [c, pullbackCoefficients, coefficients, dite_eq_left hp, pullbackValue] using hc

/-- The differential relation on a locally smooth time map, expressed on germs. -/
private def PreservesFieldAt (Y : SmoothField B) (f : M → M) (p : M) : Prop :=
  ∀ (h : SmoothGerm S (f p)) (k : SmoothGerm S p) (r : M → ℝ),
    Germ.ofFun r = h.val → Germ.ofFun (r ∘ f) = k.val →
    (Y.val (f p)).val h = (Y.val p).val k

private theorem preservesFieldAt_of_rebased (Y : SmoothField B) (f : M → M) (p q : M)
    (hq : q = p) (L : TangentSpace S q →ₗ[ℝ] TangentSpace S (f p))
    (hL : ∀ (v : TangentSpace S q) (h : SmoothGerm S (f p))
      (k : SmoothGerm S q) (r : M → ℝ),
      Germ.ofFun r = h.val → Germ.ofFun (r ∘ f) = k.val → (L v).val h = v.val k)
    (hY : L (Y.val q) = Y.val (f p)) : PreservesFieldAt Y f p := by
  subst q
  intro h k r hr hk
  simpa only [hY] using hL (Y.val p) h k r hr hk

private theorem timeMap_preservesFieldAt (hS : intrinsicBoundary S = ∅)
    (b : SmoothField B → SmoothField B → SmoothField B) (hb : BracketOperation b)
    {X Y : SmoothField B} (hbr : ∀ q, (b X Y).val q = 0)
    {F : CurveFamily M} (hF : IsMaximalFamily X F)
    (p : M) (s : ℝ) (hs : s ∈ (F.interval p).carrier) :
    PreservesFieldAt Y (fun q => F.curve q s) p := by
  have hcorrect := (FlowBracketDerivative.pullback_boundaryless S B hS X F hF).1
  have hi := hcorrect p s hs
  have hj := hcorrect (F.curve p s) (-s) hi.1
  apply preservesFieldAt_of_rebased Y (fun q => F.curve q s) p
    (F.curve (F.curve p s) (-s)) hi.2.1
    (inverseTimeDifferential S (asMathGenomeFamily F) (-s) (F.curve p s))
  · intro v h k r hr hk
    have hk' : Germ.ofFun (r ∘ fun q => (asMathGenomeFamily F).curve q (-(-s))) = k.val := by
      rw [neg_neg]
      exact hk
    exact hj.2.2.1 v h k r hr hk'
  · exact pullback_eq_of_bracket_zero hS b hb hbr hF (F.curve p s) (-s) hi.1

private theorem scalar_hasDerivAt_on_curve (Y : SmoothField B) {I : Set ℝ}
    (hI : IsOpen I) (γ : ℝ → M) (hγ : IsIntegralCurveOnValue Y I γ)
    (t : ℝ) (ht : t ∈ I) (g : SmoothGerm S (γ t)) (r : M → ℝ)
    (hr : Germ.ofFun r = g.val) :
    HasDerivAt (r ∘ γ) ((Y.val (γ t)).val g) t := by
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (γ t)
  obtain ⟨P, ⟨⟨U, hU, hpU, hP⟩, hPg⟩⟩ := exists_germChartExtension S (γ t) e he hp g
  have hEq : r =ᶠ[𝓝 (γ t)] (fun q => P (e q).val) :=
    Germ.coe_eq.mp (hr.trans hPg.symm)
  have hd := ((hP.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt t (hγ.2 t ht e he hp).2
  rw [← SmoothManifolds.VectorFields.tangent_action_coordinates S B.fiberCoordinates
    (γ t) e he hp (Y.val (γ t)) g P ⟨⟨U, hU, hpU, hP⟩, hPg⟩] at hd
  exact hd.congr_of_eventuallyEq (hEq.comp_tendsto (hγ.1.continuousAt (hI.mem_nhds ht)))

private theorem integralCurve_map (Y : SmoothField B) {I : Set ℝ} (hI : IsOpen I)
    (γ : ℝ → M) (hγ : IsIntegralCurveOnValue Y I γ) (f : M → M)
    (hf : ∀ t ∈ I, ManifoldSmoothAt S.smoothStructure.val S.smoothStructure.val f (γ t))
    (hY : ∀ t ∈ I, PreservesFieldAt Y f (γ t)) :
    IsIntegralCurveOnValue Y I (f ∘ γ) := by
  constructor
  · intro t ht
    exact ((hf t ht).1.comp (hγ.1.continuousAt (hI.mem_nhds ht))).continuousWithinAt
  intro t ht e he hp
  obtain ⟨d, hd, hdp⟩ := S.smoothStructure.property.1.1 (γ t)
  obtain ⟨U, hU, hpU, H, hH, hEq⟩ := (hf t ht).2 d hd e he hdp hp
  have hEqγ := hEq.comp_tendsto (hγ.1.continuousAt (hI.mem_nhds ht))
  have hSmooth := (hH.contDiffAt (hU.mem_nhds hpU)).comp t (hγ.2 t ht d hd hdp).1
  refine ⟨hSmooth.congr_of_eventuallyEq hEqγ.symm, hasDerivAt_pi.mpr ?_⟩
  intro i
  obtain ⟨coords, hcoords, hvalues⟩ := B.fiberCoordinates.isCoordinates e he (f (γ t)) hp
  let k : SmoothGerm S (γ t) := germOfChart S (γ t) d hd hdp (fun z => H z i)
    ⟨U, hU, hpU, (contDiffOn_pi.mp hH) i⟩
  have hk : Germ.ofFun ((fun q => (e q).val i) ∘ f) = k.val :=
    (Germ.coe_eq.mpr (hEq.mono (fun q hq => congrFun hq i))).symm
  have hpres := hY t ht (coords i) k (fun q => (e q).val i) (hcoords i).symm hk
  have hder := scalar_hasDerivAt_on_curve Y hI γ hγ t ht k
    ((fun q => (e q).val i) ∘ f) hk
  rw [← hpres, ← hvalues] at hder
  exact hder

/-- For fixed first time, transport the second integral curve on a whole
interval through zero and use maximality at the transported initial point. -/
private theorem commute_on_interval (hS : intrinsicBoundary S = ∅)
    (b : SmoothField B → SmoothField B → SmoothField B) (hb : BracketOperation b)
    {X Y : SmoothField B} (hbr : ∀ q, (b X Y).val q = 0)
    {F G : CurveFamily M} (hF : IsMaximalFamily X F) (hG : IsMaximalFamily Y G)
    (p : M) (s : ℝ) (J : D13Unified.OpenTimeInterval) (h0 : 0 ∈ J.carrier)
    (hJ : J.carrier ⊆ (G.interval p).carrier)
    (hdom : ∀ t ∈ J.carrier, s ∈ (F.interval (G.curve p t)).carrier)
    (t : ℝ) (ht : t ∈ J.carrier) :
    G.curve (F.curve p s) t = F.curve (G.curve p t) s := by
  let f : M → M := fun q => F.curve q s
  have hsm := (MaximalSmoothFlow.domain_open_smooth S B hS X F hF).2
  have hγ : IsIntegralCurveOnValue Y J.carrier (G.curve p) :=
    ⟨(hG p).2.2.1.1.mono hJ, fun r hr => (hG p).2.2.1.2 r (hJ hr)⟩
  have hcurve := integralCurve_map Y J.isOpen (G.curve p) hγ f
    (fun r hr => SmoothManifolds.BracketFromFlow.timeMap_smoothAt S (asMathGenomeFamily F)
      s (G.curve p r) (hsm (s, G.curve p r) (hdom r hr)))
    (fun r hr => timeMap_preservesFieldAt hS b hb hbr hF (G.curve p r) s (hdom r hr))
  exact ((hG (f p)).2.2.2 J (f ∘ G.curve p) h0
    (congrArg f (hG p).2.1) hcurve).2 ht

private theorem common_time_box (hS : intrinsicBoundary S = ∅)
    {X Y : SmoothField B} {F G : CurveFamily M}
    (hF : IsMaximalFamily X F) (hG : IsMaximalFamily Y G) (p : M) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
        s ∈ (F.interval q).carrier ∧ t ∈ (G.interval q).carrier ∧
        t ∈ (G.interval (F.curve q s)).carrier ∧ s ∈ (F.interval (G.curve q t)).carrier := by
  have hRF := MaximalSmoothFlow.domain_open_smooth S B hS X F hF
  have hRG := MaximalSmoothFlow.domain_open_smooth S B hS Y G hG
  let z₀ : (ℝ × ℝ) × M := ((0, 0), p)
  have hA : ContinuousAt (fun z : (ℝ × ℝ) × M => (z.1.1, z.2)) z₀ :=
    continuousAt_fst.fst.prodMk continuousAt_snd
  have hB : ContinuousAt (fun z : (ℝ × ℝ) × M => (z.1.2, z.2)) z₀ :=
    continuousAt_fst.snd.prodMk continuousAt_snd
  have hFc := ContinuousAt.comp (f := fun z : (ℝ × ℝ) × M => (z.1.1, z.2))
    (hRF.2 (0, p) (hF p).1).1 hA
  have hGc := ContinuousAt.comp (f := fun z : (ℝ × ℝ) × M => (z.1.2, z.2))
    (hRG.2 (0, p) (hG p).1).1 hB
  have hC : ContinuousAt (fun z : (ℝ × ℝ) × M => (z.1.2, F.curve z.2 z.1.1)) z₀ :=
    continuousAt_fst.snd.prodMk hFc
  have hD : ContinuousAt (fun z : (ℝ × ℝ) × M => (z.1.1, G.curve z.2 z.1.2)) z₀ :=
    continuousAt_fst.fst.prodMk hGc
  have hGbase : (0, F.curve p 0) ∈ flowDomain G := by
    change 0 ∈ (G.interval (F.curve p 0)).carrier
    rw [(hF p).2.1]
    exact (hG p).1
  have hFbase : (0, G.curve p 0) ∈ flowDomain F := by
    change 0 ∈ (F.interval (G.curve p 0)).carrier
    rw [(hG p).2.1]
    exact (hF p).1
  have hAll : ∀ᶠ z : (ℝ × ℝ) × M in 𝓝 z₀,
      z.1.1 ∈ (F.interval z.2).carrier ∧ z.1.2 ∈ (G.interval z.2).carrier ∧
      z.1.2 ∈ (G.interval (F.curve z.2 z.1.1)).carrier ∧
      z.1.1 ∈ (F.interval (G.curve z.2 z.1.2)).carrier := by
    filter_upwards [hA.preimage_mem_nhds (hRF.1.mem_nhds (hF p).1),
      hB.preimage_mem_nhds (hRG.1.mem_nhds (hG p).1),
      hC.preimage_mem_nhds (hRG.1.mem_nhds hGbase),
      hD.preimage_mem_nhds (hRF.1.mem_nhds hFbase)] with z h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨A, hA₀, V, hV₀, hAV⟩ := mem_nhds_prod_iff.mp hAll
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.mp hA₀
  obtain ⟨U, hUV, hU, hpU⟩ := mem_nhds_iff.mp hV₀
  refine ⟨ε, hε, U, hU, hpU, ?_⟩
  intro q hq s hs t ht
  have hst : (s, t) ∈ Metric.ball (0, 0) ε := by
    rw [← ball_prod_same]
    simpa only [mem_prod, Real.ball_eq_Ioo, zero_sub, zero_add] using And.intro hs ht
  exact hAV (a := ((s, t), q)) ⟨hεA hst, hUV hq⟩

theorem local_commutation : local_commutationType.{u} := by
  intro n a M _ S B hS b hb X Y hbr F G hF hG p
  obtain ⟨ε, hε, U, hU, hpU, hbox⟩ := common_time_box hS hF hG p
  refine ⟨ε, hε, U, hU, hpU, ?_⟩
  intro q hq s hs t ht
  obtain ⟨hsF, htG, htG', hsF'⟩ := hbox q hq s hs t ht
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  let J : D13Unified.OpenTimeInterval := ⟨⟨Ioo (-ε) ε, ⟨0, h0⟩, ordConnected_Ioo⟩, isOpen_Ioo⟩
  exact ⟨hsF, htG, htG', hsF', commute_on_interval hS b hb hbr hF hG q s J h0
    (fun _ hr => (hbox q hq s hs _ hr).2.1) (fun r hr => (hbox q hq s hs r hr).2.2.2) t ht⟩

theorem complete_commutation : complete_commutationType.{u} := by
  intro n a M _ S B hS b hb X Y hbr F G hF hG hCF hCG p s t
  have hFtime (q : M) : s ∈ (F.interval q).carrier := by rw [hCF q]; exact mem_univ _
  have hGtime (q : M) : t ∈ (G.interval q).carrier := by rw [hCG q]; exact mem_univ _
  exact ⟨hFtime p, hGtime p, hGtime _, hFtime _,
    commute_on_interval hS b hb hbr hF hG p s (G.interval p) (hG p).1
      Subset.rfl (fun r _ => hFtime (G.curve p r)) t (hGtime p)⟩

private theorem pullback_germ (f : M → M) (q p : M) (hbase : f q = p)
    (hf : ManifoldSmoothAt S.smoothStructure.val S.smoothStructure.val f q)
    (h : SmoothGerm S p) (r : M → ℝ) (hr : Germ.ofFun r = h.val) :
    ∃ k : SmoothGerm S q, Germ.ofFun (r ∘ f) = k.val := by
  subst p
  exact ⟨SmoothManifolds.BracketFromFlow.localGermPullback S S f q hf h,
    (SmoothManifolds.BracketFromFlow.localGermPullback_rep S S f q hf h r hr).symm⟩

private theorem scalar_hasDerivAt_at_start (Y : SmoothField B) {I : Set ℝ}
    (hI : IsOpen I) (γ : ℝ → M) (hγ : IsIntegralCurveOnValue Y I γ)
    (h0 : 0 ∈ I) (q : M) (hq : γ 0 = q) (g : SmoothGerm S q) (r : M → ℝ)
    (hr : Germ.ofFun r = g.val) : HasDerivAt (r ∘ γ) ((Y.val q).val g) 0 := by
  subst q
  exact scalar_hasDerivAt_on_curve Y hI γ hγ 0 h0 g r hr

private theorem pullback_eventually_eq (hS : intrinsicBoundary S = ∅)
    {X Y : SmoothField B} {F G : CurveFamily M}
    (hF : IsMaximalFamily X F) (hG : IsMaximalFamily Y G)
    (p : M) (hcomm : CommuteNear F G p) :
    ∀ᶠ s in 𝓝 (0 : ℝ), pullbackValue F Y.val s p = Y.val p := by
  obtain ⟨ε, hε, U, hU, hpU, hbox⟩ := hcomm
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have hc := (hF p).2.2.1.1.continuousAt ((F.interval p).isOpen.mem_nhds (hF p).1)
  have hUevent : ∀ᶠ s in 𝓝 (0 : ℝ), F.curve p s ∈ U :=
    hc.preimage_mem_nhds (by rw [(hF p).2.1]; exact hU.mem_nhds hpU)
  filter_upwards [hUevent, isOpen_Ioo.mem_nhds h0] with s hqU hs
  let q := F.curve p s
  let f : M → M := fun z => F.curve z (-s)
  have hsF := (hbox p hpU s hs 0 h0).1
  have hinv := (FlowBracketDerivative.pullback_boundaryless S B hS X F hF).1 p s hsF
  have hbase : f q = p := hinv.2.1
  have hf := SmoothManifolds.BracketFromFlow.timeMap_smoothAt S (asMathGenomeFamily F) (-s) q
    ((MaximalSmoothFlow.domain_open_smooth S B hS X F hF).2 (-s, q) hinv.1)
  have hneg : -s ∈ Ioo (-ε) ε := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  obtain ⟨r, _, hr⟩ := (mem_smoothGermAlgebra_iff S p h.val).mp h.property
  obtain ⟨k, hk⟩ := pullback_germ f q p hbase hf h r hr.symm
  have hspec := hinv.2.2.1 (Y.val q) h k r hr.symm hk
  have hdq := scalar_hasDerivAt_at_start Y (G.interval q).isOpen (G.curve q)
    (hG q).2.2.1 (hG q).1 q (hG q).2.1 k (r ∘ f) hk
  have hdp := scalar_hasDerivAt_at_start Y (G.interval p).isOpen (G.curve p)
    (hG p).2.2.1 (hG p).1 p (hG p).2.1 h r hr.symm
  have heq : (r ∘ G.curve p) =ᶠ[𝓝 (0 : ℝ)] ((r ∘ f) ∘ G.curve q) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    have he : G.curve (f q) t = f (G.curve q t) := (hbox q hqU (-s) hneg t ht).2.2.2.2
    rw [hbase] at he
    exact congrArg r he
  exact hspec.trans ((hdq.congr_of_eventuallyEq heq).unique hdp)

theorem bracket_zero_of_commute_near : bracket_zero_of_commute_nearType.{u} := by
  classical
  intro n a M _ S B hS b hb X Y F G hF hG p hcomm
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  have hpb := pullback_eventually_eq hS hF hG p hcomm
  have heq : (fun s => pullbackCoefficients B (asMathGenomeFamily F) Y.val e he (s, p))
      =ᶠ[𝓝 (0 : ℝ)] (fun _ => coefficients B Y.val e he p) := hpb.mono fun s hs => by
    change coefficients B (pullbackValue F Y.val s) e he p = coefficients B Y.val e he p
    simp only [coefficients, dite_eq_left hp, hs]
  have hd := FlowBracketDerivative.derivative_zero S B hS b hb X Y F hF p e he hp
  have hz := (hasDerivAt_const (0 : ℝ) (coefficients B Y.val e he p)).congr_of_eventuallyEq heq
  apply (B.fiberCoordinates.equiv e he p hp).injective
  simpa only [coefficients, dite_eq_left hp, map_zero] using hd.unique hz

end Geo06.CommutingVectorFieldFlows
