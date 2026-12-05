import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SimultaneousCommutingCoordinates
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CommutingVectorFieldFlows
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.CommutingFields

noncomputable section

namespace Geo06.SimultaneousCommutingCoordinates

open SmoothManifolds (ModelKind chartContDiffAt_of_compatible contDiffCompatible_of_germs)
open Geo06.SmoothAtlases (maximalExtension_isContDiffAtlas subset_maximalExtension)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BoundaryData
  SmoothManifolds.MapData SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.VectorFieldData SmoothManifolds.LieBracketData SmoothManifolds.BracketFlowData
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily flowDomain flow)
open Specs.Geo06.FlowBracketDerivative (asMathGenomeFamily pullbackValue)
open Specs.Geo06.SimultaneousCommutingCoordinates
open Set Filter
open scoped Topology

open private PreservesFieldAt preservesFieldAt_of_rebased from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CommutingVectorFieldFlows
open private modelPoint modelPoint_subtype_val modelPoint_val continuousAt_modelPoint
  chartStateDomain chartPoint_mem_domain modelPoint_mem_target chartPoint_right_inv
  chartStateDomain_subset_interior chartStateDomain_isOpen from MathGenome.Internal.SmoothManifoldCalculus.Geo06.MaximalSmoothFlow
open private euclidean_inverse from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction

universe u

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
variable {S : SmoothManifold n a M} {B : TangentBundleStructure S}

/-- Constancy only needs a time interval whose trajectory stays where the
bracket vanishes. -/
private theorem pullback_constant_on (hS : intrinsicBoundary S = ∅)
    (b : SmoothField B → SmoothField B → SmoothField B) (hb : BracketOperation b)
    {X Y : SmoothField B} {F : CurveFamily M} (hF : IsMaximalFamily X F)
    (q : M) {J : Set ℝ} (hJ : IsOpen J) (hconn : IsPreconnected J) (h0 : 0 ∈ J)
    (hdom : J ⊆ (F.interval q).carrier)
    (hbr : ∀ t ∈ J, (b X Y).val (F.curve q t) = 0) {s : ℝ} (hs : s ∈ J) :
    pullbackValue F Y.val s q = Y.val q := by
  obtain ⟨e, he, hq⟩ := S.smoothStructure.property.1.1 q
  let c : ℝ → Euclidean n := fun t =>
    pullbackCoefficients B (asMathGenomeFamily F) Y.val e he (t, q)
  have hd (t : ℝ) (ht : t ∈ J) : HasDerivAt c 0 t := by
    have h := FlowBracketDerivative.derivative_at_time S B hS b hb X Y F hF q t
      (hdom ht) e he hq
    have hz : pullbackValue F (b X Y).val t q = 0 :=
      (congrArg (inverseTimeDifferential S (asMathGenomeFamily F) t q) (hbr t ht)).trans
        (map_zero _)
    change HasDerivAt c (coefficients B (pullbackValue F (b X Y).val t) e he q) t at h
    simpa only [coefficients, dite_eq_left hq, hz, map_zero] using h
  have hc : c s = c 0 := hJ.is_const_of_deriv_eq_zero hconn
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hs h0
  have hzero := (FlowBracketDerivative.pullback_boundaryless S B hS X F hF).2 Y q
  apply (B.fiberCoordinates.equiv e he q hq).injective
  calc
    _ = c s := by simp only [c, pullbackCoefficients, coefficients, dite_eq_left hq, pullbackValue]
    _ = c 0 := hc
    _ = _ := by
      simpa only [c, pullbackCoefficients, coefficients, dite_eq_left hq, pullbackValue] using
        congrArg (B.fiberCoordinates.equiv e he q hq) hzero

/-- The forward time map preserves the second field near zero. To use the
pullback identity, keep the reverse trajectory in the bracket-zero region. -/
private theorem eventually_preserves (hS : intrinsicBoundary S = ∅)
    (b : SmoothField B → SmoothField B → SmoothField B) (hb : BracketOperation b)
    {X Y : SmoothField B} {F : CurveFamily M} (hF : IsMaximalFamily X F)
    (p : M) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    (hbr : ∀ q ∈ U, (b X Y).val q = 0) :
    ∀ᶠ z : ℝ × M in 𝓝 (0, p), PreservesFieldAt Y (fun q => F.curve q z.1) z.2 := by
  have hreg := MaximalSmoothFlow.domain_open_smooth S B hS X F hF
  have hflow : ContinuousAt (flow F) (0, p) := (hreg.2 _ (hF p).1).1
  have hinit : flow F (0, p) = p := (hF p).2.1
  have hnear : ∀ᶠ z in 𝓝 ((0 : ℝ), p), z ∈ flowDomain F ∧ flow F z ∈ U :=
    Filter.Eventually.and (hreg.1.mem_nhds (show (0, p) ∈ flowDomain F from (hF p).1))
      (hflow.preimage_mem_nhds (hU.mem_nhds (by simpa only [hinit] using hpU)))
  obtain ⟨A, hA, V, hV, hbox⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.mp hA
  let J := Ioo (-δ) δ
  have hJball : J = Metric.ball (0 : ℝ) δ := by rw [Real.ball_eq_Ioo, zero_sub, zero_add]
  have hJ0 : 0 ∈ J := ⟨neg_neg_of_pos hδ, hδ⟩
  have hJn : ∀ᶠ z : ℝ × M in 𝓝 (0, p), z.1 ∈ J :=
    continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hJ0)
  have hVn : ∀ᶠ z in 𝓝 ((0 : ℝ), p), flow F z ∈ V :=
    hflow.preimage_mem_nhds (by simpa only [hinit] using hV)
  have hcorrect := (FlowBracketDerivative.pullback_boundaryless S B hS X F hF).1
  filter_upwards [hnear, hJn, hVn] with z hz hs hv
  have hi := hcorrect z.2 z.1 hz.1
  have hj := hcorrect (flow F z) (-z.1) hi.1
  apply preservesFieldAt_of_rebased Y (fun q => F.curve q z.1) z.2
    (F.curve (flow F z) (-z.1)) hi.2.1
    (inverseTimeDifferential S (asMathGenomeFamily F) (-z.1) (flow F z))
  · intro v g l r hr hl
    have hl' : Germ.ofFun (r ∘ fun q => (asMathGenomeFamily F).curve q (-(-z.1))) = l.val := by
      rw [neg_neg]
      exact hl
    exact hj.2.2.1 v g l r hr hl'
  · have hsegment (t : ℝ) (ht : t ∈ J) :
        (t, flow F z) ∈ flowDomain F ∧ flow F (t, flow F z) ∈ U :=
      hbox ⟨hδA (hJball ▸ ht), hv⟩
    exact pullback_constant_on hS b hb hF (flow F z) isOpen_Ioo
      ordConnected_Ioo.isPreconnected hJ0 (fun t ht => (hsegment t ht).1)
      (fun t ht => hbr _ (hsegment t ht).2)
      ⟨neg_lt_neg hs.2, by simpa only [neg_neg] using neg_lt_neg hs.1⟩

private def decode (e : ModelChart n a M) (y : Euclidean n) : M :=
  e.symm (modelPoint y)

private theorem decode_chart (e : ModelChart n a M) {q : M} (hq : q ∈ e.source) :
    decode e (e q).val = q := by
  rw [decode, modelPoint_subtype_val, e.left_inv hq]

private theorem continuousAt_decode (hS : intrinsicBoundary S = ∅)
    {e : ModelChart n a M} (he : e ∈ S.smoothStructure.val)
    {y : Euclidean n} (hy : y ∈ chartStateDomain e) :
    ContinuousAt (decode e) y :=
  (e.continuousAt_symm (modelPoint_mem_target hy)).comp
    (continuousAt_modelPoint (chartStateDomain_subset_interior hS he hy))

private def chartTimeInput (e : ModelChart n a M) (z : ℝ × Euclidean n) : ℝ × M :=
  (z.1, decode e z.2)

private theorem continuousAt_chartTimeInput (hS : intrinsicBoundary S = ∅)
    {e : ModelChart n a M} (he : e ∈ S.smoothStructure.val)
    {z : ℝ × Euclidean n} (hz : z.2 ∈ chartStateDomain e) :
    ContinuousAt (chartTimeInput e) z :=
  continuousAt_fst.prodMk ((continuousAt_decode hS he hz).comp continuousAt_snd)

private def coordinateFlow (e : ModelChart n a M) (F : CurveFamily M)
    (z : ℝ × Euclidean n) : Euclidean n :=
  (e (flow F (chartTimeInput e z))).val

private def coordinateFlowDomain (e : ModelChart n a M) (F : CurveFamily M) :
    Set (ℝ × Euclidean n) :=
  {z | z.2 ∈ chartStateDomain e ∧ chartTimeInput e z ∈ flowDomain F ∧
    flow F (chartTimeInput e z) ∈ e.source}

private theorem coordinateFlowDomain_open (hS : intrinsicBoundary S = ∅)
    {X : SmoothField B} {F : CurveFamily M} (hF : IsMaximalFamily X F)
    {e : ModelChart n a M} (he : e ∈ S.smoothStructure.val) :
    IsOpen (coordinateFlowDomain e F) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hr := MaximalSmoothFlow.domain_open_smooth S B hS X F hF
  have hi := continuousAt_chartTimeInput hS he hz.1
  have hc := (hr.2 _ hz.2.1).1.comp hi
  exact Filter.Eventually.and (continuousAt_snd.preimage_mem_nhds
    ((chartStateDomain_isOpen hS he).mem_nhds hz.1))
    (Filter.Eventually.and (hi.preimage_mem_nhds (hr.1.mem_nhds hz.2.1))
      (hc.preimage_mem_nhds (e.open_source.mem_nhds hz.2.2)))

private theorem coordinateFlow_smooth (hS : intrinsicBoundary S = ∅)
    {X : SmoothField B} {F : CurveFamily M} (hF : IsMaximalFamily X F)
    {e : ModelChart n a M} (he : e ∈ S.smoothStructure.val)
    {z : ℝ × Euclidean n} (hz : z ∈ coordinateFlowDomain e F) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coordinateFlow e F) z := by
  have hsrc := e.map_target (modelPoint_mem_target hz.1)
  have hcoord : (e (decode e z.2)).val = z.2 := chartPoint_right_inv hz.1
  obtain ⟨U, hU, hzU, G, hG, hEq⟩ :=
    ((MaximalSmoothFlow.domain_open_smooth S B hS X F hF).2 _ hz.2.1).2
      e he e he hsrc hz.2.2
  have hi := continuousAt_chartTimeInput hS he hz.1
  have hstate : ∀ᶠ w : ℝ × Euclidean n in 𝓝 z, w.2 ∈ chartStateDomain e :=
    continuousAt_snd.preimage_mem_nhds ((chartStateDomain_isOpen hS he).mem_nhds hz.1)
  have hCG : coordinateFlow e F =ᶠ[𝓝 z] G := by
    filter_upwards [hEq.comp_tendsto hi, hstate] with w hw hwsrc
    change G (w.1, (e (decode e w.2)).val) = coordinateFlow e F w at hw
    rw [show (e (decode e w.2)).val = w.2 from chartPoint_right_inv hwsrc] at hw
    exact hw.symm
  have hzU' : z ∈ U := by simpa only [chartTimeInput, hcoord] using hzU
  exact (hG.contDiffAt (hU.mem_nhds hzU')).congr_of_eventuallyEq hCG

private theorem coordinateFlow_zero {X : SmoothField B} {F : CurveFamily M}
    (hF : IsMaximalFamily X F) {e : ModelChart n a M}
    {y : Euclidean n} (hy : y ∈ chartStateDomain e) :
    coordinateFlow e F (0, y) = y := by
  change (e (F.curve (decode e y) 0)).val = y
  rw [(hF _).2.1]
  exact chartPoint_right_inv hy

private theorem coordinateFlow_zero_mem {X : SmoothField B} {F : CurveFamily M}
    (hF : IsMaximalFamily X F) {e : ModelChart n a M} {p : M} (hp : p ∈ e.source) :
    (0, (e p).val) ∈ coordinateFlowDomain e F := by
  refine ⟨chartPoint_mem_domain hp, (hF _).1, ?_⟩
  change F.curve (decode e (e p).val) 0 ∈ e.source
  rwa [(hF _).2.1, decode_chart e hp]

private theorem coordinateFlow_state_zero (hS : intrinsicBoundary S = ∅)
    {X : SmoothField B} {F : CurveFamily M} (hF : IsMaximalFamily X F)
    {e : ModelChart n a M} (he : e ∈ S.smoothStructure.val)
    {p : M} (hp : p ∈ e.source) (v : Euclidean n) :
    fderiv ℝ (coordinateFlow e F) (0, (e p).val) (0, v) = v := by
  let y := (e p).val
  have hsmooth := coordinateFlow_smooth hS hF he (coordinateFlow_zero_mem hF hp)
  have hd := (hsmooth.differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) y)
  have hEq : (coordinateFlow e F ∘ fun x : Euclidean n => (0, x)) =ᶠ[𝓝 y] id := by
    filter_upwards [(chartStateDomain_isOpen hS he).mem_nhds (chartPoint_mem_domain hp)]
      with x hx using coordinateFlow_zero hF hx
  have h := (hd.congr_of_eventuallyEq hEq.symm).unique (hasFDerivAt_id y)
  exact congrArg (fun L : Euclidean n →L[ℝ] Euclidean n => L v) h

private theorem coordinateFlow_velocity (hS : intrinsicBoundary S = ∅)
    {X : SmoothField B} {F : CurveFamily M} (hF : IsMaximalFamily X F)
    {e : ModelChart n a M} (he : e ∈ S.smoothStructure.val)
    {z : ℝ × Euclidean n} (hz : z ∈ coordinateFlowDomain e F) :
    fderiv ℝ (coordinateFlow e F) z (1, 0) =
      coefficients B X.val e he (flow F (chartTimeInput e z)) := by
  have hd := ((coordinateFlow_smooth hS hF he hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  have hode := (hF (decode e z.2)).2.2.1.2 z.1 hz.2.1 e he hz.2.2
  have hq : F.curve (decode e z.2) z.1 ∈ e.source := hz.2.2
  change fderiv ℝ (coordinateFlow e F) z (1, 0) =
    coefficients B X.val e he (F.curve (decode e z.2) z.1)
  simpa only [coefficients, dite_eq_left hq] using hd.unique hode.2

/-- In the coordinate flow the state derivative is the intrinsic differential
of the time map, applied to the coefficients of the second field. -/
private theorem coordinateFlow_preserves (hS : intrinsicBoundary S = ∅)
    {X Y : SmoothField B} {F : CurveFamily M} (hF : IsMaximalFamily X F)
    {e : ModelChart n a M} (he : e ∈ S.smoothStructure.val)
    {z : ℝ × Euclidean n} (hz : z ∈ coordinateFlowDomain e F)
    (hY : PreservesFieldAt Y (fun r => F.curve r z.1) (decode e z.2)) :
    fderiv ℝ (coordinateFlow e F) z (0, coefficients B Y.val e he (decode e z.2)) =
      coefficients B Y.val e he (flow F (chartTimeInput e z)) := by
  let q := decode e z.2
  let f : M → M := fun r => F.curve r z.1
  have hf : ManifoldSmoothAt S.smoothStructure.val S.smoothStructure.val f q :=
    SmoothManifolds.BracketFromFlow.timeMap_smoothAt S (asMathGenomeFamily F) z.1 q
      ((MaximalSmoothFlow.domain_open_smooth S B hS X F hF).2 _ hz.2.1)
  obtain ⟨L, hL, _⟩ := SmoothManifolds.BracketFromFlow.differentialAt_exists S S f q hf
  have hLY : L (Y.val q) = Y.val (f q) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro g
    obtain ⟨r, _, hr⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff S (f q) g.val).mp g.property
    let l := SmoothManifolds.BracketFromFlow.localGermPullback S S f q hf g
    have hl : Germ.ofFun (r ∘ f) = l.val :=
      (SmoothManifolds.BracketFromFlow.localGermPullback_rep S S f q hf g r hr.symm).symm
    exact (hL (Y.val q) g l r hr.symm hl).trans (hY g l r hr.symm hl).symm
  let H : Euclidean n → Euclidean n := fun y => coordinateFlow e F (z.1, y)
  let V := (fun y : Euclidean n => (z.1, y)) ⁻¹' coordinateFlowDomain e F
  have hV : IsOpen V := (coordinateFlowDomain_open hS hF he).preimage
    (continuous_const.prodMk continuous_id)
  have hq : q ∈ e.source := e.map_target (modelPoint_mem_target hz.1)
  have hqcoord : (e q).val = z.2 := chartPoint_right_inv hz.1
  have hqV : (e q).val ∈ V := by
    change (z.1, (e q).val) ∈ coordinateFlowDomain e F
    rwa [hqcoord]
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) H V := by
    intro y hy
    exact ((coordinateFlow_smooth hS hF he hy).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have hEq : (fun r => H (e r).val) =ᶠ[𝓝 q] (fun r => (e (f r)).val) := by
    filter_upwards [e.open_source.mem_nhds hq] with r hr
    change (e (F.curve (decode e (e r).val) z.1)).val = (e (f r)).val
    rw [decode_chart e hr]
  have hj := SmoothManifolds.BracketFromFlow.rebased_jacobian B f q (f q) L hL
    e he hz.2.2 e he hq V H hV hqV hH hEq (Y.val q)
  have hd := ((coordinateFlow_smooth hS hF he hz).differentiableAt (by simp)).hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  change HasFDerivAt H _ z.2 at hd
  rw [hLY, hqcoord, hd.fderiv] at hj
  change fderiv ℝ (coordinateFlow e F) z (0, coefficients B Y.val e he q) =
    coefficients B Y.val e he (f q)
  have hfq : f q ∈ e.source := hz.2.2
  simpa only [coefficients, dite_eq_left hq, dite_eq_left hfq,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hj.symm

private def fieldInChart (B : TangentBundleStructure S)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (Y : SmoothField B) (y : Euclidean n) : Euclidean n :=
  coefficients B Y.val e he (decode e y)

private theorem coordinate_evolution (hS : intrinsicBoundary S = ∅)
    (b : SmoothField B → SmoothField B → SmoothField B) (hb : BracketOperation b)
    (X : Fin k → SmoothField B) (p : M)
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    (hbr : Pairwise (fun i j => ∀ q ∈ U, (b (X i) (X j)).val q = 0))
    {e : ModelChart n a M} (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source)
    (i : Fin k) :
    ∃ (H : ℝ × Euclidean n → Euclidean n) (W : Set (ℝ × Euclidean n)),
      IsOpen W ∧ (0, (e p).val) ∈ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) H W ∧
      H (0, (e p).val) = (e p).val ∧
      (∀ v, fderiv ℝ H (0, (e p).val) (0, v) = v) ∧
      (∀ w ∈ W, fderiv ℝ H w (1, 0) = fieldInChart B e he (X i) (H w)) ∧
      (∀ (j : Fin k), j.val < i.val → ∀ w ∈ W,
        fderiv ℝ H w (0, fieldInChart B e he (X j) w.2) =
          fieldInChart B e he (X j) (H w)) := by
  obtain ⟨F, hF⟩ := MaximalSmoothFlow.maximal_family_exists S B hS (X i)
  have hpres (j : Fin k) : ∀ᶠ z : ℝ × M in 𝓝 (0, p),
      j.val < i.val → PreservesFieldAt (X j) (fun q => F.curve q z.1) z.2 := by
    by_cases hji : j.val < i.val
    · have hne : i ≠ j := fun eq => (ne_of_lt hji) (congrArg Fin.val eq.symm)
      exact (eventually_preserves hS b hb hF p hU hpU (hbr hne)).mono
        (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (hji h).elim)
  have hpresAll := Filter.eventually_all.mpr hpres
  have hi := continuousAt_chartTimeInput hS he (chartPoint_mem_domain hp)
    (z := (0, (e p).val))
  have hi' : Tendsto (chartTimeInput e) (𝓝 (0, (e p).val)) (𝓝 (0, p)) := by
    change Tendsto _ _ (𝓝 (0, decode e (e p).val)) at hi
    rwa [decode_chart e hp] at hi
  have hDom := (coordinateFlowDomain_open hS hF he).mem_nhds (coordinateFlow_zero_mem hF hp)
  obtain ⟨W, hmem, hW, h0⟩ := mem_nhds_iff.mp
    (Filter.Eventually.and hDom (hi'.eventually hpresAll))
  have hmove (w : ℝ × Euclidean n) (hw : w ∈ W) :
      decode e (coordinateFlow e F w) = flow F (chartTimeInput e w) :=
    decode_chart e (hmem hw).1.2.2
  refine ⟨coordinateFlow e F, W, hW, h0, ?_,
    coordinateFlow_zero hF (chartPoint_mem_domain hp),
    coordinateFlow_state_zero hS hF he hp, ?_, ?_⟩
  · exact fun w hw => (coordinateFlow_smooth hS hF he (hmem hw).1).contDiffWithinAt
  · intro w hw
    simpa only [fieldInChart, hmove w hw] using coordinateFlow_velocity hS hF he (hmem hw).1
  · intro j hji w hw
    have h := coordinateFlow_preserves hS hF he (hmem hw).1 ((hmem hw).2 j hji)
    simpa only [fieldInChart, hmove w hw] using h

/-- An ambient local coordinate change with both open domains inside the
interior gives a chart in the original model. -/
private def parameterChart (hS : intrinsicBoundary S = ∅)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (j : OpenPartialHomeomorph (Euclidean n) (Euclidean n))
    (hjs : j.source ⊆ interior (modelSet n a))
    (hje : ∀ x ∈ j.source, j x ∈ chartStateDomain e) : ModelChart n a M where
  toFun q := modelPoint (j.symm (e q).val)
  invFun x := decode e (j x.val)
  source := e.source ∩ (fun q => (e q).val) ⁻¹' j.target
  target := Subtype.val ⁻¹' j.source
  map_source' q hq := by
    change (modelPoint (kind := a) (j.symm (e q).val)).val ∈ j.source
    rw [modelPoint_val (interior_subset (hjs (j.map_target hq.2)))]
    exact j.map_target hq.2
  map_target' x hx := by
    have hx' := hje x.val hx
    refine ⟨e.map_target (modelPoint_mem_target hx'), ?_⟩
    change (e (decode e (j x.val))).val ∈ j.target
    rw [show (e (decode e (j x.val))).val = j x.val from chartPoint_right_inv hx']
    exact j.map_source hx
  left_inv' q hq := by
    rw [modelPoint_val (interior_subset (hjs (j.map_target hq.2))), j.right_inv hq.2]
    exact decode_chart e hq.1
  right_inv' x hx := by
    apply Subtype.ext
    rw [show (e (decode e (j x.val))).val = j x.val from chartPoint_right_inv (hje x.val hx),
      j.left_inv hx, modelPoint_val (interior_subset (hjs hx))]
  open_source := (continuous_subtype_val.comp_continuousOn e.continuousOn_toFun).isOpen_inter_preimage
    e.open_source j.open_target
  open_target := j.open_source.preimage continuous_subtype_val
  continuousOn_toFun := by
    have hInner := j.symm.continuousOn.comp
      ((continuous_subtype_val.comp_continuousOn e.continuousOn_toFun).mono inter_subset_left)
      (fun _ hx => hx.2)
    intro q hq
    exact (continuousAt_modelPoint (hjs (j.map_target hq.2))).comp_continuousWithinAt
      (f := fun r : M => j.symm (e r).val) (hInner q hq)
  continuousOn_invFun := by
    intro x hx
    have hDec := continuousAt_decode hS he (hje x.val hx)
    exact hDec.comp_continuousWithinAt (f := fun r : ModelSpace n a => j r.val)
      (j.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h) x hx)

/-- Both directions of the smooth coordinate change certify compatibility
with every chart in the maximal atlas. -/
private theorem parameterChart_mem (hS : intrinsicBoundary S = ∅)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (j : OpenPartialHomeomorph (Euclidean n) (Euclidean n))
    (hjs : j.source ⊆ interior (modelSet n a))
    (hje : ∀ x ∈ j.source, j x ∈ chartStateDomain e)
    (hj : ContDiffOn ℝ (⊤ : ℕ∞) j j.source)
    (hji : ContDiffOn ℝ (⊤ : ℕ∞) j.symm j.target) :
    parameterChart hS e he j hjs hje ∈ S.smoothStructure.val := by
  let c := parameterChart hS e he j hjs hje
  have hcoord (q : M) (hq : q ∈ c.source) : (c q).val = j.symm (e q).val :=
    modelPoint_val (interior_subset (hjs (j.map_target hq.2)))
  have hec (q : M) (hq : q ∈ c.source) : ChartContDiffAt (⊤ : ℕ∞) e c id q := by
    refine ⟨j.target, j.open_target, hq.2, j.symm, hji, ?_⟩
    filter_upwards [c.open_source.mem_nhds hq] with r hr using (hcoord r hr).symm
  have hce (q : M) (hq : q ∈ c.source) : ChartContDiffAt (⊤ : ℕ∞) c e id q := by
    refine ⟨j.source, j.open_source, ?_, j, hj, ?_⟩
    · change (c q).val ∈ j.source
      rw [hcoord q hq]
      exact j.map_target hq.2
    · filter_upwards [c.open_source.mem_nhds hq] with r hr
      change j (c r).val = (e r).val
      rw [hcoord r hr, j.right_inv hr.2]
  let A := S.smoothStructure.val
  have hmax : maximalExtension (⊤ : ℕ∞) A = A :=
    S.smoothStructure.property.2 _ (maximalExtension_isContDiffAtlas S.smoothStructure.property.1)
      (subset_maximalExtension S.smoothStructure.property.1)
  change c ∈ A
  rw [← hmax]
  intro d hd
  apply contDiffCompatible_of_germs
  · intro q hqc hqd
    exact SmoothManifolds.LocalCoordinateExtension.comp
      (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 e he d hd) hqc.1 hqd)
      (hce q hqc)
  · intro q hqd hqc
    exact SmoothManifolds.LocalCoordinateExtension.comp (hec q hqc)
      (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 d hd e he) hqd hqc.1)

/-- Pass from the columns of a smooth parametrization to the coordinate
components of the fields by differentiating its inverse. -/
private theorem chart_of_parametrization (hS : intrinsicBoundary S = ∅)
    (X : Fin k → SmoothField B) (p : M) (hk : k ≤ n)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source)
    (V : Set (Euclidean n)) (hV : IsOpen V) (y : Euclidean n) (hy : y ∈ V)
    (hVmodel : V ⊆ interior (modelSet n a))
    (f : Euclidean n → Euclidean n) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    (hfy : f y = (e p).val) (hfe : ∀ x ∈ V, f x ∈ chartStateDomain e)
    (hbij : Function.Bijective (fderiv ℝ f y))
    (hfield : ∀ x ∈ V, ∀ i : Fin k,
      fderiv ℝ f x (Pi.single (Fin.castLE hk i) 1) = fieldInChart B e he (X i) (f x)) :
    ∃ (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val),
      p ∈ c.source ∧ ∀ q (hq : q ∈ c.source) (i : Fin k),
        B.fiberCoordinates.equiv c hc q hq ((X i).val q) = Pi.single (Fin.castLE hk i) 1 := by
  have hdf := ((hf.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨j₀, hj₀, hj₀f, hj₀i⟩ := euclidean_inverse (⊤ : ℕ∞) (by simp) f V hV hf
    y hy (fderiv ℝ f y) hdf hbij
  let j := j₀.restrOpen V hV
  have hjf : (j : Euclidean n → Euclidean n) = f := hj₀f
  have hjy : y ∈ j.source := ⟨hj₀, hy⟩
  have hjs : j.source ⊆ interior (modelSet n a) := fun _ hx => hVmodel hx.2
  have hje (x : Euclidean n) (hx : x ∈ j.source) : j x ∈ chartStateDomain e := by
    rw [hjf]
    exact hfe x hx.2
  have hj : ContDiffOn ℝ (⊤ : ℕ∞) j j.source := by
    rw [hjf]
    exact hf.mono inter_subset_right
  have hji : ContDiffOn ℝ (⊤ : ℕ∞) j.symm j.target := hj₀i.mono (fun _ hx => hx.1)
  let c := parameterChart hS e he j hjs hje
  have hc : c ∈ S.smoothStructure.val := parameterChart_mem hS e he j hjs hje hj hji
  refine ⟨c, hc, ⟨hp, ?_⟩, ?_⟩
  · change (e p).val ∈ j.target
    rw [← hfy, ← hjf]
    exact j.map_source hjy
  intro q hq i
  have hchange : (fun r => j.symm (e r).val) =ᶠ[𝓝 q] (fun r => (c r).val) := by
    filter_upwards [c.open_source.mem_nhds hq] with r hr
    exact (modelPoint_val (interior_subset (hjs (j.map_target hr.2)))).symm
  have htrans := TangentBundleStructure.transition_jacobian S B.fiberCoordinates e c he hc
    q hq.1 hq j.target j.symm j.open_target hq.2 hji hchange ((X i).val q)
  rw [htrans]
  let x := j.symm (e q).val
  have hx : x ∈ j.source := j.map_target hq.2
  have hjx : j x = (e q).val := j.right_inv hq.2
  have hv := hfield x hx.2 i
  rw [← hjf, hjx, fieldInChart, decode_chart e hq.1, coefficients, dite_eq_left hq.1] at hv
  rw [← hv, ← hjx]
  exact SmoothManifolds.CommutingFields.parameterChart_inverse_derivative j hj hji x hx _

/-- Translate the parameter domain into the interior of the chart model.
Its derivative is the identity, so it preserves the prescribed columns. -/
private theorem chart_of_centered_parametrization (hS : intrinsicBoundary S = ∅)
    (X : Fin k → SmoothField B) (p : M) (hk : k ≤ n)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source)
    (V : Set (Euclidean n)) (hV : IsOpen V) (h0 : 0 ∈ V)
    (f : Euclidean n → Euclidean n) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    (hf0 : f 0 = (e p).val) (hbij : Function.Bijective (fderiv ℝ f 0))
    (hcols : ∀ x ∈ V, ∀ i : Fin k, fderiv ℝ f x (Pi.single (Fin.castLE hk i) 1) =
      fieldInChart B e he (X i) (f x)) :
    ∃ (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val),
      p ∈ c.source ∧ ∀ q (hq : q ∈ c.source) (i : Fin k),
        B.fiberCoordinates.equiv c hc q hq ((X i).val q) = Pi.single (Fin.castLE hk i) 1 := by
  -- Place the origin of the flow parameters at the old chart point so the
  -- new chart can also use the half-space model when the atlas uses it.
  let z₀ := (e p).val
  let shift : Euclidean n → Euclidean n := fun x => x - z₀
  let g := f ∘ shift
  let V' := shift ⁻¹' V
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) shift := contDiff_id.sub contDiff_const
  have hV' : IsOpen V' := hV.preimage hsmooth.continuous
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g V' :=
    hf.comp hsmooth.contDiffOn (fun _ h => h)
  let D := V' ∩ (g ⁻¹' chartStateDomain e) ∩ interior (modelSet n a)
  have hD : IsOpen D :=
    (hg.continuousOn.isOpen_inter_preimage hV' (chartStateDomain_isOpen hS he)).inter
      isOpen_interior
  have hshift : shift z₀ = 0 := sub_self z₀
  have hg₀ : g z₀ = (e p).val := by
    change f (shift z₀) = _
    rwa [hshift]
  have hz₀ : z₀ ∈ chartStateDomain e := chartPoint_mem_domain hp
  have hDz : z₀ ∈ D :=
    ⟨⟨by simpa only [V', mem_preimage, hshift] using h0, by simpa only [mem_preimage, hg₀] using hz₀⟩,
      chartStateDomain_subset_interior hS he hz₀⟩
  have hdg (x : Euclidean n) (hx : x ∈ V') : fderiv ℝ g x = fderiv ℝ f (shift x) := by
    have hdf := ((hf.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h := (hdf.comp x ((hasFDerivAt_id x).sub_const z₀)).fderiv
    simpa only [g, shift, ContinuousLinearMap.comp_id] using h
  refine chart_of_parametrization hS X p hk e he hp D hD z₀ hDz inter_subset_right g
    (hg.mono fun _ hx => hx.1.1) hg₀ (fun _ hx => hx.1.2) ?_ ?_
  · rw [hdg z₀ hDz.1.1, hshift]
    exact hbij
  · intro x hx i
    rw [hdg x hx.1.1]
    exact hcols (shift x) hx.1.1 i

theorem simultaneous_coordinates : simultaneous_coordinatesType.{u} := by
  classical
  intro n k kind M _ S B hS b hb X p hlin hlocal
  obtain ⟨U, hU, hpU, hbr⟩ := hlocal
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  let L : TangentSpace S p →ₗ[ℝ] Euclidean n :=
    (B.fiberCoordinates.equiv e he p hp).toLinearMap
  have hL : Function.Injective L := (B.fiberCoordinates.equiv e he p hp).injective
  have hlin' : LinearIndependent ℝ (L ∘ (fun i : Fin k => (X i).val p)) :=
    (L.linearIndependent_iff_of_injOn hL.injOn).mpr hlin
  have hk : k ≤ n := by
    obtain ⟨hFinite, hRank⟩ := TangentDerivations.tangent_dimension S p
    let := hFinite
    simpa only [Fintype.card_fin, hRank] using hlin.fintype_card_le_finrank
  let z₀ := (e p).val
  let v := fun i => fieldInChart B e he (X i)
  have hv : (fun i => v i z₀) = L ∘ (fun i : Fin k => (X i).val p) := by
    funext i
    change coefficients B (X i).val e he (decode e (e p).val) = L ((X i).val p)
    rw [decode_chart e hp]
    simp only [coefficients, dite_eq_left hp]
    rfl
  obtain ⟨A, hA⟩ := SmoothManifolds.CommutingFields.linear_completion hk (fun i => v i z₀)
    (by rw [hv]; exact hlin')
  choose H W hW hW₀ hH hH₀ hstate hvelocity hpreserve using
    coordinate_evolution hS b hb X p hU hpU hbr he hp
  obtain ⟨V, hV, h0, f, hf, hf0, hdf0, hcols⟩ :=
    SmoothManifolds.CommutingFields.finite_flow_parametrization hk z₀ A v hA
      H W hW hW₀ hH hH₀ hstate hvelocity hpreserve
  have hbij : Function.Bijective (fderiv ℝ f 0) := by
    rw [hdf0]
    exact A.bijective
  exact ⟨hk, chart_of_centered_parametrization hS X p hk e he hp V hV h0 f hf hf0 hbij hcols⟩

end Geo06.SimultaneousCommutingCoordinates
