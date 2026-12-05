import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.MaximalSmoothFlow
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleStructure
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.VectorFieldDerivations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.CkDependence
import Mathlib.Analysis.Calculus.Deriv.Shift

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.MaximalIntegralCurves
noncomputable section

namespace Geo06.MaximalSmoothFlow

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.VectorFieldData
open Specs.Geo06.MaximalIntegralCurves
open Specs.Geo06.MaximalSmoothFlow
open Set Filter
open scoped Topology ContDiff

universe u

theorem maximal_family_exists_conditional (hExists : maximal_existsType.{u}) :
    maximal_family_existsType.{u} := by
  classical
  intro n kind M _ S B hBoundary X
  choose I γ hγ using hExists S B hBoundary X
  exact ⟨⟨I, γ⟩, hγ⟩

private def translatedInterval (I : D13Unified.OpenTimeInterval) (s : ℝ) :
    D13Unified.OpenTimeInterval where
  carrier := {t | s + t ∈ I.carrier}
  nonempty := by
    obtain ⟨t, ht⟩ := I.nonempty
    refine ⟨t - s, ?_⟩
    change s + (t - s) ∈ I.carrier
    have h : s + (t - s) = t := by ring
    rwa [h]
  ordConnected := I.ordConnected.preimage_mono (fun _ _ h => add_le_add_right h s)
  isOpen := I.isOpen.preimage (continuous_const.add continuous_id)

private theorem integralCurve_translate {n : ℕ} {kind : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n kind M}
    {B : TangentBundleStructure S} {X : SmoothField B}
    {I : D13Unified.OpenTimeInterval} {γ : ℝ → M}
    (hγ : IsIntegralCurveOnValue X I.carrier γ) (s : ℝ) :
    IsIntegralCurveOnValue X (translatedInterval I s).carrier (fun t => γ (s + t)) := by
  refine ⟨hγ.1.comp (continuous_const.add continuous_id).continuousOn (fun _ h => h), ?_⟩
  intro t ht e he hp
  obtain ⟨hc, hd⟩ := hγ.2 (s + t) ht e he hp
  exact ⟨hc.comp t (contDiffAt_const.add contDiffAt_id), hd.comp_const_add s t⟩

theorem lifespan_flow_law_conditional : lifespan_flow_lawType.{u} := by
  intro n kind M _ S B _ X F hF p s hs
  let q := F.curve p s
  obtain ⟨hForward, hEq⟩ := (hF q).2.2.2 (translatedInterval (F.interval p) s)
    (fun t => F.curve p (s + t)) (by simpa [translatedInterval] using hs) (by simp [q])
    (integralCurve_translate (hF p).2.2.1 s)
  have hNeg : -s ∈ (translatedInterval (F.interval p) s).carrier := by
    simpa [translatedInterval] using (hF p).1
  have hBackZero : F.curve q (-s) = p := by
    simpa using (hEq hNeg).trans (by simpa using (hF p).2.1 :
      F.curve p (s + -s) = p)
  obtain ⟨hBackward, _⟩ := (hF p).2.2.2 (translatedInterval (F.interval q) (-s))
    (fun t => F.curve q (-s + t))
    (by simpa [translatedInterval] using hForward hNeg) (by simpa using hBackZero)
    (integralCurve_translate (hF q).2.2.1 (-s))
  refine ⟨subset_antisymm ?_ hForward, fun t ht => hEq ht⟩
  intro t ht
  apply hBackward
  simpa [translatedInterval] using ht

/-- The time domains are open sections of the actual joint domain. -/
private theorem timeDomain_isOpen {M : Type u} [TopologicalSpace M] (F : CurveFamily M)
    (hD : IsOpen (flowDomain F)) (s : ℝ) : IsOpen (timeDomain F s) :=
  hD.preimage (continuous_const.prodMk continuous_id)

/-- Restricting joint product-coordinate smoothness to a fixed time gives a
smooth map between any open source and target restrictions. -/
private theorem timeMap_smooth {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n kind M) (F : CurveFamily M) (s : ℝ)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (g : U → V)
    (hg : ∀ p, (g p).val = F.curve p.val s)
    (hSmooth : ∀ p ∈ U, FlowSmoothAt S F (s, p)) :
    ManifoldSmooth (openSubsetAtlas S.smoothStructure.val U hU)
      (openSubsetAtlas S.smoothStructure.val V hV) g := by
  intro p
  have hi : ContinuousAt (fun q : U => (s, q.val)) p :=
    continuousAt_const.prodMk continuousAt_subtype_val
  have hc : ContinuousAt (fun q : U => F.curve q.val s) p := by
    simpa only [Function.comp_def, flow] using ContinuousAt.comp (f := fun q : U => (s, q.val)) (hSmooth p.val p.property).1 hi
  have hcg : ContinuousAt (fun q : U => (g q).val) p :=
    hc.congr (Eventually.of_forall (fun q => (hg q).symm))
  refine ⟨tendsto_subtype_rng.mpr hcg, ?_⟩
  rintro _ ⟨hne, e, he, rfl⟩ _ ⟨hne', d, hd, rfl⟩ hp hgp
  have hpe : p.val ∈ e.source := by simpa using hp
  have hpd : flow F (s, p.val) ∈ d.source := by simpa [flow, ← hg p] using hgp
  obtain ⟨W, hW, hpW, G, hG, hEq⟩ := (hSmooth p.val p.property).2 e he d hd hpe hpd
  refine ⟨(fun x : Euclidean n => (s, x)) ⁻¹' W,
    hW.preimage (continuous_const.prodMk continuous_id), hpW,
    (fun x => G (s, x)), ?_, ?_⟩
  · exact hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
  · have hEq' := hEq.comp_tendsto
      (continuousAt_const.prodMk continuousAt_subtype_val :
        ContinuousAt (fun q : U => (s, q.val)) p)
    filter_upwards [hEq'] with q hq
    change G (s, (e q.val).val) = (d (g q).val).val
    rw [hg q]
    exact hq

/-- The lifespan and flow laws give the inverse time maps on their domains. -/
private def timeEquiv {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {B : TangentBundleStructure S}
    {X : SmoothField B} (F : CurveFamily M) (hF : IsMaximalFamily X F)
    (hLaw : ∀ (p : M) (s : ℝ), s ∈ (F.interval p).carrier →
      (F.interval (F.curve p s)).carrier = {t | s + t ∈ (F.interval p).carrier} ∧
      ∀ t : ℝ, s + t ∈ (F.interval p).carrier →
        F.curve (F.curve p s) t = F.curve p (s + t)) (s : ℝ) :
    timeDomain F s ≃ timeDomain F (-s) where
  toFun p := ⟨F.curve p.val s, by
    change -s ∈ (F.interval (F.curve p.val s)).carrier
    rw [(hLaw p.val s p.property).1]
    simpa using (hF p.val).1⟩
  invFun q := ⟨F.curve q.val (-s), by
    change s ∈ (F.interval (F.curve q.val (-s))).carrier
    rw [(hLaw q.val (-s) q.property).1]
    simpa using (hF q.val).1⟩
  left_inv p := by
    apply Subtype.ext
    change F.curve (F.curve p.val s) (-s) = p.val
    rw [(hLaw p.val s p.property).2 (-s) (by simpa using (hF p.val).1)]
    simpa using (hF p.val).2.1
  right_inv q := by
    apply Subtype.ext
    change F.curve (F.curve q.val (-s)) s = q.val
    rw [(hLaw q.val (-s) q.property).2 s (by simpa using (hF q.val).1)]
    simpa using (hF q.val).2.1


private theorem time_diffeomorph_of_open_smooth
    (hJoint : domain_open_smoothType.{u}) : time_diffeomorphType.{u} := by
  intro n kind M _ S B hBoundary X F hF s
  obtain ⟨hD, hSmooth⟩ := hJoint S B hBoundary X F hF
  have hLaw := lifespan_flow_law_conditional S B hBoundary X F hF
  let E := timeEquiv F hF hLaw s
  have hU := timeDomain_isOpen F hD s
  have hV := timeDomain_isOpen F hD (-s)
  refine ⟨hU, hV, ⟨E, ?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · exact timeMap_smooth S F s hU hV E (fun _ => rfl) (fun p hp => hSmooth (s, p) hp)
  · exact timeMap_smooth S F (-s) hV hU E.symm (fun _ => rfl)
      (fun p hp => hSmooth (-s, p) hp)

section ModelPoints

variable {n : ℕ} {kind : ModelKind}

private def modelPoint (y : Euclidean n) : ModelSpace n kind := by
  classical
  exact if hy : y ∈ modelSet n kind then ⟨y, hy⟩ else
    ⟨0, by cases kind <;> cases n <;> simp [modelSet, halfSpaceSet]⟩

private theorem modelPoint_val {y : Euclidean n} (hy : y ∈ modelSet n kind) :
    (modelPoint (kind := kind) y).val = y := by
  simp [modelPoint, hy]

private theorem modelPoint_subtype_val (x : ModelSpace n kind) :
    modelPoint x.val = x :=
  Subtype.ext (modelPoint_val x.property)

private theorem continuousAt_modelPoint {y : Euclidean n}
    (hy : y ∈ interior (modelSet n kind)) :
    ContinuousAt (modelPoint (kind := kind)) y := by
  apply tendsto_subtype_rng.mpr
  have hEq : (fun v => (modelPoint (kind := kind) v).val) =ᶠ[𝓝 y] id := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with v hv using modelPoint_val hv
  simp only [modelPoint_val (interior_subset hy)]
  exact tendsto_id.congr' hEq.symm

end ModelPoints

section ChartDomain

variable {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
variable {S : SmoothManifold n kind M}

/-- The ambient image of the chart target is the domain of its coordinate ODE. -/
private def chartStateDomain (e : ModelChart n kind M) : Set (Euclidean n) :=
  Subtype.val '' e.target

private theorem chartPoint_mem_domain {e : ModelChart n kind M} {p : M}
    (hp : p ∈ e.source) : (e p).val ∈ chartStateDomain e :=
  ⟨e p, e.map_source hp, rfl⟩

private theorem modelPoint_mem_target {e : ModelChart n kind M}
    {y : Euclidean n} (hy : y ∈ chartStateDomain e) :
    modelPoint y ∈ e.target := by
  obtain ⟨x, hx, rfl⟩ := hy
  rwa [modelPoint_subtype_val]

private theorem chartPoint_right_inv {e : ModelChart n kind M} {y : Euclidean n}
    (hy : y ∈ chartStateDomain e) : (e (e.symm (modelPoint y))).val = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [modelPoint_subtype_val, e.right_inv hx]

private theorem chartStateDomain_subset_interior (hBoundary : intrinsicBoundary S = ∅)
    {e : ModelChart n kind M} (he : e ∈ S.smoothStructure.val) :
    chartStateDomain e ⊆ interior (modelSet n kind) := by
  rintro _ ⟨x, hx, rfl⟩
  have hSource := e.map_target hx
  have hFace : (e (e.symm x)).val ∉ modelFace n kind := by
    intro h
    have hmem : e.symm x ∈ intrinsicBoundary S := ⟨e, he, hSource, h⟩
    simp [hBoundary] at hmem
  rw [e.right_inv hx] at hFace
  exact not_not.mp (fun h => hFace ((SmoothManifolds.mem_modelFace_iff_not_mem_interior x).mpr h))

private theorem chartStateDomain_isOpen (hBoundary : intrinsicBoundary S = ∅)
    {e : ModelChart n kind M} (he : e ∈ S.smoothStructure.val) :
    IsOpen (chartStateDomain e) := by
  obtain ⟨U, hU, hEq⟩ := isOpen_induced_iff.mp e.open_target
  have hInter : chartStateDomain e = U ∩ interior (modelSet n kind) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨show x ∈ Subtype.val ⁻¹' U from hEq.symm ▸ hx,
        chartStateDomain_subset_interior hBoundary he ⟨x, hx, rfl⟩⟩
    · rintro ⟨hy, hi⟩
      refine ⟨⟨y, interior_subset hi⟩, ?_, rfl⟩
      rw [← hEq]
      exact hy
  rw [hInter]
  exact hU.inter isOpen_interior

end ChartDomain


/- The local chart and continuation argument follows the proof of M06.03 in
   MathGenome, generalized here to charts in either model with empty intrinsic
   boundary. Each Euclidean ODE uses the ambient image of its actual chart. -/
/-- The intrinsic coefficients in a chart, extended by zero when the chart
inverse lies outside the chart source. -/
private def chartCoefficient {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (B : TangentBundleStructure S)
    (X : SmoothField B) (e : ModelChart n kind M) (he : e ∈ S.smoothStructure.val)
    (y : Euclidean n) : Euclidean n := by
  classical
  exact if h : e.symm (modelPoint y) ∈ e.source then
    B.fiberCoordinates.equiv e he _ h (X.val _) else 0

/-- Smoothness of the section gives genuine C-infinity state coefficients on
the actual open chart domain. -/
private theorem chartCoefficient_contDiffOn {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) (B : TangentBundleStructure S)
    (X : SmoothField B) (e : ModelChart n kind M) (he : e ∈ S.smoothStructure.val) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chartCoefficient B X e he) (chartStateDomain e) := by
  intro y hy
  have hp : e.symm (modelPoint y) ∈ e.source := e.map_target (modelPoint_mem_target hy)
  obtain ⟨U, hU, hpU, W, hW, hEq⟩ :=
    SmoothManifolds.VectorFields.field_local_coordinates S B X (e.symm (modelPoint y)) e he hp
  have hv : (e (e.symm (modelPoint y))).val = y := chartPoint_right_inv hy
  have hyU : y ∈ U := hv ▸ hpU
  have hi : ContinuousAt (fun z => e.symm (modelPoint z)) y :=
    (e.continuousAt_symm (modelPoint_mem_target hy)).comp
      (continuousAt_modelPoint (chartStateDomain_subset_interior hBoundary he hy))
  have hEq' := hi.eventually hEq
  have hCW : chartCoefficient B X e he =ᶠ[𝓝 y] W := by
    filter_upwards [(chartStateDomain_isOpen hBoundary he).mem_nhds hy, hEq'] with z hz hzEq
    obtain ⟨hq, hqW⟩ := hzEq
    have hzVal : (e (e.symm (modelPoint z))).val = z :=
      chartPoint_right_inv hz
    unfold chartCoefficient
    rw [dite_eq_left hq]
    exact hqW.symm.trans (congrArg W hzVal)
  exact ((hW.contDiffAt (hU.mem_nhds hyU)).congr_of_eventuallyEq hCW).contDiffWithinAt

/-- The chart ODE is continuous on its recorded open domain. -/
private def chartODE {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) (B : TangentBundleStructure S)
    (X : SmoothField B) (e : ModelChart n kind M) (he : e ∈ S.smoothStructure.val) :
    D13Unified.AutonomousODE (Euclidean n) where
  domain := chartStateDomain e
  isOpen_domain := chartStateDomain_isOpen hBoundary he
  field := fun y => chartCoefficient B X e he y.val
  continuous_field := (chartCoefficient_contDiffOn hBoundary B X e he).continuousOn.domRestrict

/-- Evaluating the chart ODE on its domain recovers precisely its intrinsic coefficients. -/
private theorem chartODE_eval {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) (B : TangentBundleStructure S)
    (X : SmoothField B) (e : ModelChart n kind M) (he : e ∈ S.smoothStructure.val)
    {y : Euclidean n} (hy : y ∈ chartStateDomain e) :
    (chartODE hBoundary B X e he).eval y = chartCoefficient B X e he y := by
  simp [D13Unified.AutonomousODE.eval,
    Specs.D13Unified.Ch01.AutonomousParameters.autonomousEvalValue, chartODE, hy]

/-- Smoothness of the coefficient field on the open chart domain. -/
private theorem chartODE_contDiffOn {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) (B : TangentBundleStructure S)
    (X : SmoothField B) (e : ModelChart n kind M) (he : e ∈ S.smoothStructure.val) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chartODE hBoundary B X e he).eval (chartODE hBoundary B X e he).domain :=
  (chartCoefficient_contDiffOn hBoundary B X e he).congr (fun _ hy => chartODE_eval hBoundary B X e he hy)

/-- Smooth dependence for the canonical Euclidean solution on its maximal
domain inside the chart. -/
private theorem chartODE_flow_regular {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) (B : TangentBundleStructure S)
    (X : SmoothField B) (e : ModelChart n kind M) (he : e ∈ S.smoothStructure.val) :
    IsOpen (D13Unified.Ch06.StateDerivative.flowDomain (chartODE hBoundary B X e he)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Euclidean n => D13Unified.Ch06.StateDerivative.flow (chartODE hBoundary B X e he) q.1 q.2)
      (D13Unified.Ch06.StateDerivative.flowDomain (chartODE hBoundary B X e he)) := by
  have hC := chartODE_contDiffOn hBoundary B X e he
  have hC1 : ContDiffOn ℝ 1 (chartODE hBoundary B X e he).eval (chartODE hBoundary B X e he).domain :=
    hC.of_le (by simp)
  refine ⟨D13Unified.Ch06.C1Dependence.isOpen_flowDomain _ hC1, ?_⟩
  rw [contDiffOn_infty]
  intro k
  by_cases hk : k = 0
  · subst k
    exact (D13Unified.Ch06.CkDependence.autonomous_joint_ck 1 le_rfl _ hC1).of_le (by simp)
  · exact D13Unified.Ch06.CkDependence.autonomous_joint_ck k
      (Nat.one_le_iff_ne_zero.mpr hk) _ (hC.of_le (by simp))

/-- On an open time interval, the intrinsic equation in one chart implies the
same equation in every chart by the transition Jacobian formula. -/
private theorem integralCurve_of_oneChart {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {B : TangentBundleStructure S}
    {X : SmoothField B} {I : D13Unified.OpenTimeInterval} {γ : ℝ → M}
    (e : ModelChart n kind M) (he : e ∈ S.smoothStructure.val)
    (hCont : ContinuousOn γ I.carrier)
    (hLocal : ∀ t ∈ I.carrier, ∃ hp : γ t ∈ e.source,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (e (γ s)).val) t ∧
      HasDerivAt (fun s => (e (γ s)).val)
        (B.fiberCoordinates.equiv e he (γ t) hp (X.val (γ t))) t) :
    IsIntegralCurveOnValue X I.carrier γ := by
  refine ⟨hCont, ?_⟩
  intro t ht d hd hpd
  obtain ⟨hp, hc, hDer⟩ := hLocal t ht
  obtain ⟨U, hU, hpU, G, hG, hRep⟩ := SmoothManifolds.chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 e he d hd) hp hpd
  have hGAt := hG.contDiffAt (hU.mem_nhds hpU)
  have hEq := hRep.comp_tendsto (hCont.continuousAt (I.isOpen.mem_nhds ht))
  have hJac := Geo06.TangentBundleStructure.transition_jacobian S B.fiberCoordinates e d he hd
    (γ t) hp hpd U G hU hpU hG hRep (X.val (γ t))
  refine ⟨(hGAt.comp t hc).congr_of_eventuallyEq hEq.symm, ?_⟩
  rw [hJac]
  exact ((hGAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hDer)
    |>.congr_of_eventuallyEq hEq.symm

/-- Lifting a smooth Euclidean chart solution produces an actual integral
curve on the manifold, with the frozen all-charts definition. -/
private theorem integralCurve_chartLift {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) (B : TangentBundleStructure S)
    (X : SmoothField B) (e : ModelChart n kind M) (he : e ∈ S.smoothStructure.val)
    (I : D13Unified.OpenTimeInterval) (x : ℝ → Euclidean n)
    (hStay : ∀ t ∈ I.carrier, x t ∈ chartStateDomain e)
    (hSmooth : ∀ t ∈ I.carrier, ContDiffAt ℝ (⊤ : ℕ∞) x t)
    (hDer : ∀ t ∈ I.carrier, HasDerivAt x (chartCoefficient B X e he (x t)) t) :
    IsIntegralCurveOnValue X I.carrier (fun t => e.symm (modelPoint (x t))) := by
  have hCont : ContinuousOn (fun t => e.symm (modelPoint (x t))) I.carrier := by
    intro t ht
    have hi : ContinuousAt (fun s => modelPoint (x s)) t :=
      (continuousAt_modelPoint (chartStateDomain_subset_interior hBoundary he (hStay t ht))).comp
        (hSmooth t ht).continuousAt
    exact (ContinuousAt.comp (f := fun s => modelPoint (x s))
      (e.continuousAt_symm (modelPoint_mem_target (hStay t ht))) hi).continuousWithinAt
  apply integralCurve_of_oneChart e he hCont
  intro t ht
  have hp := e.map_target (modelPoint_mem_target (hStay t ht))
  have hEq : (fun s => (e (e.symm (modelPoint (x s)))).val) =ᶠ[𝓝 t] x := by
    have hNear := I.isOpen.mem_nhds ht
    filter_upwards [hNear] with s hs
    exact chartPoint_right_inv (hStay s hs)
  refine ⟨hp, (hSmooth t ht).congr_of_eventuallyEq hEq, ?_⟩
  have hVel : chartCoefficient B X e he (x t) =
      B.fiberCoordinates.equiv e he _ hp (X.val _) := by
    unfold chartCoefficient
    rw [dite_eq_left hp]
  exact ((hDer t ht).congr_of_eventuallyEq hEq).congr_deriv hVel

/-- The canonical Euclidean chart solution lifts on its entire interval. -/
private theorem integralCurve_canonicalChartLift {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) (B : TangentBundleStructure S)
    (X : SmoothField B) (e : ModelChart n kind M) (he : e ∈ S.smoothStructure.val)
    (y : Euclidean n) (hy : y ∈ chartStateDomain e) :
    IsIntegralCurveOnValue X
      (D13Unified.Ch06.StateDerivative.flowInterval (chartODE hBoundary B X e he) y).carrier
      (fun t => e.symm (modelPoint
        (D13Unified.Ch06.StateDerivative.flow (chartODE hBoundary B X e he) t y))) := by
  have hC1 : ContDiffOn ℝ 1 (chartODE hBoundary B X e he).eval (chartODE hBoundary B X e he).domain :=
    (chartODE_contDiffOn hBoundary B X e he).of_le (by simp)
  have hIVP := D13Unified.Ch06.StateDerivative.flow_ivp (chartODE hBoundary B X e he) hC1 hy
  have hReg := chartODE_flow_regular hBoundary B X e he
  have hStay : ∀ t ∈ (D13Unified.Ch06.StateDerivative.flowInterval (chartODE hBoundary B X e he) y).carrier,
      D13Unified.Ch06.StateDerivative.flow (chartODE hBoundary B X e he) t y ∈ chartStateDomain e :=
    hIVP.1.2.1
  apply integralCurve_chartLift hBoundary B X e he _ _ hStay
  · intro t ht
    have hMem : (t, y) ∈ D13Unified.Ch06.StateDerivative.flowDomain (chartODE hBoundary B X e he) := ⟨hy, ht⟩
    have hAt := hReg.2.contDiffAt (hReg.1.mem_nhds hMem)
    exact ContDiffAt.comp (f := fun s : ℝ => (s, y)) t hAt
      (contDiffAt_id.prodMk contDiffAt_const)
  · intro t ht
    have hDer := hIVP.1.2.2 t ht
    simpa only [D13Unified.AutonomousODE.toODE_eval, chartODE_eval hBoundary B X e he (hStay t ht)]
      using hDer

/-- The canonical chart solution is a restriction of the maximal manifold curve. -/
private theorem canonicalChartLift_restricts {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) {B : TangentBundleStructure S}
    {X : SmoothField B} (F : CurveFamily M) (hF : IsMaximalFamily X F)
    (e : ModelChart n kind M) (he : e ∈ S.smoothStructure.val)
    (p : M) (hp : p ∈ e.source) :
    (D13Unified.Ch06.StateDerivative.flowInterval (chartODE hBoundary B X e he) (e p).val).carrier ⊆
        (F.interval p).carrier ∧
      EqOn (F.curve p)
        (fun t => e.symm (modelPoint
          (D13Unified.Ch06.StateDerivative.flow (chartODE hBoundary B X e he) t (e p).val)))
        (D13Unified.Ch06.StateDerivative.flowInterval (chartODE hBoundary B X e he) (e p).val).carrier := by
  have hy : (e p).val ∈ chartStateDomain e := chartPoint_mem_domain hp
  have hC1 : ContDiffOn ℝ 1 (chartODE hBoundary B X e he).eval (chartODE hBoundary B X e he).domain :=
    (chartODE_contDiffOn hBoundary B X e he).of_le (by simp)
  have hIVP := D13Unified.Ch06.StateDerivative.flow_ivp (chartODE hBoundary B X e he) hC1 hy
  apply (hF p).2.2.2 _ _ hIVP.2.1
  · have hZero : D13Unified.Ch06.StateDerivative.flow (chartODE hBoundary B X e he) 0 (e p).val = (e p).val :=
      hIVP.2.2
    rw [hZero]
    rw [modelPoint_subtype_val]
    exact e.left_inv hp
  · exact integralCurve_canonicalChartLift hBoundary B X e he (e p).val hy

/-- Every pair in a chart solution domain, with initial point in that chart,
is in the maximal manifold domain and has the expected value there. -/
private theorem chartFlow_agrees {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) {B : TangentBundleStructure S}
    {X : SmoothField B} (F : CurveFamily M) (hF : IsMaximalFamily X F)
    (e : ModelChart n kind M) (he : e ∈ S.smoothStructure.val)
    (z : ℝ × M) (hp : z.2 ∈ e.source)
    (hz : (z.1, (e z.2).val) ∈ D13Unified.Ch06.StateDerivative.flowDomain (chartODE hBoundary B X e he)) :
    z ∈ flowDomain F ∧
      flow F z = e.symm (modelPoint
        (D13Unified.Ch06.StateDerivative.flow (chartODE hBoundary B X e he) z.1 (e z.2).val)) := by
  have h := canonicalChartLift_restricts hBoundary F hF e he z.2 hp
  exact ⟨h.1 hz.2, h.2 hz.2⟩

/-- Each chart solution domain pulls back to an open neighborhood contained in
the manifold flow domain. In particular the domain is a neighborhood of every
zero-time pair, before any continuation argument along nonzero times. -/
private theorem flowDomain_mem_nhds_zero {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) {B : TangentBundleStructure S}
    {X : SmoothField B} (F : CurveFamily M) (hF : IsMaximalFamily X F) (p : M) :
    flowDomain F ∈ 𝓝 ((0 : ℝ), p) := by
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  have hC1 : ContDiffOn ℝ 1 (chartODE hBoundary B X e he).eval (chartODE hBoundary B X e he).domain :=
    (chartODE_contDiffOn hBoundary B X e he).of_le (by simp)
  have hIVP := D13Unified.Ch06.StateDerivative.flow_ivp (chartODE hBoundary B X e he) hC1 (chartPoint_mem_domain hp)
  have hReg := chartODE_flow_regular hBoundary B X e he
  have hCoord : ContinuousAt (fun z : ℝ × M => (z.1, (e z.2).val)) (0, p) :=
    continuousAt_fst.prodMk
      (continuous_subtype_val.continuousAt.comp ((e.continuousAt hp).comp continuousAt_snd))
  have hNear := hCoord.preimage_mem_nhds (hReg.1.mem_nhds ⟨chartPoint_mem_domain hp, hIVP.2.1⟩)
  filter_upwards [hNear, (e.open_source.preimage continuous_snd).mem_nhds hp] with z hz hzp
  exact (chartFlow_agrees hBoundary F hF e he z hzp hz).1

/-- In a chart solution neighborhood the manifold flow is genuinely continuous
in both variables, by equality with the lifted canonical Euclidean solution. -/
private theorem flow_continuousAt_of_chartFlow {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) {B : TangentBundleStructure S}
    {X : SmoothField B} (F : CurveFamily M) (hF : IsMaximalFamily X F)
    (e : ModelChart n kind M) (he : e ∈ S.smoothStructure.val)
    (z : ℝ × M) (hp : z.2 ∈ e.source)
    (hz : (z.1, (e z.2).val) ∈ D13Unified.Ch06.StateDerivative.flowDomain (chartODE hBoundary B X e he)) :
    ContinuousAt (flow F) z := by
  let A : ℝ × M → ℝ × Euclidean n := fun w => (w.1, (e w.2).val)
  let Ψ : ℝ × Euclidean n → Euclidean n :=
    fun w => D13Unified.Ch06.StateDerivative.flow (chartODE hBoundary B X e he) w.1 w.2
  have hA : ContinuousAt A z := continuousAt_fst.prodMk
    (continuous_subtype_val.continuousAt.comp ((e.continuousAt hp).comp continuousAt_snd))
  have hReg := chartODE_flow_regular hBoundary B X e he
  have hΨ : ContinuousAt Ψ (A z) := hReg.2.continuousOn.continuousAt (hReg.1.mem_nhds hz)
  have hC1 : ContDiffOn ℝ 1 (chartODE hBoundary B X e he).eval (chartODE hBoundary B X e he).domain :=
    (chartODE_contDiffOn hBoundary B X e he).of_le (by simp)
  have hIVP := D13Unified.Ch06.StateDerivative.flow_ivp (chartODE hBoundary B X e he) hC1 hz.1
  have hState : Ψ (A z) ∈ chartStateDomain e := hIVP.1.2.1 z.1 hz.2
  have hModel : ContinuousAt (fun w => modelPoint (Ψ (A w))) z :=
    (continuousAt_modelPoint (chartStateDomain_subset_interior hBoundary he hState)).comp
      (f := Ψ ∘ A) (hΨ.comp hA)
  have hLift : ContinuousAt (fun w => e.symm (modelPoint (Ψ (A w)))) z :=
    ContinuousAt.comp (f := fun w => modelPoint (Ψ (A w)))
      (e.continuousAt_symm (modelPoint_mem_target hState)) hModel
  have hEq : flow F =ᶠ[𝓝 z] (fun w => e.symm (modelPoint (Ψ (A w)))) := by
    filter_upwards [hA.preimage_mem_nhds (hReg.1.mem_nhds hz),
      (e.open_source.preimage continuous_snd).mem_nhds hp] with w hw hwp
    exact (chartFlow_agrees hBoundary F hF e he w hwp hw).2
  exact hLift.congr hEq.symm

/-- Joint continuity at each point of the zero-time slice. -/
private theorem flow_continuousAt_zero {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) {B : TangentBundleStructure S}
    {X : SmoothField B} (F : CurveFamily M) (hF : IsMaximalFamily X F) (p : M) :
    ContinuousAt (flow F) ((0 : ℝ), p) := by
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  have hC1 : ContDiffOn ℝ 1 (chartODE hBoundary B X e he).eval (chartODE hBoundary B X e he).domain :=
    (chartODE_contDiffOn hBoundary B X e he).of_le (by simp)
  have hIVP := D13Unified.Ch06.StateDerivative.flow_ivp (chartODE hBoundary B X e he) hC1 (chartPoint_mem_domain hp)
  exact flow_continuousAt_of_chartFlow hBoundary F hF e he (0, p) hp ⟨chartPoint_mem_domain hp, hIVP.2.1⟩

/-- The flow is smooth in all compatible charts at time zero. -/
private theorem flow_smoothAt_zero {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) {B : TangentBundleStructure S}
    {X : SmoothField B} (F : CurveFamily M) (hF : IsMaximalFamily X F) (p : M) :
    FlowSmoothAt S F ((0 : ℝ), p) := by
  have hc := flow_continuousAt_zero hBoundary F hF p
  refine ⟨hc, ?_⟩
  intro e he d hd hp hpd
  have hZero : flow F (0, p) = p := (hF p).2.1
  rw [hZero] at hpd
  obtain ⟨V, hV, hpV, G, hG, hRep⟩ := SmoothManifolds.chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 e he d hd) hp hpd
  let A : ℝ × M → ℝ × Euclidean n := fun w => (w.1, (e w.2).val)
  let Ψ : ℝ × Euclidean n → Euclidean n :=
    fun w => D13Unified.Ch06.StateDerivative.flow (chartODE hBoundary B X e he) w.1 w.2
  let D := D13Unified.Ch06.StateDerivative.flowDomain (chartODE hBoundary B X e he)
  have hReg := chartODE_flow_regular hBoundary B X e he
  have hC1 : ContDiffOn ℝ 1 (chartODE hBoundary B X e he).eval (chartODE hBoundary B X e he).domain :=
    (chartODE_contDiffOn hBoundary B X e he).of_le (by simp)
  have hIVP := D13Unified.Ch06.StateDerivative.flow_ivp (chartODE hBoundary B X e he) hC1 (chartPoint_mem_domain hp)
  have hMem : (0, (e p).val) ∈ D := ⟨chartPoint_mem_domain hp, hIVP.2.1⟩
  have hΦZero : Ψ (0, (e p).val) = (e p).val := hIVP.2.2
  have hDom : IsOpen (D ∩ Ψ ⁻¹' V) := hReg.2.continuousOn.isOpen_inter_preimage hReg.1 hV
  refine ⟨D ∩ Ψ ⁻¹' V, hDom, ⟨hMem, by change Ψ (0, (e p).val) ∈ V; rw [hΦZero]; exact hpV⟩,
    G ∘ Ψ, hG.comp (hReg.2.mono inter_subset_left) (fun _ h => h.2), ?_⟩
  have hA : ContinuousAt A (0, p) := continuousAt_fst.prodMk
    (continuous_subtype_val.continuousAt.comp ((e.continuousAt hp).comp continuousAt_snd))
  have hRep' := hRep.comp_tendsto (show Filter.Tendsto (flow F) (𝓝 (0, p)) (𝓝 p) by
    simpa only [ContinuousAt, hZero] using hc)
  filter_upwards [hA.preimage_mem_nhds (hReg.1.mem_nhds hMem),
    (e.open_source.preimage continuous_snd).mem_nhds hp, hRep'] with w hw hwp hwRep
  have hAgree := (chartFlow_agrees hBoundary F hF e he w hwp hw).2
  have hIVPw := D13Unified.Ch06.StateDerivative.flow_ivp (chartODE hBoundary B X e he) hC1 hw.1
  have hState : Ψ (A w) ∈ chartStateDomain e := hIVPw.1.2.1 w.1 hw.2
  have hCoord : (e (flow F w)).val = Ψ (A w) := by
    rw [hAgree]
    exact chartPoint_right_inv hState
  change G (Ψ (A w)) = (d (flow F w)).val
  rw [← hCoord]
  exact hwRep


/-- A regular point has both a genuine domain neighborhood and joint smoothness. -/
private def FlowRegularAt {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n kind M) (F : CurveFamily M) (z : ℝ × M) : Prop :=
  flowDomain F ∈ 𝓝 z ∧ FlowSmoothAt S F z

/-- Restarting at a regular time and following a chart solution preserves
regularity. The actual lifespan identity supplies every domain restriction. -/
private theorem flowRegularAt_restart {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) {B : TangentBundleStructure S}
    {X : SmoothField B} (F : CurveFamily M) (hF : IsMaximalFamily X F)
    (p : M) (s t : ℝ) (hs : FlowRegularAt S F (s, p))
    (e : ModelChart n kind M) (he : e ∈ S.smoothStructure.val)
    (hp : F.curve p s ∈ e.source)
    (ht : (t - s, (e (F.curve p s)).val) ∈
      D13Unified.Ch06.StateDerivative.flowDomain (chartODE hBoundary B X e he)) :
    FlowRegularAt S F (t, p) := by
  let Q : ℝ × M → M := fun w => F.curve w.2 s
  let A : ℝ × M → ℝ × Euclidean n := fun w => (w.1 - s, (e (Q w)).val)
  let Ψ : ℝ × Euclidean n → Euclidean n := fun v =>
    D13Unified.Ch06.StateDerivative.flow (chartODE hBoundary B X e he) v.1 v.2
  let D := D13Unified.Ch06.StateDerivative.flowDomain (chartODE hBoundary B X e he)
  have hReg := chartODE_flow_regular hBoundary B X e he
  have hC1 : ContDiffOn ℝ 1 (chartODE hBoundary B X e he).eval (chartODE hBoundary B X e he).domain :=
    (chartODE_contDiffOn hBoundary B X e he).of_le (by simp)
  have hi : ContinuousAt (fun w : ℝ × M => (s, w.2)) (t, p) :=
    continuousAt_const.prodMk continuousAt_snd
  have hQ : ContinuousAt Q (t, p) :=
    ContinuousAt.comp (f := fun w : ℝ × M => (s, w.2)) (x := (t, p)) hs.2.1 hi
  have hA : ContinuousAt A (t, p) :=
    (continuousAt_fst.sub continuousAt_const).prodMk
      (continuous_subtype_val.continuousAt.comp ((e.continuousAt hp).comp (f := Q) hQ))
  have hNear : ∀ᶠ w in 𝓝 (t, p), w ∈ flowDomain F ∧
      flow F w = e.symm (modelPoint (Ψ (A w))) := by
    have hFixed := (continuousAt_const.prodMk continuousAt_snd :
      ContinuousAt (fun w : ℝ × M => (s, w.2)) (t, p)).preimage_mem_nhds hs.1
    filter_upwards [hFixed, hA.preimage_mem_nhds (hReg.1.mem_nhds ht),
      hQ.preimage_mem_nhds (e.open_source.mem_nhds hp)] with w hw hwA hwQ
    have hLaw := lifespan_flow_law_conditional S B hBoundary X F hF w.2 s hw
    have hChart := chartFlow_agrees hBoundary F hF e he (w.1 - s, Q w) hwQ hwA
    have hsum : s + (w.1 - s) = w.1 := by ring
    have hDom : w ∈ flowDomain F := by
      have hh := hChart.1
      change w.1 - s ∈ (F.interval (F.curve w.2 s)).carrier at hh
      rw [hLaw.1] at hh
      simpa only [mem_ofPred_eq, flowDomain, hsum] using hh
    refine ⟨hDom, ?_⟩
    have hVal := hLaw.2 (w.1 - s) (by simpa only [flowDomain, mem_ofPred_eq, hsum] using hDom)
    exact (show flow F w = flow F (w.1 - s, Q w) by
      simpa only [flow, Q, hsum] using hVal.symm).trans hChart.2
  have hState : Ψ (A (t, p)) ∈ chartStateDomain e :=
    (D13Unified.Ch06.StateDerivative.flow_ivp (chartODE hBoundary B X e he) hC1 ht.1).1.2.1 _ ht.2
  have hΨ : ContinuousAt Ψ (A (t, p)) :=
    hReg.2.continuousOn.continuousAt (hReg.1.mem_nhds ht)
  have hLift : ContinuousAt (fun w => e.symm (modelPoint (Ψ (A w)))) (t, p) :=
    (e.continuousAt_symm (modelPoint_mem_target hState)).comp (f := fun w => modelPoint (Ψ (A w)))
      ((continuousAt_modelPoint (chartStateDomain_subset_interior hBoundary he hState)).comp
        (f := Ψ ∘ A) (hΨ.comp hA))
  have hEq : flow F =ᶠ[𝓝 (t, p)] (fun w => e.symm (modelPoint (Ψ (A w)))) :=
    hNear.mono (fun _ h => h.2)
  have hc : ContinuousAt (flow F) (t, p) := hLift.congr hEq.symm
  have hCoord : (fun w => (e (flow F w)).val) =ᶠ[𝓝 (t, p)] (Ψ ∘ A) := by
    filter_upwards [hNear, hA.preimage_mem_nhds (hReg.1.mem_nhds ht)] with w hw hwA
    rw [hw.2]
    exact chartPoint_right_inv
      ((D13Unified.Ch06.StateDerivative.flow_ivp (chartODE hBoundary B X e he) hC1 hwA.1).1.2.1 _ hwA.2)
  have hpOut : flow F (t, p) ∈ e.source := by
    rw [hEq.eq_of_nhds]
    exact e.map_target (modelPoint_mem_target hState)
  refine ⟨hNear.mono (fun _ h => h.1), hc, ?_⟩
  intro a ha d hd hpa hpd
  obtain ⟨V, hV, hpV, K, hK, hKrep⟩ := hs.2.2 a ha e he hpa hp
  obtain ⟨T, hT, hpT, L, hL, hLrep⟩ := SmoothManifolds.chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 e he d hd) hpOut hpd
  let J : ℝ × Euclidean n → ℝ × Euclidean n := fun v => (s, v.2)
  let H : ℝ × Euclidean n → ℝ × Euclidean n := fun v => (v.1 - s, K (J v))
  let W₀ := J ⁻¹' V
  have hW₀ : IsOpen W₀ := hV.preimage (continuous_const.prodMk continuous_snd)
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) H W₀ :=
    (contDiff_fst.sub contDiff_const).contDiffOn.prodMk
      (hK.comp (contDiff_const.prodMk contDiff_snd).contDiffOn (fun _ h => h))
  let W₁ := W₀ ∩ H ⁻¹' D
  have hW₁ : IsOpen W₁ := hH.continuousOn.isOpen_inter_preimage hW₀ hReg.1
  have hΨH : ContDiffOn ℝ (⊤ : ℕ∞) (Ψ ∘ H) W₁ :=
    hReg.2.comp (hH.mono inter_subset_left) (fun _ h => h.2)
  let W := W₁ ∩ (Ψ ∘ H) ⁻¹' T
  have hW : IsOpen W := hΨH.continuousOn.isOpen_inter_preimage hW₁ hT
  have hHval : H (t, (a p).val) = A (t, p) := by
    apply Prod.ext
    · rfl
    · exact hKrep.eq_of_nhds
  have hCenter : (t, (a p).val) ∈ W := by
    refine ⟨⟨hpV, ?_⟩, ?_⟩
    · change H (t, (a p).val) ∈ D
      rw [hHval]
      exact ht
    · change Ψ (H (t, (a p).val)) ∈ T
      rw [hHval]
      have hval : (e (flow F (t, p))).val = Ψ (A (t, p)) := hCoord.eq_of_nhds
      rwa [← hval]
  refine ⟨W, hW, hCenter, L ∘ (Ψ ∘ H),
    hL.comp (hΨH.mono inter_subset_left) (fun _ h => h.2), ?_⟩
  have hKrep' := hKrep.comp_tendsto
    (continuousAt_const.prodMk continuousAt_snd :
      ContinuousAt (fun w : ℝ × M => (s, w.2)) (t, p))
  have hLrep' := hLrep.comp_tendsto hc
  filter_upwards [hKrep', hCoord, hLrep'] with w hwK hwCoord hwL
  change L (Ψ (H (w.1, (a w.2).val))) = (d (flow F w)).val
  have hHw : H (w.1, (a w.2).val) = A w := by
    apply Prod.ext
    · rfl
    · exact hwK
  change (e (flow F w)).val = Ψ (A w) at hwCoord
  rw [hHw, ← hwCoord]
  exact hwL


/-- Regular times exhaust each connected lifespan. Local chart continuation
makes this set open; continuity of the original curve makes it closed. -/
private theorem flowRegularAt_of_mem {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (hBoundary : intrinsicBoundary S = ∅) {B : TangentBundleStructure S}
    {X : SmoothField B} (F : CurveFamily M) (hF : IsMaximalFamily X F)
    (p : M) (t : ℝ) (ht : t ∈ (F.interval p).carrier) :
    FlowRegularAt S F (t, p) := by
  let I := (F.interval p).carrier
  let T : Set I := {a | FlowRegularAt S F (a.val, p)}
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp
    (F.interval p).ordConnected.isPreconnected
  have hZero : FlowRegularAt S F (0, p) :=
    ⟨flowDomain_mem_nhds_zero hBoundary F hF p, flow_smoothAt_zero hBoundary F hF p⟩
  have hStart (a : I) (e : ModelChart n kind M)
      (he : e ∈ S.smoothStructure.val) (hp : F.curve p a.val ∈ e.source) :
      (0, (e (F.curve p a.val)).val) ∈
        D13Unified.Ch06.StateDerivative.flowDomain (chartODE hBoundary B X e he) := by
    have hC1 : ContDiffOn ℝ 1 (chartODE hBoundary B X e he).eval (chartODE hBoundary B X e he).domain :=
      (chartODE_contDiffOn hBoundary B X e he).of_le (by simp)
    exact ⟨chartPoint_mem_domain hp,
      (D13Unified.Ch06.StateDerivative.flow_ivp (chartODE hBoundary B X e he) hC1 (chartPoint_mem_domain hp)).2.1⟩
  have hOpen : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (F.curve p a.val)
    have hReg := chartODE_flow_regular hBoundary B X e he
    have hA : ContinuousAt (fun b : I => (b.val - a.val, (e (F.curve p a.val)).val)) a :=
      (continuousAt_subtype_val.sub continuousAt_const).prodMk continuousAt_const
    have hNear : ∀ᶠ b : I in 𝓝 a,
        (b.val - a.val, (e (F.curve p a.val)).val) ∈
          D13Unified.Ch06.StateDerivative.flowDomain (chartODE hBoundary B X e he) :=
      hA.preimage_mem_nhds (hReg.1.mem_nhds (by simpa using hStart a e he hp))
    filter_upwards [hNear] with b hb
    exact flowRegularAt_restart hBoundary F hF p a.val b.val ha e he hp hb
  have hClosed : IsClosed T := by
    apply isClosed_of_closure_subset
    intro a ha
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (F.curve p a.val)
    have hReg := chartODE_flow_regular hBoundary B X e he
    have hγ : Continuous (fun b : I => F.curve p b.val) :=
      (hF p).2.2.1.1.domRestrict
    have hE : ContinuousAt (fun b : I => (e (F.curve p b.val)).val) a :=
      continuous_subtype_val.continuousAt.comp
        ((e.continuousAt hp).comp (f := fun b : I => F.curve p b.val)
          (x := a) hγ.continuousAt)
    have hA : ContinuousAt (fun b : I => (a.val - b.val, (e (F.curve p b.val)).val)) a :=
      (continuousAt_const.sub continuousAt_subtype_val).prodMk hE
    have hNear := hA.preimage_mem_nhds
      (hReg.1.mem_nhds (by simpa using hStart a e he hp))
    have hSource := hγ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)
    obtain ⟨b, ⟨hb, hbp⟩, hbT⟩ := mem_closure_iff_nhds.mp ha _ (inter_mem hNear hSource)
    exact flowRegularAt_restart hBoundary F hF p b.val a.val hbT e he hbp hb
  have hAll : T = univ :=
    (show IsClopen T from ⟨hClosed, hOpen⟩).eq_univ ⟨⟨0, (hF p).1⟩, hZero⟩
  exact (show (⟨t, ht⟩ : I) ∈ T from hAll ▸ mem_univ _)

/-- The maximal manifold flow is jointly smooth on its open domain. -/
theorem domain_open_smooth_conditional : domain_open_smoothType.{u} := by
  intro n kind M _ S B hBoundary X F hF
  have hReg : ∀ z ∈ flowDomain F, FlowRegularAt S F z := by
    rintro ⟨t, p⟩ ht
    exact flowRegularAt_of_mem hBoundary F hF p t ht
  exact ⟨isOpen_iff_mem_nhds.mpr (fun z hz => (hReg z hz).1),
    fun z hz => (hReg z hz).2⟩


theorem time_diffeomorph_conditional : time_diffeomorphType.{u} :=
  time_diffeomorph_of_open_smooth domain_open_smooth_conditional

end Geo06.MaximalSmoothFlow

universe v8_closure_1a64b5885adfb488_u0
theorem _root_.«Geo06».«MaximalSmoothFlow».«domain_open_smooth» : _root_.«Specs».«Geo06».«MaximalSmoothFlow».«domain_open_smoothType».{v8_closure_1a64b5885adfb488_u0} :=
  @_root_.«Geo06».«MaximalSmoothFlow».«domain_open_smooth_conditional».{v8_closure_1a64b5885adfb488_u0}
theorem _root_.«Geo06».«MaximalSmoothFlow».«lifespan_flow_law» : _root_.«Specs».«Geo06».«MaximalSmoothFlow».«lifespan_flow_lawType».{v8_closure_1a64b5885adfb488_u0} :=
  @_root_.«Geo06».«MaximalSmoothFlow».«lifespan_flow_law_conditional».{v8_closure_1a64b5885adfb488_u0}
theorem _root_.«Geo06».«MaximalSmoothFlow».«maximal_family_exists» : _root_.«Specs».«Geo06».«MaximalSmoothFlow».«maximal_family_existsType».{v8_closure_1a64b5885adfb488_u0} :=
  @_root_.«Geo06».«MaximalSmoothFlow».«maximal_family_exists_conditional».{v8_closure_1a64b5885adfb488_u0} (@_root_.«Geo06».«MaximalIntegralCurves».«maximal_exists».{v8_closure_1a64b5885adfb488_u0})
theorem _root_.«Geo06».«MaximalSmoothFlow».«time_diffeomorph» : _root_.«Specs».«Geo06».«MaximalSmoothFlow».«time_diffeomorphType».{v8_closure_1a64b5885adfb488_u0} :=
  @_root_.«Geo06».«MaximalSmoothFlow».«time_diffeomorph_conditional».{v8_closure_1a64b5885adfb488_u0}
