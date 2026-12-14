import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FlowIsometry
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.JacobiVariation

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Geo0701.FlowIsometry

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
  SmoothManifolds.IntegralCurveData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
  P202.ScalarData P202.CurveConnectionData
open Specs.Geo0701.ParallelFlow Specs.Geo0701.FlowIsometry Set Filter
open scoped Topology

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

theorem time_smooth : time_smoothType.{u} := by
  intro n M _ S F hF t x
  have hi : ContinuousAt (fun y : M => (t,y)) x :=
    continuousAt_const.prodMk continuousAt_id
  refine ⟨(hF (t,x)).1.comp hi, ?_⟩
  intro e he d hd hx hy
  obtain ⟨U, hU, hp, G, hG, heq⟩ := (hF (t,x)).2 e he d hd hx hy
  have hline : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euclidean n => (t,y)) :=
    contDiff_const.prodMk contDiff_id
  exact ⟨_, hU.preimage hline.continuous, hp, fun y => G (t,y),
    hG.comp hline.contDiffOn (fun _ h => h), heq.comp_tendsto hi⟩

private theorem flow_velocity (g : RiemannianMetric S) (b : GlobalSmooth S)
    (C : Connection (tangentBundle S)) (F : CurveFamily M)
    (hF : IsGlobalGradientFlow S g C b F)
    (t : ℝ) (x : M) (d : ModelChart n .euclidean M)
    (hd : d ∈ S.smoothStructure.val) (hy : F.curve x t ∈ d.source) :
    HasDerivAt (fun s => (d (F.curve x s)).val)
      ((tangentStructure S).fiberCoordinates.equiv d hd (F.curve x t) hy
        ((gradient g b).val (F.curve x t))) t := by
  have h : IsIntegralCurveOn (originalField S (gradient g b)) univ (F.curve x) :=
    hF.global_domain x ▸ (hF.maximal x).2.2.1
  exact (h.2 t (mem_univ t) d hd hy).2

private theorem eventuallyEq_in_chart (e : ModelChart n .euclidean M)
    {x : M} (hx : x ∈ e.source) {f g : Euclidean n → Euclidean n}
    (h : (fun y => f (e y).val) =ᶠ[𝓝 x] (fun y => g (e y).val)) :
    f =ᶠ[𝓝 (e x).val] g := by
  let i : Euclidean n → ModelSpace n .euclidean := fun y => ⟨y, mem_univ y⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  have hj : ContinuousAt (fun y => e.symm (i y)) (e x).val :=
    (e.continuousAt_symm (e.map_source hx)).comp
      (f := i) (show ContinuousAt i (e x).val from hi.continuousAt)
  have hj' : Tendsto (fun y => e.symm (i y)) (𝓝 (e x).val) (𝓝 x) := by
    simpa only [show i (e x).val = e x from Subtype.ext rfl, e.left_inv hx] using hj.tendsto
  have ht : ∀ᶠ y in 𝓝 (e x).val, i y ∈ e.target :=
    hi.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (e.map_source hx))
  filter_upwards [h.comp_tendsto hj', ht] with y hy hyt
  simpa only [Function.comp_def, e.right_inv hyt] using hy

theorem flow_differential : flow_differentialType.{u} := by
  intro n M _ S g C b F hF hs t x e he d hd hx hy G hG heq a v
  let E := (tangentStructure S).fiberCoordinates.equiv e he x hx
  let D := (tangentStructure S).fiberCoordinates.equiv d hd (F.curve x t) hy
  let L := fderiv ℝ G (t, (e x).val)
  have ht : L (1, 0) = D ((gradient g b).val (F.curve x t)) := by
    have hc : ContinuousAt (fun s : ℝ => (s,x)) t :=
      continuousAt_id.prodMk continuousAt_const
    have hline : HasDerivAt (fun s : ℝ => (s, (e x).val)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (e x).val)
    have hv := hG.hasFDerivAt.comp_hasDerivAt t hline
    exact (hv.congr_of_eventuallyEq (heq.comp_tendsto hc).symm).unique
      (flow_velocity g b C F hF t x d hd hy)
  have hv : L (0, E v) = D (SmoothManifolds.differential S S _ (hs t) x v) := by
    obtain ⟨U, hU, hp, H, hH, hHeq⟩ := (hs t x).2 e he d hd hx hy
    have hc : ContinuousAt (fun y : M => (t,y)) x :=
      continuousAt_const.prodMk continuousAt_id
    have hGH : (fun y : Euclidean n => G (t,y)) =ᶠ[𝓝 (e x).val] H :=
      eventuallyEq_in_chart e hx ((heq.comp_tendsto hc).trans hHeq.symm)
    have hline : HasFDerivAt (fun y : Euclidean n => (t,y))
        ((0 : Euclidean n →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Euclidean n)))
        (e x).val := (hasFDerivAt_const t (e x).val).prodMk (hasFDerivAt_id _)
    have hder := (hG.hasFDerivAt.comp (e x).val hline).congr_of_eventuallyEq hGH.symm
    have hcoord := SmoothManifolds.differential_jacobian S S
      (fun y => F.curve y t) (hs t) x _ (SmoothManifolds.differential_spec S S _ (hs t) x)
      e d he hd hx hy E D
      ((tangentStructure S).fiberCoordinates.isCoordinates e he x hx)
      ((tangentStructure S).fiberCoordinates.isCoordinates d hd (F.curve x t) hy)
      U H hU hp hH hHeq v
    rw [hder.fderiv] at hcoord
    exact hcoord.symm
  change L (a, E v) = D (a • _ + _)
  have hp : (a, E v) = a • (1, (0 : Euclidean n)) + (0, E v) := by simp
  rw [hp, map_add, map_smul, ht, hv, map_add, map_smul]

/-- Apply the torsion-free mixed derivative identity to a flow variation. -/
private theorem parallel_differential_of_curve
    (g : RiemannianMetric S) (b : GlobalSmooth S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (hparallel : ∀ Y : Field S, C.cov Y (gradient g b) = 0)
    (F : CurveFamily M) (hF : IsGlobalGradientFlow S g C b F)
    (hs : ∀ t, IsSmoothMap S S (fun x => F.curve x t))
    (c : ℝ → M) (hc : ContinuousAt c 0) (v : TangentSpace S (c 0))
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val) (hx : c 0 ∈ e.source)
    (hc' : HasDerivAt (fun s => (e (c s)).val)
      ((tangentStructure S).fiberCoordinates.equiv e he (c 0) hx v) 0)
    (hcs : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (e (c s)).val) 0) (t : ℝ) :
    HasCovariantDerivativeAt C (F.curve (c 0))
      (fun s => SmoothManifolds.differential S S _ (hs s) (c 0) v) t 0 := by
  let Q : ℝ × ℝ → M := fun z => F.curve (c z.1) z.2
  let J (r : ℝ) : TangentSpace S (Q (0,r)) :=
    SmoothManifolds.differential S S _ (hs r) (c 0) v
  let T (s : ℝ) : TangentSpace S (Q (s,t)) := (gradient g b).val (Q (s,t))
  have hQ (r : ℝ) : ContinuousAt Q (0,r) := by
    have hi : ContinuousAt (fun z : ℝ × ℝ => (z.2,c z.1)) (0,r) :=
      continuousAt_snd.prodMk (hc.comp (f := Prod.fst) continuousAt_fst)
    exact (hF.smooth (r,c 0)).1.comp (f := fun z : ℝ × ℝ => (z.2,c z.1)) hi
  have hsm (r : ℝ) (d : ModelChart n .euclidean M)
      (hd : d ∈ S.smoothStructure.val) (hy : Q (0,r) ∈ d.source) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (d (Q z)).val) (0,r) := by
    obtain ⟨U, hU, hp, G, hG, heq⟩ := (hF.smooth (r,c 0)).2 e he d hd hx hy
    have hi : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun z : ℝ × ℝ => (z.2, (e (c z.1)).val)) (0,r) :=
      contDiff_snd.contDiffAt.prodMk
        (ContDiffAt.comp (f := Prod.fst) (g := fun s : ℝ => (e (c s)).val)
          (0,r) hcs contDiff_fst.contDiffAt)
    have hi' : ContinuousAt (fun z : ℝ × ℝ => (z.2,c z.1)) (0,r) :=
      continuousAt_snd.prodMk (hc.comp (f := Prod.fst) continuousAt_fst)
    exact ((hG.contDiffAt (hU.mem_nhds hp)).comp (0,r) hi).congr_of_eventuallyEq
      (heq.comp_tendsto hi').symm
  have hJ (r : ℝ) : HasVelocityWithinAt S (fun s => Q (s,r)) univ 0 (J r) := by
    obtain ⟨d, hd, hy⟩ := S.smoothStructure.property.1.1 (Q (0,r))
    obtain ⟨U, hU, hp, G, hG, heq⟩ := (hF.smooth (r,c 0)).2 e he d hd hx hy
    have hg := (hG.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hdiff := flow_differential S g C b F hF hs r (c 0) e he d hd hx hy G hg heq 0 v
    simp only [zero_smul, zero_add] at hdiff
    have hi : ContinuousAt (fun s : ℝ => (r,c s)) 0 := continuousAt_const.prodMk hc
    have hl := (hasDerivAt_const (0 : ℝ) r).prodMk hc'
    have hv := (hg.hasFDerivAt.comp_hasDerivAt 0 hl).congr_of_eventuallyEq
      (heq.comp_tendsto hi).symm
    rw [hdiff] at hv
    exact ⟨((hF.smooth (r,c 0)).1.comp (f := fun s : ℝ => (r,c s)) hi).continuousWithinAt,
      d, hd, hy, hv.hasDerivWithinAt⟩
  have hT (s : ℝ) : HasVelocityWithinAt S (fun r => Q (s,r)) univ t (T s) :=
    ((hF.geodesic (c s)) t (mem_univ t)).1
  have hw := P202.Geometry.CurveCovariantDerivative.derivative_section
    C (gradient g b) (mem_univ (0 : ℝ)) (hJ t)
  have hzero : pointDerivative C (gradient g b).val (Q (0,t)) (J t) = 0 := by
    let Y := P202.Geometry.TorsionAndMetric.liftField (Q (0,t)) (J t)
    rw [← P202.Geometry.TorsionAndMetric.liftField_value (Q (0,t)) (J t)]
    change pointDerivative C (gradient g b).val (Q (0,t)) (Y.val (Q (0,t))) = 0
    rw [P202.Geometry.ConnectionForms.pointDerivative_global (tangentBundle S) C
      (gradient g b) (Q (0,t)) Y, hparallel Y]
    rfl
  rw [hzero] at hw
  exact P202.Geometry.JacobiVariation.mixed_covariant_derivative g C hC Q t
    (hQ t) (hsm t) J T (Eventually.of_forall hJ) (Eventually.of_forall hT) 0 hw

private theorem parallel_differential
    (g : RiemannianMetric S) (b : GlobalSmooth S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (hparallel : ∀ Y : Field S, C.cov Y (gradient g b) = 0)
    (F : CurveFamily M) (hF : IsGlobalGradientFlow S g C b F)
    (hs : ∀ t, IsSmoothMap S S (fun x => F.curve x t))
    (x : M) (v : TangentSpace S x) (t : ℝ) :
    HasCovariantDerivativeAt C (F.curve x)
      (fun s => SmoothManifolds.differential S S _ (hs s) x v) t 0 := by
  obtain ⟨e, he, hx⟩ := S.smoothStructure.property.1.1 x
  let E := (tangentStructure S).fiberCoordinates.equiv e he x hx
  let l : ℝ → Euclidean n := fun s => (e x).val + s • E v
  let i : Euclidean n → ModelSpace n .euclidean := fun y => ⟨y, mem_univ y⟩
  let c : ℝ → M := fun s => e.symm (i (l s))
  have hl0 : i (l 0) = e x := by ext; simp [i,l]
  have hc0 : c 0 = x := by simp only [c, hl0, e.left_inv hx]
  have hl : ContDiff ℝ (⊤ : ℕ∞) l :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hli : Continuous (i ∘ l) := (continuous_id.subtype_mk _).comp hl.continuous
  have htarget : ∀ᶠ s in 𝓝 0, i (l s) ∈ e.target :=
    hli.continuousAt.preimage_mem_nhds (by simpa [hl0] using e.open_target.mem_nhds (e.map_source hx))
  have hc : ContinuousAt c 0 := by
    have h := (e.continuousAt_symm (e.map_source hx))
    rw [← hl0] at h
    exact h.comp (f := i ∘ l) hli.continuousAt
  have hchart : (fun s => (e (c s)).val) =ᶠ[𝓝 0] l := by
    filter_upwards [htarget] with s hs'
    change (e (e.symm (i (l s)))).val = l s
    rw [e.right_inv hs']
  have hd : HasDerivAt (fun s => (e (c s)).val) (E v) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (e x).val).add ((hasDerivAt_id (0 : ℝ)).smul_const (E v))
    simpa only [id_eq, one_smul, zero_add] using h.congr_of_eventuallyEq hchart
  have hcs : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (e (c s)).val) 0 :=
    hl.contDiffAt.congr_of_eventuallyEq hchart
  have hlocal : ∀ (y : M) (hy : y = c 0) (w : TangentSpace S y) (hye : y ∈ e.source),
      HasDerivAt (fun s => (e (c s)).val)
        ((tangentStructure S).fiberCoordinates.equiv e he y hye w) 0 →
      HasCovariantDerivativeAt C (F.curve y)
        (fun s => SmoothManifolds.differential S S _ (hs s) y w) t 0 := by
    intro y hy w hye hw
    subst y
    exact parallel_differential_of_curve g b C hC hparallel F hF hs c hc w e he hye hw hcs t
  exact hlocal x hc0.symm v hx hd

private theorem pairing_at_identity (g : RiemannianMetric S) (f : M → M)
    (hf : IsSmoothMap S S f) (h : f = id) (x : M) (v w : TangentSpace S x) :
    pairing g (f x) (SmoothManifolds.differential S S f hf x v)
        (SmoothManifolds.differential S S f hf x w) = pairing g x v w := by
  subst f
  obtain ⟨L, _, hL⟩ := SmoothManifolds.differential_exists S S id hf x
  have hd := (hL _ (SmoothManifolds.differential_spec S S id hf x)).trans
    (hL _ (SmoothManifolds.differential_id S x)).symm
  rw [hd]
  rfl

theorem flow_isometry : flow_isometryType.{u} := by
  intro n M _ S g C b F hC hparallel hF
  let hs := time_smooth S F hF.smooth
  have hp := parallel_differential g b C hC hparallel F hF hs
  refine ⟨hs, ?_, hp, ?_⟩
  · intro t
    constructor
    · intro x
      change F.curve (F.curve x t) (-t) = x
      rw [← hF.add_time, add_neg_cancel, hF.initial]
    · intro x
      change F.curve (F.curve x (-t)) t = x
      rw [← hF.add_time, neg_add_cancel, hF.initial]
  · intro t x v w
    let a (s : ℝ) := pairing g (F.curve x s)
      (SmoothManifolds.differential S S _ (hs s) x v)
      (SmoothManifolds.differential S S _ (hs s) x w)
    have ha (s : ℝ) : HasDerivAt a 0 s := by
      have h := P202.Geometry.TorsionAndMetric.metric_curve_product (tangentBundle S) g C hC.2
        (mem_univ s) uniqueDiffWithinAt_univ (hp x v s) (hp x w s)
      simpa only [a, pairing, LinearMap.map_zero, LinearMap.zero_apply, add_zero,
        hasDerivWithinAt_univ] using h
    change a t = pairing g x v w
    calc
      a t = a 0 := is_const_of_deriv_eq_zero
        (fun s => (ha s).differentiableAt) (fun s => (ha s).deriv) t 0
      _ = pairing g x v w :=
        pairing_at_identity g _ (hs 0) (funext hF.initial) x v w

end Geo0701.FlowIsometry
