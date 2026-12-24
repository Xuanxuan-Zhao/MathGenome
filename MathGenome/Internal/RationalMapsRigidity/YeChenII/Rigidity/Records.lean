import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Records
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRecorddefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClKoenigs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.MetricSpace.Thickening
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Function Metric
open scoped Topology

namespace YeChenII

open private ChartedAt ChartedAt.continuousAt ChartedAt.change_chart ChartedAt.comp
  ChartedAt.lift ChartedAt.rat_iterate degree_chart_source chart_target
  chart_source_open chart_inverse_continuous box_of_eventually centered_quadratic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClKoenigs

open private chart_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

namespace Records

open D12Complex (SphereCoordinate sphereCoordinate)
open ClBallSpec (ParameterBall)
open ClHyperSpec (Generic)
open DiskSpec (S)
open ClParamdefsSpec (ParameterSpace ParameterSphereHolomorphicOn)
open RatdefsSpec (Rat)
open DegreeDefsSpec (degreeCoordinate criticalSet)
open ClRecorddefsSpec (BasinRecords BasinCoordinates BasinPhaseChart BasinPhase
  nextBasinPhase basinMultiplier)

private abbrev Param (d : ℕ) := ParameterSpace (2 * d + 1)

private def family {d : ℕ} (B : ParameterBall d) (base : B.ball) (b : Param d) : Rat d := by
  classical
  exact if h : b ∈ B.ball then B.rat ⟨b, h⟩ else B.rat base

private theorem family_eq {d : ℕ} (B : ParameterBall d) (base : B.ball) {b : Param d}
    (hb : b ∈ B.ball) : family B base b = B.rat ⟨b, hb⟩ := by
  classical
  exact dite_eq_left hb

private theorem family_coefficient {d : ℕ} (B : ParameterBall d) (base : B.ball) :
    ∀ b ∈ B.ball, ∃ h : b ∈ ClParamdefsSpec.rationalChartDomain B.chart,
      family B base b =
        ClParamdefsSpec.ratInCoefficientChart (by have := B.degree_ge_two; omega) B.chart ⟨b, h⟩ :=
  fun _ hb => ⟨B.ball_subset_chart hb, family_eq B base hb⟩

private theorem marked_charted {d : ℕ} {B : ParameterBall d}
    {a : Param d → S} (ha : ParameterSphereHolomorphicOn B.ball a)
    (b : B.ball) (c : SphereCoordinate) (hc : a b.val ∈ (sphereCoordinate c).source) :
    ChartedAt a b.val c := by
  obtain ⟨e, V, hV, hbV, _, hmap, hd⟩ := ha.2 b.val b.property
  have h : ChartedAt a b.val e :=
    (show ∀ᶠ x in 𝓝 b.val, x ∈ V from hV.mem_nhds hbV).mono
      (fun x hx => ⟨hmap hx, hd.differentiableAt (hV.mem_nhds hx)⟩)
  exact ChartedAt.change_chart h hc

private theorem marked_iterate_charted {d : ℕ} {B : ParameterBall d}
    {a : Param d → S} (ha : ParameterSphereHolomorphicOn B.ball a)
    (b : B.ball) (m : ℕ) :
    ChartedAt (fun x => RatdefsSpec.ratIterate (family B b x) m (a x)) b.val
      (degreeCoordinate (RatdefsSpec.ratIterate (family B b b.val) m (a b.val))) := by
  exact ChartedAt.rat_iterate
    (b := fun v : Param d => v) (x := b.val) (hd := by have := B.degree_ge_two; omega) (isOpen_ball.mem_nhds b.property)
    (family_coefficient B b) (Eventually.of_forall fun _ => differentiableAt_id)
    (marked_charted ha b _ (degree_chart_source _)) m
    (degree_chart_source _)

private theorem no_periodic_critical {d : ℕ} {f : Rat d} (hf : Generic f)
    {x : S} (hx : x ∈ criticalSet univ f.val) {p : ℕ} (hp : 0 < p)
    (hfix : RatdefsSpec.ratIterate f p x = x) : False := by
  have h := hf.2 (a₁ := (⟨x, hx⟩, p)) (a₂ := (⟨x, hx⟩, 0)) hfix
  exact hp.ne' (congrArg Prod.snd h)

private theorem no_critical_lands_on_periodic {d : ℕ} {f : Rat d} (hf : Generic f)
    {x : S} (hx : x ∈ criticalSet univ f.val) {n p : ℕ} (hp : 0 < p)
    (hfix : RatdefsSpec.ratIterate f p (RatdefsSpec.ratIterate f n x) = RatdefsSpec.ratIterate f n x) : False := by
  have he : RatdefsSpec.ratIterate f (p + n) x = RatdefsSpec.ratIterate f n x :=
    (iterate_add_apply f.val p n x).trans hfix
  have h := hf.2 (a₁ := (⟨x, hx⟩, p + n)) (a₂ := (⟨x, hx⟩, n)) he
  have := congrArg Prod.snd h
  omega

private theorem basinData_card {d : ℕ} {B : ParameterBall d} (R : BasinRecords B) :
    Nat.card R.DataIndex = B.attracted.card := by
  classical
  have hs : Function.LeftInverse B.assignedCycle R.normalizationLabel :=
    R.normalizationLabel_cycle
  let e : R.DataIndex ≃ ↥B.attracted :=
    { toFun := Sum.elim Subtype.val R.normalizationLabel
      invFun := fun i => if hi : i = R.normalizationLabel (B.assignedCycle i)
        then Sum.inr (B.assignedCycle i)
        else Sum.inl ⟨i, hi⟩
      left_inv := by
        rintro (i | j)
        · exact dite_eq_right i.property
        · dsimp
          rw [dite_eq_left (congrArg R.normalizationLabel (hs j).symm), hs j]
      right_inv := by
        intro i
        dsimp
        split_ifs with hi
        · exact hi.symm
        · rfl }
  exact (Nat.card_congr e).trans (by simp [Nat.card_eq_fintype_card])

private theorem basinData_empty {d : ℕ} {B : ParameterBall d} (R : BasinRecords B)
    (h : B.cycleCount = 0) :
    IsEmpty R.DataIndex ∧ ∀ b, R.toBasinCoordinates.trappingSet b = ∅ := by
  let : IsEmpty (Fin B.cycleCount) := ⟨fun j => by have := j.isLt; omega⟩
  let : IsEmpty (↥B.attracted) := ⟨fun i => isEmptyElim (B.assignedCycle i)⟩
  let : IsEmpty (BasinPhase B) := ⟨fun j => isEmptyElim j.1⟩
  exact ⟨inferInstance, fun b => Set.iUnion_of_empty _⟩

private abbrev χ := sphereCoordinate

private theorem iterate_charted {d : ℕ} (B : ParameterBall d) (b : B.ball)
    (n : ℕ) (x : S) (c e : SphereCoordinate)
    (hc : x ∈ (χ c).source) (he : RatdefsSpec.ratIterate (B.rat b) n x ∈ (χ e).source) :
    ChartedAt (fun z => RatdefsSpec.ratIterate (B.rat b) n ((χ c).symm z)) (χ c x) e := by
  let f := family B b
  have he' : RatdefsSpec.ratIterate (f b.val) n ((χ c).symm (χ c x)) ∈ (χ e).source := by
    dsimp [f]
    rwa [family_eq B b b.property, (χ c).left_inv hc]
  have h := ChartedAt.rat_iterate
    (b := fun _ => b.val) (hd := by have := B.degree_ge_two; omega)
    (isOpen_ball.mem_nhds b.property) (family_coefficient B b)
    (Eventually.of_forall fun _ => differentiableAt_const _)
    (ChartedAt.lift (v := id) (x := χ c x) c
      (Eventually.of_forall fun _ => differentiableAt_id)) n he'
  simpa only [f, family_eq B b b.property, comp_id] using h

private theorem family_holomorphic {d : ℕ} (B : ParameterBall d) (b : B.ball) :
    GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ (B.rat b).val := by
  apply (Germs.holomorphic_iff _ _).mpr
  refine ⟨isOpen_univ, fun x _ => ⟨?_, ?_⟩⟩
  · let c := degreeCoordinate x
    have hc := degree_chart_source x
    have h := ChartedAt.continuousAt
      (iterate_charted B b 1 x c _ hc (degree_chart_source ((B.rat b).val x)))
    have h' := h.comp (chart_continuous (M := .sphere) c hc)
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [(chart_source_open c).mem_nhds hc] with y hy
    change (B.rat b).val y = RatdefsSpec.ratIterate (B.rat b) 1 ((χ c).symm (χ c y))
    rw [(χ c).left_inv hy]
    rfl
  · intro c e hc he
    apply (D12Complex.holomorphicGermAt_iff_eventually _ _).mpr
    exact (iterate_charted B b 1 x c e hc he).mono fun _ hy => hy.2

private theorem family_nonconstant {d : ℕ} {B : ParameterBall d} (b : B.ball)
    (hg : Generic (B.rat b)) :
    GermSpec.ComponentwiseNonconstant univ (B.rat b).val := by
  intro x _ h
  rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at h
  let i : Fin (2 * d - 2) := ⟨0, by have := B.degree_ge_two; omega⟩
  let c := B.criticalPoint i b.val
  have hc : c ∈ criticalSet univ (B.rat b).val := by
    exact (B.critical_exhaustive b).subset ⟨i, rfl⟩
  have hl := hg.1 c hc
  have he : (B.rat b).val = fun _ => (B.rat b).val x :=
    funext fun y => h (mem_univ y)
  change DegreeDefsSpec.localDegree (B.rat b).val c = 2 at hl
  rw [he] at hl
  simp only [DegreeDefsSpec.localDegree, DegreeDefsSpec.localDegreeIn, sub_self] at hl
  change analyticOrderNatAt (fun _ : ℂ => (0 : ℂ))
    (χ (DegreeDefsSpec.degreeCoordinate c) c) = 2 at hl
  have ht : analyticOrderAt (fun _ : ℂ => (0 : ℂ))
      (χ (DegreeDefsSpec.degreeCoordinate c) c) = ⊤ :=
    analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => rfl)
  simp only [analyticOrderNatAt, ht, ENat.toNat_top] at hl
  omega

private theorem iterate_chart_deriv_mul {d : ℕ} (B : ParameterBall d) (b : B.ball)
    (m n : ℕ) (x : S) (c e g : SphereCoordinate)
    (hc : x ∈ (χ c).source)
    (he : RatdefsSpec.ratIterate (B.rat b) n x ∈ (χ e).source)
    (hg : RatdefsSpec.ratIterate (B.rat b) (m + n) x ∈ (χ g).source) :
    deriv (fun z => χ g (RatdefsSpec.ratIterate (B.rat b) (m + n) ((χ c).symm z))) (χ c x) =
      deriv (fun z => χ g (RatdefsSpec.ratIterate (B.rat b) m ((χ e).symm z)))
        (χ e (RatdefsSpec.ratIterate (B.rat b) n x)) *
      deriv (fun z => χ e (RatdefsSpec.ratIterate (B.rat b) n ((χ c).symm z))) (χ c x) := by
  let f := B.rat b
  let F := fun z => χ e (RatdefsSpec.ratIterate f n ((χ c).symm z))
  let G := fun z => χ g (RatdefsSpec.ratIterate f m ((χ e).symm z))
  have hFn := iterate_charted B b n x c e hc he
  have hGm := iterate_charted B b m (RatdefsSpec.ratIterate f n x) e g he
    (by simpa only [RatdefsSpec.ratIterate, iterate_add_apply] using hg)
  have hval : F (χ c x) = χ e (RatdefsSpec.ratIterate f n x) := by
    simp only [F, (χ c).left_inv hc]
  have hG : HasDerivAt G (deriv G (χ e (RatdefsSpec.ratIterate f n x))) (F (χ c x)) :=
    hval.symm ▸ hGm.self_of_nhds.2.hasDerivAt
  have hd := hG.comp (χ c x) hFn.self_of_nhds.2.hasDerivAt
  apply (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [hFn] with z hz
  have hinv := (χ e).left_inv hz.1
  simpa only [comp_apply, F, G, f, RatdefsSpec.ratIterate, iterate_add_apply] using
    congrArg (fun w => χ g (f.val^[m] w)) hinv.symm

private theorem iterate_deriv_ne_zero {d : ℕ} (B : ParameterBall d) (b : B.ball)
    (hg : Generic (B.rat b)) (n : ℕ) (x : S)
    (h : ∀ k < n, RatdefsSpec.ratIterate (B.rat b) k x ∉ criticalSet univ (B.rat b).val) :
    deriv (fun z => χ (degreeCoordinate (RatdefsSpec.ratIterate (B.rat b) n x))
      (RatdefsSpec.ratIterate (B.rat b) n ((χ (degreeCoordinate x)).symm z)))
        (χ (degreeCoordinate x) x) ≠ 0 := by
  induction n with
  | zero =>
    have he : (fun z => χ (degreeCoordinate x) ((χ (degreeCoordinate x)).symm z)) = id :=
      funext fun z => (χ (degreeCoordinate x)).right_inv (chart_target _ _)
    change deriv (fun z => χ (degreeCoordinate x) ((χ (degreeCoordinate x)).symm z))
      (χ (degreeCoordinate x) x) ≠ 0
    rw [he, deriv_id]
    exact one_ne_zero
  | succ n ih =>
    let f := B.rat b
    let y := RatdefsSpec.ratIterate f n x
    let z := RatdefsSpec.ratIterate f (n + 1) x
    have hyz : f.val y = z := (iterate_succ_apply' f.val n x).symm
    have hOne : deriv (fun w => χ (degreeCoordinate z)
        (RatdefsSpec.ratIterate f 1 ((χ (degreeCoordinate y)).symm w)))
          (χ (degreeCoordinate y) y) ≠ 0 := by
      have hcrit := (Germs.derivative_order (M := .sphere) (N := .sphere)
        (degreeCoordinate y) (degreeCoordinate (f.val y))
        (family_holomorphic B b) (family_nonconstant b hg) (mem_univ y)
        (degree_chart_source y) (degree_chart_source (f.val y))).2
      have hnot : y ∉ GermSpec.criticalPoints (M := .sphere) (N := .sphere) univ f.val :=
        h n (Nat.lt_succ_self n)
      rw [← hyz]
      exact fun hd => hnot (hcrit.mpr hd)
    have hm := iterate_chart_deriv_mul B b 1 n x
      (degreeCoordinate x) (degreeCoordinate y) (degreeCoordinate z)
        (degree_chart_source x) (degree_chart_source y)
        (by rw [Nat.add_comm]; exact degree_chart_source z)
    rw [Nat.add_comm 1 n] at hm
    exact hm.trans_ne (mul_ne_zero hOne (ih fun k hk => h k (hk.trans (Nat.lt_succ_self n))))

/-- Package a centered coordinate and its analytic inverse as a product chart. -/
private def phaseChart {n : ℕ} {U : Set (ParameterSpace n)} (hU : IsOpen U)
    (c : SphereCoordinate) (a : ParameterSpace n → S) (s t : ℝ)
    (L K : ParameterSpace n × ℂ → ℂ)
    (ha : DifferentiableOn ℂ (fun b => χ c (a b)) U)
    (hL : DifferentiableOn ℂ L (U ×ˢ ball 0 s))
    (hK : DifferentiableOn ℂ K (U ×ˢ ball 0 t))
    (hinj : ∀ b ∈ U, InjOn (fun z => L (b, z)) (ball 0 s))
    (hLK : ∀ b ∈ U, ∀ w ∈ ball 0 t, K (b, w) ∈ ball 0 s ∧ L (b, K (b, w)) = w) :
    BasinPhaseChart U := by
  let E := ParameterSpace n
  let F := fun q : E × S => (q.1, χ c q.2 - χ c (a q.1))
  let G := fun q : E × ℂ => (q.1, (χ c).symm (χ c (a q.1) + K q))
  let source := {q : E × S | q.1 ∈ U ∧ q.2 ∈ (χ c).source ∧
    (F q).2 ∈ ball 0 s ∧ L (F q) ∈ ball 0 t}
  let target := U ×ˢ ball (0 : ℂ) t
  have hF (q : E × S) (hb : q.1 ∈ U) (hx : q.2 ∈ (χ c).source) :
      ContinuousAt F q :=
    continuous_fst.continuousAt.prodMk
      ((chart_continuous (M := .sphere) c hx).comp continuous_snd.continuousAt |>.sub
        ((ha.continuousOn.continuousAt (hU.mem_nhds hb)).comp continuous_fst.continuousAt))
  refine
    { chart :=
        { toFun := fun q => (q.1, L (F q))
          invFun := G
          source := source
          target := target
          map_source' := fun _ hq => ⟨hq.1, hq.2.2.2⟩
          map_target' := ?_
          left_inv' := ?_
          right_inv' := ?_
          open_source := ?_
          open_target := hU.prod isOpen_ball
          continuousOn_toFun := ?_
          continuousOn_invFun := ?_ }
      source_over := fun q hq => hq.1
      parameter_fixed := fun _ _ => rfl
      holomorphic := ?_ }
  · intro w hw
    have h := hLK w.1 hw.1 w.2 hw.2
    have he : F (G w) = (w.1, K w) := by
      simp [F, G, (χ c).right_inv (chart_target c (χ c (a w.1) + K w))]
    exact ⟨hw.1, (χ c).map_target (chart_target _ _), he ▸ h.1, by
      rw [he, h.2]
      exact hw.2⟩
  · intro q hq
    have h := hLK q.1 hq.1 (L (F q)) hq.2.2.2
    have hk := hinj q.1 hq.1 h.1 hq.2.2.1 h.2
    change G (q.1, L (F q)) = q
    simp only [G, hk, F, add_sub_cancel, (χ c).left_inv hq.2.1, Prod.eta]
  · intro w hw
    have h := (hLK w.1 hw.1 w.2 hw.2).2
    change ((G w).1, L (F (G w))) = w
    simpa [F, G, (χ c).right_inv (chart_target c (χ c (a w.1) + K w))] using
      congrArg (Prod.mk w.1) h
  · intro q hq
    have h := (hL.continuousOn.continuousAt ((hU.prod isOpen_ball).mem_nhds (x := F q)
      ⟨hq.1, hq.2.2.1⟩)).comp (hF q hq.1 hq.2.1)
    exact (continuous_fst.continuousAt.prodMk h).continuousWithinAt
  · intro w hw
    have hb := (ha.continuousOn.continuousAt (hU.mem_nhds hw.1)).comp
      (continuous_fst.continuousAt (x := w))
    have hk := hK.continuousOn.continuousAt ((hU.prod isOpen_ball).mem_nhds hw)
    exact (continuous_fst.continuousAt.prodMk
      ((chart_inverse_continuous c).continuousAt.comp (hb.add hk))).continuousWithinAt
  · rw [isOpen_iff_mem_nhds]
    intro q hq
    have hb := continuous_fst.continuousAt (hU.mem_nhds hq.1)
    have hx := continuous_snd.continuousAt ((chart_source_open c).mem_nhds hq.2.1)
    have hf := hF q hq.1 hq.2.1
    have hz := (continuous_snd.continuousAt.comp hf) (isOpen_ball.mem_nhds hq.2.2.1)
    have hl := (hL.continuousOn.continuousAt ((hU.prod isOpen_ball).mem_nhds (x := F q)
      ⟨hq.1, hq.2.2.1⟩)).comp hf (isOpen_ball.mem_nhds hq.2.2.2)
    exact Eventually.and hb (Eventually.and hx (Eventually.and hz hl))
  · intro q hq
    let H := fun v : E × ℂ => (v.1, v.2 - χ c (a v.1))
    let V := {v : E × ℂ | v.1 ∈ U ∧ (H v).2 ∈ ball 0 s ∧ L (H v) ∈ ball 0 t}
    have hH (v : E × ℂ) (hv : v.1 ∈ U) : DifferentiableAt ℂ H v :=
      differentiableAt_fst.prodMk
        (differentiableAt_snd.sub ((ha.differentiableAt (hU.mem_nhds hv)).comp v differentiableAt_fst))
    have hHL (v : E × ℂ) (hb : v.1 ∈ U) (hz : (H v).2 ∈ ball 0 s) :
        DifferentiableAt ℂ (L ∘ H) v :=
      (hL.differentiableAt ((hU.prod isOpen_ball).mem_nhds (x := H v) ⟨hb, hz⟩)).comp v (hH v hb)
    have hV : IsOpen V := by
      rw [isOpen_iff_mem_nhds]
      intro v hv
      exact Eventually.and (continuous_fst.continuousAt (hU.mem_nhds hv.1))
        (Eventually.and ((hH v hv.1).snd.continuousAt (isOpen_ball.mem_nhds hv.2.1))
          ((hHL v hv.1 hv.2.1).continuousAt (isOpen_ball.mem_nhds hv.2.2)))
    have hEq (v : E × ℂ) : F (v.1, (χ c).symm v.2) = H v := by
      simp only [F, H, (χ c).right_inv (chart_target c _)]
    refine ⟨c, V, hq.2.1, hV, ⟨hq.1, hq.2.2⟩, ?_, ?_⟩
    · intro v hv
      exact ⟨chart_target _ _, hv.1, (χ c).map_target (chart_target _ _),
        by rw [hEq]; exact hv.2.1, by rw [hEq]; exact hv.2.2⟩
    · intro v hv
      exact ((hHL v hv.1 hv.2.1).differentiableWithinAt).congr
        (fun u _ => congrArg L (hEq u)) (congrArg L (hEq v))

private theorem charted_record {n : ℕ} {U : Set (ParameterSpace n)}
    (L : BasinPhaseChart U) {a : ParameterSpace n → S} {b : ParameterSpace n}
    {c : SphereCoordinate} (ha : ChartedAt a b c) (hb : (b, a b) ∈ L.chart.source) :
    DifferentiableAt ℂ (fun x => (L.chart (x, a x)).2) b := by
  obtain ⟨e, V, he, hV, hbV, hmap, hd⟩ := L.holomorphic (b, a b) hb
  have hae := ChartedAt.change_chart ha he
  let P := fun x => (x, χ e (a x))
  have hdP : DifferentiableAt ℂ P b :=
    differentiableAt_id.prodMk hae.self_of_nhds.2
  have hdL := hd.differentiableAt (hV.mem_nhds hbV)
  apply (hdL.comp b hdP).congr_of_eventuallyEq
  filter_upwards [hae] with x hx
  change (L.chart (x, a x)).2 = (L.chart (x, (χ e).symm (χ e (a x)))).2
  rw [(χ e).left_inv hx.1]

open Classical in
/-- Each first-entry record is holomorphic on the parameter domain of the records. -/
theorem basinRecord_holomorphic {d : ℕ} {B : ParameterBall d} (R : BasinRecords B)
    (i : ↥B.attracted) :
    DifferentiableOn ℂ (fun b : Param d =>
      if hb : b ∈ R.toBasinCoordinates.domain then R.record ⟨b, hb⟩ i else 0)
      R.toBasinCoordinates.domain := by
  classical
  intro b hb
  let b' : B.ball := ⟨b, R.subset_ball hb⟩
  let orbit := fun x => RatdefsSpec.ratIterate (family B b' x) (R.entryTime i)
    (B.criticalPoint i.val x)
  let j : BasinPhase B := ⟨B.assignedCycle i, R.entryPhase i⟩
  have hO := marked_iterate_charted (B.critical_holomorphic i.val) b' (R.entryTime i)
  have hsame : ∀ b : R.toBasinCoordinates.domain,
      orbit b.val = R.toBasinCoordinates.criticalOrbit b i.val (R.entryTime i) := by
    intro q
    simp only [orbit, family_eq B b' (R.subset_ball q.property)]
    rfl
  have hsource : (b, orbit b) ∈ (R.phaseChart j).chart.source := by
    rw [hsame ⟨b, hb⟩]
    exact ((YeChenII.BasinPhaseChart.mem_disk_iff (R.phaseChart j)
      (R.contains_closedBall ⟨b, hb⟩ j)).mp (R.entry_mem ⟨b, hb⟩ i)).1
  have hd := charted_record (R.phaseChart j) hO hsource
  apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  have hop : IsOpen R.toBasinCoordinates.domain := isOpen_ball
  filter_upwards [(show ∀ᶠ x in 𝓝 b, x ∈ R.toBasinCoordinates.domain from hop.mem_nhds hb)]
    with x hx
  simp only [dite_eq_left hx, ClRecorddefsSpec.BasinRecords.record, ← hsame ⟨x, hx⟩, j]
  rfl

private theorem exists_radius_avoiding {ι : Type*} [Countable ι] (ρ : ℝ) (hρ : 0 < ρ)
    (v : ι → ℝ) : ∃ r ∈ Ioo 0 ρ, r ∉ range v := by
  by_contra! h
  exact (not_le_of_gt hρ) (Cardinal.Real.Ioo_countable_iff.mp ((countable_range v).mono h))

private abbrev derivativeIn {d : ℕ} (f : Rat d) (n : ℕ) (x : S) (c e : SphereCoordinate) :=
  deriv (fun z => χ e (RatdefsSpec.ratIterate f n ((χ c).symm z))) (χ c x)

private theorem multiplier_change_chart {d : ℕ} (B : ParameterBall d) (b : B.ball)
    {n : ℕ} {x : S} {c e : SphereCoordinate}
    (hfix : RatdefsSpec.ratIterate (B.rat b) n x = x)
    (hc : x ∈ (χ c).source) (he : x ∈ (χ e).source) :
    derivativeIn (B.rat b) n x c c = derivativeIn (B.rat b) n x e e := by
  let f := B.rat b
  have hmul (m k : ℕ) (c e g : SphereCoordinate)
      (h₁ : x ∈ (χ c).source) (h₂ : RatdefsSpec.ratIterate f k x ∈ (χ e).source)
      (h₃ : RatdefsSpec.ratIterate f (m + k) x ∈ (χ g).source) :
      derivativeIn f (m + k) x c g =
        derivativeIn f m (RatdefsSpec.ratIterate f k x) e g * derivativeIn f k x c e :=
    iterate_chart_deriv_mul B b m k x c e g h₁ h₂ h₃
  have h0 : RatdefsSpec.ratIterate f 0 x = x := rfl
  have hc' : RatdefsSpec.ratIterate f n x ∈ (χ c).source := by
    change RatdefsSpec.ratIterate (B.rat b) n x ∈ (χ c).source
    rwa [hfix]
  have he' : RatdefsSpec.ratIterate f n x ∈ (χ e).source := by
    change RatdefsSpec.ratIterate (B.rat b) n x ∈ (χ e).source
    rwa [hfix]
  have hn0 := hmul n 0 c e e hc (h0 ▸ he) (by simpa only [Nat.add_zero] using he')
  have h0n := hmul 0 n c c e hc hc' (by simpa only [Nat.zero_add] using he')
  rw [Nat.add_zero, h0] at hn0
  rw [Nat.zero_add, hfix] at h0n
  have h00 := hmul 0 0 c e c hc (h0 ▸ he) (h0 ▸ hc)
  change derivativeIn f 0 x c c = derivativeIn f 0 x e c * derivativeIn f 0 x c e at h00
  have hid : (fun z => χ c (RatdefsSpec.ratIterate f 0 ((χ c).symm z))) = id :=
    funext fun z => (χ c).right_inv (chart_target c z)
  have h1 : derivativeIn f 0 x c c = 1 := by
    dsimp only [derivativeIn]
    rw [hid, deriv_id]
  have hne : derivativeIn f 0 x c e ≠ 0 := by
    intro hz
    rw [h1, hz, mul_zero] at h00
    exact one_ne_zero h00
  apply mul_right_cancel₀ hne
  rw [← hn0, h0n, mul_comm]

private theorem multiplier_along_orbit {d : ℕ} (B : ParameterBall d) (b : B.ball)
    {p k : ℕ} (hk : k ≤ p) {x : S}
    (hfix : RatdefsSpec.ratIterate (B.rat b) p x = x) :
    CyclesSpec.returnMultiplier (B.rat b) x p =
      CyclesSpec.returnMultiplier (B.rat b) (RatdefsSpec.ratIterate (B.rat b) k x) p := by
  let f := B.rat b
  let y := RatdefsSpec.ratIterate f k x
  let c := degreeCoordinate x
  let e := degreeCoordinate y
  have ht : RatdefsSpec.ratIterate f (p - k) y = x :=
    (iterate_add_apply f.val (p - k) k x).symm.trans (by rwa [Nat.sub_add_cancel hk])
  have hy : RatdefsSpec.ratIterate f p y = y := by
    change f.val^[p] (f.val^[k] x) = f.val^[k] x
    rw [(Function.Commute.iterate_iterate (Function.Commute.refl f.val) p k).eq]
    exact congrArg (RatdefsSpec.ratIterate f k) hfix
  have hc : x ∈ (χ c).source := degree_chart_source x
  have he : y ∈ (χ e).source := degree_chart_source y
  have hl := iterate_chart_deriv_mul B b (p - k) k x c e c hc he
    (by rwa [Nat.sub_add_cancel hk, hfix])
  have hr := iterate_chart_deriv_mul B b k (p - k) y e c e he (ht ▸ hc)
    (by rwa [Nat.add_sub_of_le hk, hy])
  change derivativeIn f (p - k + k) x c c =
    derivativeIn f (p - k) y e c * derivativeIn f k x c e at hl
  change derivativeIn f (k + (p - k)) y e e =
    derivativeIn f k (RatdefsSpec.ratIterate f (p - k) y) c e *
    derivativeIn f (p - k) y e c at hr
  rw [Nat.sub_add_cancel hk] at hl
  rw [Nat.add_sub_of_le hk, ht] at hr
  exact hl.trans ((mul_comm _ _).trans hr.symm)

private theorem cyclePoint_iterate {d : ℕ} (B : ParameterBall d) (b : B.ball)
    (j : Fin B.cycleCount) (k : Fin (B.period j)) :
    RatdefsSpec.ratIterate (B.rat b) k.val
      (B.cyclePoint j ⟨0, B.period_pos j⟩ b.val) = B.cyclePoint j k b.val := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show RatdefsSpec.ratIterate (B.rat b) (m + 1)
        (B.cyclePoint j ⟨0, B.period_pos j⟩ b.val) =
      (B.rat b).val (RatdefsSpec.ratIterate (B.rat b) m
        (B.cyclePoint j ⟨0, B.period_pos j⟩ b.val)) from iterate_succ_apply' ..]
    rw [ih (Nat.lt_of_succ_lt hm)]
    have hnext := B.cycle_next b j ⟨m, Nat.lt_of_succ_lt hm⟩
    change (B.rat b).val (B.cyclePoint j ⟨m, Nat.lt_of_succ_lt hm⟩ b.val) =
      B.cyclePoint j ⟨(m + 1) % B.period j, _⟩ b.val at hnext
    simpa only [Nat.mod_eq_of_lt hm] using hnext

private theorem basinMultiplier_lt_one {d : ℕ} (B : ParameterBall d) (b : B.ball)
    (j : Fin B.cycleCount) : ‖basinMultiplier B b j‖ < 1 := by
  let C := B.cycle b j
  let q := C.property.choose
  let p := C.property.choose_spec.choose
  have hp : DynSpec.HasExactPeriod (B.rat b) q p := C.property.choose_spec.choose_spec.1
  have hq : q ∈ C.val :=
    C.property.choose_spec.choose_spec.2.symm ▸ ⟨0, rfl⟩
  obtain ⟨k, hk⟩ := (B.cycle_points b j).subset hq
  change B.cyclePoint j k b.val = q at hk
  have hp' : DynSpec.HasExactPeriod (B.rat b) q (B.period j) :=
    hk ▸ B.cycle_exact_period b j k
  have he : p = B.period j := by
    rcases lt_trichotomy p (B.period j) with h | h | h
    · exact (hp'.2.2 p hp.1 h hp.2.1).elim
    · exact h
    · exact (hp.2.2 _ hp'.1 h hp'.2.1).elim
  have h := multiplier_along_orbit B b k.isLt.le
    (B.cycle_exact_period b j ⟨0, B.period_pos j⟩).2.1
  rw [cyclePoint_iterate B b j k, hk] at h
  change ‖CyclesSpec.returnMultiplier (B.rat b) _ _‖ < 1
  rw [h, ← he]
  exact B.cycle_attracting b j

private def totalMultiplier {d : ℕ} (B : ParameterBall d) (j : Fin B.cycleCount)
    (b : Param d) : ℂ := by
  classical
  exact if hb : b ∈ B.ball then basinMultiplier B ⟨b, hb⟩ j else 0

set_option maxHeartbeats 600000 in
private theorem multiplier_holomorphic_at {d : ℕ} (B : ParameterBall d)
    (base : B.ball) (j : Fin B.cycleCount) :
    DifferentiableAt ℂ (totalMultiplier B j) base.val := by
  classical
  let a := B.cyclePoint j ⟨0, B.period_pos j⟩
  let c := DegreeDefsSpec.degreeCoordinate (a base.val)
  let f := family B base
  let p := B.period j
  let x₀ : Param d × ℂ := (base.val, 0)
  let lift := fun v : Param d × ℂ => (χ c).symm (χ c (a v.1) + v.2)
  let G := fun v : Param d × ℂ => χ c (RatdefsSpec.ratIterate (f v.1) p (lift v)) - χ c (a v.1)
  have hcenter := marked_charted (B.cycle_holomorphic j ⟨0, B.period_pos j⟩) base c
    (degree_chart_source (a base.val))
  have hprod := ChartedAt.comp hcenter
    (v := fun v : Param d × ℂ => v.1) (x := x₀)
    (Eventually.of_forall fun _ => differentiableAt_fst)
  have hlift : ChartedAt lift x₀ c := ChartedAt.lift c
    (hprod.mono fun _ hv => hv.2.add differentiableAt_snd)
  have haSource (b : Param d) (h : a b ∈ (χ c).source) : lift (b, 0) = a b := by
    simp [lift, (χ c).left_inv h]
  have hper (b : Param d) (hb : b ∈ B.ball) : RatdefsSpec.ratIterate (f b) p (a b) = a b := by
    change RatdefsSpec.ratIterate (family B base b) p (a b) = a b
    rw [family_eq B base hb]
    exact (B.cycle_exact_period ⟨b, hb⟩ j ⟨0, B.period_pos j⟩).2.1
  have hout : RatdefsSpec.ratIterate (f x₀.1) p (lift x₀) ∈ (χ c).source := by
    change RatdefsSpec.ratIterate (f base.val) p (lift (base.val, 0)) ∈ (χ c).source
    rw [haSource _ hcenter.self_of_nhds.1, hper _ base.property]
    exact hcenter.self_of_nhds.1
  have hiter := ChartedAt.rat_iterate
    (f := f) (B := B.ball) (F := lift) (x := x₀) (e := c) (i := B.chart)
    (b := fun v : Param d × ℂ => v.1)
    (hd := by have := B.degree_ge_two; omega)
    (isOpen_ball.mem_nhds base.property) (family_coefficient B base)
    (Eventually.of_forall fun _ => differentiableAt_fst) hlift p hout
  have hbox : ∀ᶠ v in 𝓝 x₀,
      v.1 ∈ B.ball ∧ a v.1 ∈ (χ c).source ∧ DifferentiableAt ℂ G v :=
    (show ∀ᶠ v in 𝓝 x₀, v.1 ∈ B.ball from
      continuous_fst.continuousAt (isOpen_ball.mem_nhds base.property)).and
      (hprod.mp (hiter.mono fun _ hi hc => ⟨hc.1, hi.2.sub hc.2⟩))
  obtain ⟨r, hr, hR⟩ := box_of_eventually hbox
  have hc (b : Param d) (hb : b ∈ ball base.val r) : a b ∈ (χ c).source :=
    (hR b hb 0 (mem_ball_self hr)).2.1
  have hG : DifferentiableOn ℂ G (ball base.val r ×ˢ ball 0 r) :=
    fun v hv => (hR _ hv.1 _ hv.2).2.2.differentiableWithinAt
  have hz (b : Param d) (hb : b ∈ ball base.val r) : G (b, 0) = 0 := by
    change χ c (RatdefsSpec.ratIterate (f b) p (lift (b, 0))) - χ c (a b) = 0
    rw [haSource b (hc b hb), hper b (hR b hb 0 (mem_ball_self hr)).1, sub_self]
  obtain ⟨q, hq, hqr, _, _, _, hd, _⟩ := centered_quadratic hr hr hG hz
  apply (hd.differentiableAt (ball_mem_nhds _ hq)).congr_of_eventuallyEq
  filter_upwards [(show ∀ᶠ b in 𝓝 base.val, b ∈ ball base.val q from ball_mem_nhds _ hq)]
    with b hb
  have hb' := ball_subset_ball hqr hb
  have hB := (hR b hb' 0 (mem_ball_self hr)).1
  rw [totalMultiplier, dite_eq_left hB]
  let Φ := fun w => χ c (RatdefsSpec.ratIterate (f b) p ((χ c).symm w))
  have he : deriv (fun z => G (b, z)) 0 = deriv Φ (χ c (a b)) := by
    change deriv (fun z => Φ (χ c (a b) + z) - χ c (a b)) 0 = _
    simp only [deriv_sub_const, add_comm (χ c (a b)), deriv_comp_add_const, zero_add]
  rw [he]
  change derivativeIn (B.rat ⟨b, hB⟩) p (a b)
    (DegreeDefsSpec.degreeCoordinate (a b)) (DegreeDefsSpec.degreeCoordinate (a b)) = deriv Φ _
  dsimp only [Φ, f]
  rw [family_eq B base hB]
  apply multiplier_change_chart
  · exact (B.cycle_exact_period ⟨b, hB⟩ j ⟨0, B.period_pos j⟩).2.1
  · exact degree_chart_source _
  · exact hc b hb'

private theorem basinData_holomorphic {d : ℕ} {B : ParameterBall d} (R : BasinRecords B) :
    DifferentiableOn ℂ R.data R.toBasinCoordinates.domain := by
  classical
  apply differentiableOn_pi.mpr
  rintro (i | j)
  · apply (basinRecord_holomorphic R i.val).congr
    intro b hb
    simp [ClRecorddefsSpec.BasinRecords.data, hb, ClRecorddefsSpec.BasinRecords.dataAt]
  · intro b hb
    have hd := multiplier_holomorphic_at B ⟨b, R.subset_ball hb⟩ j
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    have hU : IsOpen R.toBasinCoordinates.domain := isOpen_ball
    filter_upwards [(show ∀ᶠ q in 𝓝 b, q ∈ R.toBasinCoordinates.domain from hU.mem_nhds hb)]
      with q hq
    simp [totalMultiplier, ClRecorddefsSpec.BasinRecords.data, hq, R.subset_ball hq,
      ClRecorddefsSpec.BasinRecords.dataAt]

private theorem koenigsCycle_pos :
  ∀ {d p : ℕ} (hd : 2 ≤ d) (i : ClParamdefsSpec.CoefficientIndex d)
    {b₀ : ParameterSpace (2 * d + 1)} {R : ℝ}
    (f : ParameterSpace (2 * d + 1) → Rat d)
    (a₀ : ParameterSpace (2 * d + 1) → S),
    ∀ hp : 0 < p,
    0 < R →
    (∀ b ∈ Metric.ball b₀ R, ∃ h : b ∈ ClParamdefsSpec.rationalChartDomain i,
      f b = ClParamdefsSpec.ratInCoefficientChart (by omega : 1 ≤ d) i ⟨b, h⟩) →
    ParameterSphereHolomorphicOn (Metric.ball b₀ R) a₀ →
    (∀ b ∈ Metric.ball b₀ R, DynSpec.HasExactPeriod (f b) (a₀ b) p) →
    0 < ‖CyclesSpec.returnMultiplier (f b₀) (a₀ b₀) p‖ →
    ‖CyclesSpec.returnMultiplier (f b₀) (a₀ b₀) p‖ < 1 →
    let a := fun b (j : Fin p) => RatdefsSpec.ratIterate (f b) j.val (a₀ b)
    ∃ (r s t : ℝ) (c : Fin p → D12Complex.SphereCoordinate)
      (L K : Fin p → ParameterSpace (2 * d + 1) × ℂ → ℂ),
      0 < r ∧ r ≤ R ∧ 0 < s ∧ 0 < t ∧
      let B := Metric.ball b₀ r
      let χ := fun j => D12Complex.sphereCoordinate (c j)
      let lift := fun b j z => (χ j).symm (χ j (a b j) + z)
      let mult := fun b => CyclesSpec.returnMultiplierIn (χ ⟨0, hp⟩) (f b) (a b ⟨0, hp⟩) p
      let G := fun b z => χ ⟨0, hp⟩ (RatdefsSpec.ratIterate (f b) p (lift b ⟨0, hp⟩ z)) - χ ⟨0, hp⟩ (a b ⟨0, hp⟩)
      (∀ b ∈ B, 0 < ‖mult b‖ ∧ ‖mult b‖ < 1) ∧
      (∀ b ∈ B, ∀ z ∈ Metric.ball 0 s,
        RatdefsSpec.ratIterate (f b) p (lift b ⟨0, hp⟩ z) ∈ (χ ⟨0, hp⟩).source ∧ G b z ∈ Metric.ball 0 s) ∧
      TendstoLocallyUniformlyOn
        (fun n x => (mult x.1)⁻¹ ^ n * (G x.1)^[n] x.2) (L ⟨0, hp⟩) atTop
        (B ×ˢ Metric.ball 0 s) ∧
      (∀ j, DifferentiableOn ℂ (L j) (B ×ˢ Metric.ball 0 s) ∧
        DifferentiableOn ℂ (K j) (B ×ˢ Metric.ball 0 t) ∧
        ∀ b ∈ B, a b j ∈ (χ j).source ∧
          (∀ z ∈ Metric.ball (0 : ℂ) s, χ j (a b j) + z ∈ (χ j).target) ∧
          L j (b, 0) = 0 ∧ K j (b, 0) = 0 ∧
          Set.InjOn (fun z => L j (b, z)) (Metric.ball 0 s) ∧
          (∀ w ∈ Metric.ball 0 t, K j (b, w) ∈ Metric.ball 0 s ∧
            L j (b, K j (b, w)) = w)) ∧
      (∀ b ∈ B, HasDerivAt (fun z => L ⟨0, hp⟩ (b, z)) 1 0) ∧
      ∃ u : ℝ, 0 < u ∧ u ≤ s ∧
        ∀ b ∈ B, ∀ z ∈ Metric.ball (0 : ℂ) u, ∀ j : Fin p,
          let k := if h : j.val + 1 < p then (⟨j.val + 1, h⟩ : Fin p) else ⟨0, hp⟩
          let y := RatdefsSpec.ratIterate (f b) 1 (lift b j z)
          let w := χ k y - χ k (a b k)
          y ∈ (χ k).source ∧ w ∈ Metric.ball 0 s ∧
          L k (b, w) = (if j.val + 1 < p then 1 else mult b) * L j (b, z)
 := by
  intro d p hd i b₀ R f a₀ hp
  cases p with
  | zero => omega
  | succ p => exact koenigsCycle hd i f a₀

private structure CycleChartNeighborhood {d : ℕ} (B : ParameterBall d) (base : B.ball)
    (j : Fin B.cycleCount) where
  radius : ℝ
  radius_pos : 0 < radius
  subset_ball : ball base.val radius ⊆ B.ball
  chart : Fin (B.period j) → BasinPhaseChart (ball base.val radius)
  diskRadius : ℝ
  diskRadius_pos : 0 < diskRadius
  target_disk : ∀ b ∈ ball base.val radius, ∀ k w, w ∈ ball 0 diskRadius →
    (b, w) ∈ (chart k).chart.target
  centered : ∀ b ∈ ball base.val radius, ∀ k,
    (b, B.cyclePoint j k b) ∈ (chart k).chart.source ∧
      ((chart k).chart (b, B.cyclePoint j k b)).2 = 0
  bounds : ∀ b (hb : b ∈ ball base.val radius),
    0 < ‖basinMultiplier B ⟨b, subset_ball hb⟩ j‖ ∧
      ‖basinMultiplier B ⟨b, subset_ball hb⟩ j‖ < 1
  step : ∀ b (hb : b ∈ ball base.val radius) k x,
    (b, x) ∈ (chart k).chart.source → ((chart k).chart (b, x)).2 ∈ ball 0 diskRadius →
    let l := (nextBasinPhase B ⟨j, k⟩).2
    let y := (B.rat ⟨b, subset_ball hb⟩).val x
    (b, y) ∈ (chart l).chart.source ∧
      ((chart l).chart (b, y)).2 =
        (if k.val + 1 = B.period j then basinMultiplier B ⟨b, subset_ball hb⟩ j else 1) *
          ((chart k).chart (b, x)).2

set_option maxHeartbeats 600000 in
private theorem exists_cycleCharts {d : ℕ} (B : ParameterBall d) (base : B.ball)
    (j : Fin B.cycleCount) (hm₀ : basinMultiplier B base j ≠ 0) :
    Nonempty (CycleChartNeighborhood B base j) := by
  let R := B.radius - dist base.val B.center
  have hR : 0 < R := sub_pos.mpr (mem_ball.mp base.property)
  have hRB : ball base.val R ⊆ B.ball := by
    intro b hb
    exact mem_ball.mpr ((dist_triangle b base.val B.center).trans_lt
      (by have hh := mem_ball.mp hb; dsimp [R] at hh; linarith))
  let p := B.period j
  let p0 : Fin p := ⟨0, B.period_pos j⟩
  let f := family B base
  let a₀ := B.cyclePoint j p0
  let a := fun b (k : Fin p) => RatdefsSpec.ratIterate (f b) k.val (a₀ b)
  have ha (b : Param d) (hb : b ∈ B.ball) (k : Fin p) : a b k = B.cyclePoint j k b := by
    dsimp [a, f, a₀]
    rw [family_eq B base hb]
    exact cyclePoint_iterate B ⟨b, hb⟩ j k
  have hmult : CyclesSpec.returnMultiplier (f base.val) (a₀ base.val) p =
      basinMultiplier B base j := by
    dsimp [f, a₀, p, p0]
    rw [family_eq B base base.property]
    rfl
  obtain ⟨r, s, t, c, L, K, hr, hrR, hs, ht, hBounds, _, _, hLK, _, u, hu, hus, hStep⟩ :=
    koenigsCycle_pos B.degree_ge_two B.chart f a₀ (B.period_pos j) hR
      (fun b hb => family_coefficient B base b (hRB hb))
      ⟨isOpen_ball, fun b hb => by
        obtain ⟨e, V, hV, hbV, hVB, hmap, hdiff⟩ := (B.cycle_holomorphic j p0).2 b (hRB hb)
        exact ⟨e, V ∩ ball base.val R, hV.inter isOpen_ball, ⟨hbV, hb⟩,
          inter_subset_right, fun _ hv => hmap hv.1,
          hdiff.mono inter_subset_left⟩⟩
      (fun b hb => by
        dsimp [f]
        rw [family_eq B base (hRB hb)]
        exact B.cycle_exact_period ⟨b, hRB hb⟩ j p0)
      (by rw [hmult]; exact norm_pos_iff.mpr hm₀)
      (by rw [hmult]; exact basinMultiplier_lt_one B base j)
  let U := ball base.val r
  have hUB : U ⊆ B.ball := (ball_subset_ball hrR).trans hRB
  let mult := fun b => CyclesSpec.returnMultiplierIn (χ (c p0)) (f b) (a b p0) p
  have hm (b : Param d) (hb : b ∈ U) : mult b = basinMultiplier B ⟨b, hUB hb⟩ j := by
    have hca := ((hLK p0).2.2 b hb).1
    have hzero : a b p0 = a₀ b := rfl
    change a b p0 ∈ (χ (c p0)).source at hca
    rw [hzero] at hca
    dsimp only [mult, f]
    rw [hzero, family_eq B base (hUB hb)]
    exact multiplier_change_chart B ⟨b, hUB hb⟩
      (B.cycle_exact_period ⟨b, hUB hb⟩ j p0).2.1 hca (degree_chart_source (a₀ b))
  have hKsmall : ∀ᶠ v : Param d × ℂ in 𝓝 (base.val, 0),
      ∀ k, K k v ∈ ball 0 u := by
    refine eventually_all.mpr fun k => ?_
    have h : ContinuousAt (K k) (base.val, 0) :=
      (hLK k).2.1.continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr, mem_ball_self ht⟩)
    apply h
    rw [((hLK k).2.2 base.val (mem_ball_self hr)).2.2.2.1]
    exact ball_mem_nhds _ hu
  obtain ⟨δ, hδ, hKδ⟩ := box_of_eventually hKsmall
  let r' := min r δ
  let t' := min t δ
  have hr' := lt_min hr hδ
  have ht' := lt_min ht hδ
  let V := ball base.val r'
  have hVU : V ⊆ U := ball_subset_ball (min_le_left _ _)
  have hVB : V ⊆ B.ball := hVU.trans hUB
  have hLcap (k : Fin p) : DifferentiableOn ℂ (L k) (V ×ˢ ball 0 s) :=
    (hLK k).1.mono (prod_mono hVU Subset.rfl)
  have hKcap (k : Fin p) : DifferentiableOn ℂ (K k) (V ×ˢ ball 0 t) :=
    (hLK k).2.1.mono (prod_mono hVU Subset.rfl)
  have hcenter (k : Fin p) : DifferentiableOn ℂ (fun b => χ (c k) (a b k)) V := by
    intro b hb
    have hh := marked_charted (B.cycle_holomorphic j k) ⟨b, hVB hb⟩ (c k)
      (by rw [← ha b (hVB hb)]; exact ((hLK k).2.2 b (hVU hb)).1)
    apply (hh.self_of_nhds.2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(show ∀ᶠ z in 𝓝 b, z ∈ B.ball from isOpen_ball.mem_nhds (hVB hb))]
      with z hz
    rw [ha z hz]
  let F := fun k => phaseChart (U := V) isOpen_ball (c k) (fun b => a b k) s t
    (L k) (K k) (hcenter k) (hLcap k) (hKcap k)
      (fun b hb => ((hLK k).2.2 b (hVU hb)).2.2.2.2.1)
      (fun b hb => ((hLK k).2.2 b (hVU hb)).2.2.2.2.2)
  refine ⟨⟨r', hr', hVB, F, t', ht', ?_, ?_, ?_, ?_⟩⟩
  · intro b hb k w hw
    exact ⟨hb, ball_subset_ball (min_le_left _ _) hw⟩
  · intro b hb k
    have h := (hLK k).2.2 b (hVU hb)
    rw [← ha b (hVB hb)]
    refine ⟨⟨hb, h.1, ?_, ?_⟩, ?_⟩
    · change χ (c k) (a b k) - χ (c k) (a b k) ∈ ball 0 s
      rw [sub_self]
      exact mem_ball_self hs
    · change L k (b, χ (c k) (a b k) - χ (c k) (a b k)) ∈ ball 0 t
      rw [sub_self, h.2.2.1]
      exact mem_ball_self ht
    · change L k (b, χ (c k) (a b k) - χ (c k) (a b k)) = 0
      rw [sub_self, h.2.2.1]
  · intro b hb
    rw [← hm b (hVU hb)]
    exact hBounds b (hVU hb)
  · intro b hb k x hx hLt
    let z := χ (c k) x - χ (c k) (a b k)
    let w := L k (b, z)
    change w ∈ ball 0 t' at hLt
    have hK := ((hLK k).2.2 b (hVU hb)).2.2.2.2.2 w
      (ball_subset_ball (min_le_left _ _) hLt)
    have hEq : K k (b, w) = z :=
      ((hLK k).2.2 b (hVU hb)).2.2.2.2.1 hK.1 hx.2.2.1 hK.2
    have hz : z ∈ ball 0 u := hEq ▸ hKδ b (ball_subset_ball (min_le_right _ _) hb) w
      (ball_subset_ball (min_le_right _ _) hLt) k
    let l := (nextBasinPhase B ⟨j, k⟩).2
    have hl : (if hh : k.val + 1 < p then (⟨k.val + 1, hh⟩ : Fin p) else p0) = l := by
      apply Fin.ext
      change (if hh : k.val + 1 < p then (⟨k.val + 1, hh⟩ : Fin p) else p0).val =
        (k.val + 1) % p
      by_cases h : k.val + 1 < p
      · simp [h, Nat.mod_eq_of_lt h]
      · have he : k.val + 1 = p := by have := k.isLt; omega
        simp [p0, he]
    have hLift : (χ (c k)).symm (χ (c k) (a b k) + z) = x := by
      simp [z, add_sub_cancel, (χ (c k)).left_inv hx.2.1]
    have h := hStep b (hVU hb) z hz k
    dsimp only at h
    rw [hl, hLift] at h
    have he : (f b).val x = (B.rat ⟨b, hVB hb⟩).val x := by
      dsimp [f]
      rw [family_eq B base (hVB hb)]
    change (f b).val x ∈ (χ (c l)).source ∧
      χ (c l) ((f b).val x) - χ (c l) (a b l) ∈ ball 0 s ∧
      L l (b, χ (c l) ((f b).val x) - χ (c l) (a b l)) =
        (if k.val + 1 < p then 1 else mult b) * w at h
    rw [he, hm b (hVU hb)] at h
    have hcoeff : (if k.val + 1 < p then (1 : ℂ) else basinMultiplier B ⟨b, hVB hb⟩ j) =
        (if k.val + 1 = B.period j then basinMultiplier B ⟨b, hVB hb⟩ j else 1) := by
      by_cases h : k.val + 1 = B.period j
      · simp [p, h]
      · have h' : k.val + 1 < p := by have := k.isLt; omega
        simp [h', h]
    refine ⟨⟨hb, h.1, h.2.1, ?_⟩, ?_⟩
    · change L l (b, χ (c l) ((B.rat ⟨b, hVB hb⟩).val x) - χ (c l) (a b l)) ∈ ball 0 t
      rw [h.2.2]
      have hw := ball_subset_ball (min_le_left _ _) hLt
      rw [mem_ball, dist_zero_right] at hw ⊢
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg w) ?_).trans_lt hw
      split_ifs
      · simp
      · exact (basinMultiplier_lt_one B ⟨b, hVB hb⟩ j).le
    · exact h.2.2.trans (congrArg (fun v => v * w) hcoeff)

private def restrictPhaseChart {n : ℕ} {U V : Set (ParameterSpace n)}
    (L : BasinPhaseChart U) (hV : IsOpen V) : BasinPhaseChart V where
  chart := L.chart.restrOpen (Prod.fst ⁻¹' V) (hV.preimage continuous_fst)
  source_over := fun _ hq => hq.2
  parameter_fixed := fun q hq => L.parameter_fixed q hq.1
  holomorphic := by
    intro q hq
    obtain ⟨c, W, hc, hW, hqw, hmap, hd⟩ := L.holomorphic q hq.1
    refine ⟨c, W ∩ Prod.fst ⁻¹' V, hc, hW.inter (hV.preimage continuous_fst),
      ⟨hqw, hq.2⟩, fun v hv => ⟨(hmap v hv.1).1, (hmap v hv.1).2, hv.2⟩,
      hd.mono inter_subset_left⟩

private theorem restrictPhaseChart_target {n : ℕ} {U V : Set (ParameterSpace n)}
    (L : BasinPhaseChart U) (hV : IsOpen V) {b : ParameterSpace n} {w : ℂ}
    (hb : b ∈ V) (hw : (b, w) ∈ L.chart.target) :
    (b, w) ∈ (restrictPhaseChart L hV).chart.target := by
  have hsrc := L.chart.map_target hw
  have hp : (L.chart.symm (b, w)).1 = b :=
    (L.parameter_fixed _ hsrc).symm.trans (congrArg Prod.fst (L.chart.right_inv hw))
  refine ⟨hw, ?_⟩
  change (L.chart.symm (b, w)).1 ∈ V
  rwa [hp]

private theorem inverse_at_center {n : ℕ} {U : Set (ParameterSpace n)}
    (L : BasinPhaseChart U) {b : ParameterSpace n} {x : S}
    (hx : (b, x) ∈ L.chart.source) (h0 : (L.chart (b, x)).2 = 0) :
    L.chart.symm (b, 0) = (b, x) := by
  have h : L.chart (b, x) = (b, 0) := Prod.ext (L.parameter_fixed _ hx) h0
  rw [← h]
  exact L.chart.left_inv hx

private theorem mem_closedPhaseDisk_iff {n : ℕ} {U : Set (ParameterSpace n)}
    (L : BasinPhaseChart U) {b : ParameterSpace n} {x : S} {r : ℝ}
    (ht : ∀ w ∈ closedBall 0 r, (b, w) ∈ L.chart.target) :
    x ∈ L.closedDisk b r ↔ (b, x) ∈ L.chart.source ∧
      (L.chart (b, x)).2 ∈ closedBall 0 r := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hh := ht w hw
    have hs := L.chart.map_target hh
    have hi := L.chart.right_inv hh
    have hp : (L.chart.symm (b, w)).1 = b :=
      (L.parameter_fixed _ hs).symm.trans (congrArg Prod.fst hi)
    rw [show (b, (L.chart.symm (b, w)).2) = L.chart.symm (b, w) from Prod.ext hp.symm rfl]
    exact ⟨hs, (congrArg Prod.snd hi).symm ▸ hw⟩
  · rintro ⟨hs, hw⟩
    refine ⟨_, hw, ?_⟩
    change (L.chart.symm (b, (L.chart (b, x)).2)).2 = x
    rw [show (b, (L.chart (b, x)).2) = L.chart (b, x) from
      Prod.ext (L.parameter_fixed _ hs).symm rfl, L.chart.left_inv hs]

private theorem phases_injective {d : ℕ} (B : ParameterBall d) (b : B.ball) :
    Injective (fun k : BasinPhase B => B.cyclePoint k.1 k.2 b.val) := by
  intro j k h
  change B.cyclePoint j.1 j.2 b.val = B.cyclePoint k.1 k.2 b.val at h
  have hj : B.cyclePoint j.1 j.2 b.val ∈ (B.cycle b j.1).val :=
    (B.cycle_points b j.1).symm.subset ⟨j.2, rfl⟩
  have hk : B.cyclePoint k.1 k.2 b.val ∈ (B.cycle b k.1).val :=
    (B.cycle_points b k.1).symm.subset ⟨k.2, rfl⟩
  have he : j.1 = k.1 := by
    by_contra hn
    exact Set.disjoint_left.mp (B.cycle_disjoint b hn) hj (h.symm ▸ hk)
  obtain ⟨i, j⟩ := j
  obtain ⟨k, l⟩ := k
  dsimp at he
  subst k
  exact congrArg (fun m : Fin (B.period i) => (⟨i, m⟩ : BasinPhase B))
    (B.cycle_injective b.val b.property i h)

set_option maxHeartbeats 700000 in
private theorem exists_unnormalizedCoordinates {d : ℕ} (B : ParameterBall d) (base : B.ball)
    (hg : Generic (B.rat base)) (hm : ∀ j, basinMultiplier B base j ≠ 0) :
    ∃ (C : BasinCoordinates B) (b₀ : C.domain), b₀.val = base.val := by
  classical
  let W := fun j => (exists_cycleCharts B base j (hm j)).some
  let a := fun j : BasinPhase B => B.cyclePoint j.1 j.2 base.val
  obtain ⟨O, hO, hOsep⟩ := (finite_range a).t2_separation
  let F := fun j : BasinPhase B => (W j.1).chart j.2
  let P := fun (j : BasinPhase B) (v : Param d × ℂ) => ((F j).chart.symm v).2
  have hbase (j : BasinPhase B) : P j (base.val, 0) = a j :=
    congrArg Prod.snd (inverse_at_center (F j)
      ((W j.1).centered _ (mem_ball_self (W j.1).radius_pos) j.2).1
      ((W j.1).centered _ (mem_ball_self (W j.1).radius_pos) j.2).2)
  have hP (j : BasinPhase B) : ContinuousAt (P j) (base.val, 0) :=
    continuous_snd.continuousAt.comp ((F j).chart.continuousAt_symm
      ((W j.1).target_disk _ (mem_ball_self (W j.1).radius_pos) _ _
        (mem_ball_self (W j.1).diskRadius_pos)))
  have hcrit (i : Fin (2 * d - 2)) :
      B.criticalPoint i base.val ∈ criticalSet univ (B.rat base).val :=
    (B.critical_exhaustive base).subset ⟨i, rfl⟩
  have hne (j : BasinPhase B) (i : Fin (2 * d - 2)) :
      P j (base.val, 0) ≠ B.criticalPoint i base.val := by
    rw [hbase]
    intro he
    refine no_periodic_critical hg (he.symm ▸ hcrit i) (B.period_pos j.1) ?_
    exact (B.cycle_exact_period base j.1 j.2).2.1
  have hnear : ∀ᶠ v : Param d × ℂ in 𝓝 (base.val, 0),
      v.1 ∈ B.ball ∧ (∀ j, v.1 ∈ ball base.val (W j).radius ∧ v.2 ∈ ball 0 (W j).diskRadius) ∧
        ∀ j, P j v ∈ O (a j) ∧ ∀ i, P j v ≠ B.criticalPoint i v.1 := by
    refine Eventually.and (continuous_fst.continuousAt (isOpen_ball.mem_nhds base.property))
      (Eventually.and (eventually_all.mpr fun j => ?_) (eventually_all.mpr fun j => ?_))
    · exact Eventually.and (continuous_fst.continuousAt (ball_mem_nhds _ (W j).radius_pos))
        (continuous_snd.continuousAt (ball_mem_nhds _ (W j).diskRadius_pos))
    · refine Eventually.and ((hP j) ((hO _).2.mem_nhds ((hbase j).symm ▸ (hO _).1)))
        (eventually_all.mpr fun i => ?_)
      have h : ContinuousAt (B.criticalPoint i) base.val :=
        ChartedAt.continuousAt (marked_charted (B.critical_holomorphic i)
        base _ (degree_chart_source (B.criticalPoint i base.val)))
      have hh : ContinuousAt (fun v : Param d × ℂ => B.criticalPoint i v.1) (base.val, 0) :=
        ContinuousAt.comp (g := B.criticalPoint i) (f := Prod.fst) h continuous_fst.continuousAt
      exact ((hP j).ne_iff_eventually_ne hh).mp (hne j i)
  obtain ⟨ρ, hρ, hsmall⟩ := box_of_eventually hnear
  let V := ball base.val ρ
  have hV : V ⊆ B.ball := fun b hb => (hsmall b hb 0 (mem_ball_self hρ)).1
  let chart := fun j : BasinPhase B => restrictPhaseChart (F j) (V := V) isOpen_ball
  let r := fun _ : Fin B.cycleCount => ρ / 2
  have hz (j : Fin B.cycleCount) : 0 < r j := half_pos hρ
  have hlt (j : Fin B.cycleCount) : r j < ρ := half_lt_self hρ
  have hW (b : V) (j : Fin B.cycleCount) : b.val ∈ ball base.val (W j).radius :=
    ((hsmall b.val b.property 0 (mem_ball_self hρ)).2.1 j).1
  have ht (b : V) (j : BasinPhase B) (w : ℂ) (hw : w ∈ closedBall 0 (r j.1)) :
      (b.val, w) ∈ (chart j).chart.target :=
    restrictPhaseChart_target (F j) isOpen_ball b.property
      ((W j.1).target_disk _ (hW b j.1) _ _
        ((hsmall b.val b.property w (closedBall_subset_ball (hlt j.1) hw)).2.1 j.1).2)
  let C : BasinCoordinates B :=
    { center := base.val
      radius := ρ
      radius_pos := hρ
      subset_ball := hV
      phaseChart := chart
      phaseRadius := r
      phaseRadius_pos := hz
      contains_closedBall := ht
      centered := fun b j => ⟨⟨((W j.1).centered _ (hW b j.1) j.2).1, b.property⟩,
        ((W j.1).centered _ (hW b j.1) j.2).2⟩
      multiplier_bounds := fun b j => (W j).bounds b.val (hW b j)
      transition := ?_
      closedDisk_disjoint := ?_
      closedDisk_criticalFree := ?_ }
  · exact ⟨C, ⟨base.val, mem_ball_self hρ⟩, rfl⟩
  · intro b j x hx
    have hn := (mem_closedPhaseDisk_iff (chart j) (ht b j)).mp hx
    let k := nextBasinPhase B j
    have hOp : ∀ᶠ x' in 𝓝 x, (b.val, x') ∈ (F j).chart.source ∧
        ((F j).chart (b.val, x')).2 ∈ ball 0 (W j.1).diskRadius := by
      have hX := ((F j).chart.open_source.mem_nhds hn.1.1)
      have hC := (continuous_snd.continuousAt.comp ((F j).chart.continuousAt hn.1.1))
      have hw := ((hsmall b.val b.property _ (closedBall_subset_ball (hlt j.1) hn.2)).2.1 j.1).2
      exact (continuous_const.prodMk continuous_id).continuousAt
        (Eventually.and hX (hC (isOpen_ball.mem_nhds hw)))
    filter_upwards [hOp] with y hy
    have hStep := (W j.1).step _ (hW b j.1) j.2 y hy.1 hy.2
    exact ⟨⟨hy.1, b.property⟩, ⟨hStep.1, b.property⟩, hStep.2⟩
  · intro b j k hne
    have hsub (j : BasinPhase B) : (chart j).closedDisk b.val (r j.1) ⊆ O (a j) := by
      rintro _ ⟨w, hw, rfl⟩
      exact ((hsmall b.val b.property w (closedBall_subset_ball (hlt j.1) hw)).2.2 j).1
    exact (hOsep (show a j ∈ range a from ⟨j, rfl⟩) (show a k ∈ range a from ⟨k, rfl⟩) (fun he => hne (phases_injective B base he))).mono
      (hsub j) (hsub k)
  · intro b j
    apply Set.disjoint_left.mpr
    rintro _ ⟨w, hw, rfl⟩ hc
    obtain ⟨i, hi⟩ := (B.critical_exhaustive ⟨b.val, hV b.property⟩).symm.subset hc
    exact ((hsmall b.val b.property w (closedBall_subset_ball (hlt j.1) hw)).2.2 j).2 i hi.symm

private theorem phase_step {d : ℕ} {B : ParameterBall d} (C : BasinCoordinates B)
    (b : C.domain) (j : BasinPhase B) {x : S}
    (hx : x ∈ (C.phaseChart j).disk b.val (C.phaseRadius j.1)) :
    let k := nextBasinPhase B j
    let y := (C.rat b).val x
    y ∈ (C.phaseChart k).disk b.val (C.phaseRadius k.1) ∧
      ((C.phaseChart k).chart (b.val, y)).2 =
        (if j.2.val + 1 = B.period j.1
          then basinMultiplier B ⟨b.val, C.subset_ball b.property⟩ j.1 else 1) *
          ((C.phaseChart j).chart (b.val, x)).2 := by
  have hl := ((YeChenII.BasinPhaseChart.mem_disk_iff (C.phaseChart j)
    (C.contains_closedBall b j)).mp hx).2
  have hc := (C.transition b j x (image_mono ball_subset_closedBall hx)).self_of_nhds
  let k := nextBasinPhase B j
  refine ⟨(YeChenII.BasinPhaseChart.mem_disk_iff (C.phaseChart k)
    (C.contains_closedBall b k)).mpr ⟨hc.2.1, ?_⟩, hc.2.2⟩
  change ((C.phaseChart k).chart (b.val, (C.rat b).val x)).2 ∈ ball 0 (C.phaseRadius j.1)
  have hce : ((C.phaseChart k).chart (b.val, (C.rat b).val x)).2 =
      (if j.2.val + 1 = B.period j.1 then basinMultiplier B ⟨b.val, C.subset_ball b.property⟩ j.1
        else 1) * ((C.phaseChart j).chart (b.val, x)).2 := hc.2.2
  rw [hce]
  rw [mem_ball, dist_zero_right] at hl ⊢
  split_ifs
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (C.multiplier_bounds b j.1).2.le).trans_lt hl
  · rwa [one_mul]

private def phaseAfter {d : ℕ} {B : ParameterBall d} (j : BasinPhase B) (n : ℕ) : BasinPhase B :=
  ⟨j.1, ⟨(j.2.val + n) % B.period j.1, Nat.mod_lt _ (B.period_pos j.1)⟩⟩

private theorem phaseAfter_zero {d : ℕ} {B : ParameterBall d} (j : BasinPhase B) :
    phaseAfter j 0 = j := by
  obtain ⟨i, j⟩ := j
  simp only [phaseAfter, Nat.add_zero, Nat.mod_eq_of_lt j.isLt]

private theorem phaseAfter_succ {d : ℕ} {B : ParameterBall d} (j : BasinPhase B) (n : ℕ) :
    nextBasinPhase B (phaseAfter j n) = phaseAfter j (n + 1) := by
  change ClRecorddefsSpec.nextBasinPhase B (phaseAfter j n) = _
  unfold ClRecorddefsSpec.nextBasinPhase phaseAfter
  simp only [Nat.mod_add_mod, Nat.add_assoc]

private theorem phase_div_succ {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (n + 1) / p = n / p + if n % p + 1 = p then 1 else 0 := by
  have hs : n % p + 1 ≤ p := Nat.succ_le_of_lt (Nat.mod_lt _ hp)
  rw [Nat.succ_div]
  congr 1
  have he : p ∣ n + 1 ↔ n % p + 1 = p := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod n p 1]
    constructor
    · intro h
      by_contra hn
      rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hs hn)] at h
      omega
    · intro h
      rw [h, Nat.mod_self]
  simp only [he]

private theorem phase_iterate {d : ℕ} {B : ParameterBall d} (C : BasinCoordinates B)
    (b : C.domain) (j : BasinPhase B) (x : S)
    (hx : x ∈ (C.phaseChart j).disk b.val (C.phaseRadius j.1)) (n : ℕ) :
    let k := phaseAfter j n
    let y := RatdefsSpec.ratIterate (C.rat b) n x
    y ∈ (C.phaseChart k).disk b.val (C.phaseRadius k.1) ∧
      ((C.phaseChart k).chart (b.val, y)).2 =
        (basinMultiplier B ⟨b.val, C.subset_ball b.property⟩ j.1)^
          ((j.2.val + n) / B.period j.1) * ((C.phaseChart j).chart (b.val, x)).2 := by
  induction n with
  | zero =>
    simp only [phaseAfter_zero, Nat.add_zero, Nat.div_eq_of_lt j.2.isLt, pow_zero, one_mul]
    exact ⟨hx, rfl⟩
  | succ n ih =>
    obtain ⟨hm, he⟩ := phase_step C b (phaseAfter j n) ih.1
    rw [phaseAfter_succ] at hm he
    let y := RatdefsSpec.ratIterate (C.rat b) n x
    have hiter : (C.rat b).val y = RatdefsSpec.ratIterate (C.rat b) (n + 1) x :=
      (iterate_succ_apply' (C.rat b).val n x).symm
    rw [hiter, ih.2] at he
    rw [hiter] at hm
    refine ⟨hm, he.trans ?_⟩
    change (if (j.2.val + n) % B.period j.1 + 1 = B.period j.1
        then basinMultiplier B ⟨b.val, C.subset_ball b.property⟩ j.1 else 1) * _ = _
    rw [← Nat.add_assoc, phase_div_succ (B.period_pos j.1)]
    split_ifs
    · rw [pow_succ', mul_assoc]
    · simp only [Nat.add_zero, one_mul]

@[instance_reducible] private def basinSphereMetric : MetricSpace S :=
  let m := sphericalMetric.choose
  m.replaceTopology sphericalMetric.choose_spec.1.symm

attribute [local instance] basinSphereMetric

private theorem basinSphere_dist (x y : S) : dist x y = DiskSpec.sphericalDist x y :=
  sphericalMetric.choose_spec.2.1 x y

private theorem basinSphere_infDist (x : S) {U : Set S} (hU : U.Nonempty) :
    DiskSpec.sphericalDistToSet x U = infDist x U := by
  unfold DiskSpec.sphericalDistToSet
  simp only [← basinSphere_dist]
  exact (isGLB_infDist hU).csInf_eq (hU.image _)

private theorem disk_tendsToCycle {d : ℕ} {B : ParameterBall d} (C : BasinCoordinates B)
    (b : C.domain) (j : BasinPhase B) (x : S)
    (hx : x ∈ (C.phaseChart j).disk b.val (C.phaseRadius j.1)) :
    CyclesSpec.TendsToCycle x (B.cycle ⟨b.val, C.subset_ball b.property⟩ j.1) := by
  let b' : B.ball := ⟨b.val, C.subset_ball b.property⟩
  let U := (B.cycle b' j.1).val
  have hU : U.Nonempty :=
    ⟨B.cyclePoint j.1 j.2 b.val, (B.cycle_points b' j.1).symm.subset ⟨j.2, rfl⟩⟩
  let y := fun n => RatdefsSpec.ratIterate (C.rat b) n x
  let m := basinMultiplier B b' j.1
  let v := fun n => ((C.phaseChart (phaseAfter j n)).chart (b.val, y n)).2
  have hv (n) : v n = m ^ ((j.2.val + n) / B.period j.1) *
      ((C.phaseChart j).chart (b.val, x)).2 := (phase_iterate C b j x hx n).2
  have ht : Tendsto (fun n => (j.2.val + n) / B.period j.1) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (k * B.period j.1)] with n hn
    exact (Nat.le_div_iff_mul_le (B.period_pos j.1)).mpr (hn.trans (Nat.le_add_left _ _))
  have hv0 : Tendsto v atTop (𝓝 0) := by
    simp only [funext hv]
    have hm : ‖m‖ < 1 := (C.multiplier_bounds b j.1).2
    simpa only [zero_mul, comp_apply] using
      (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hm).comp ht).mul_const
        ((C.phaseChart j).chart (b.val, x)).2)
  have hd0 (k : Fin (B.period j.1)) :
      Tendsto (fun n => dist ((C.phaseChart ⟨j.1, k⟩).chart.symm (b.val, v n)).2
        (B.cyclePoint j.1 k b.val)) atTop (𝓝 0) := by
    let L := C.phaseChart ⟨j.1, k⟩
    have h0 := inverse_at_center L (C.centered b ⟨j.1, k⟩).1 (C.centered b ⟨j.1, k⟩).2
    have hcont := continuous_snd.continuousAt.comp
      ((L.chart.continuousAt_symm (C.contains_closedBall b ⟨j.1, k⟩ 0
        (mem_closedBall_self (C.phaseRadius_pos j.1).le))).comp
          (continuous_const.prodMk continuous_id).continuousAt)
    have hlim := hcont.tendsto.comp hv0
    change Tendsto (fun n => (L.chart.symm (b.val, v n)).2) atTop
      (𝓝 (L.chart.symm (b.val, 0)).2) at hlim
    rw [h0] at hlim
    simpa using hlim.dist (tendsto_const_nhds (x := B.cyclePoint j.1 k b.val))
  change Tendsto (fun n => DiskSpec.sphericalDistToSet (y n) U) atTop (𝓝 0)
  simp only [basinSphere_infDist _ hU]
  apply tendsto_order.mpr
  refine ⟨fun e he => Eventually.of_forall fun _ => he.trans_le infDist_nonneg, fun e he => ?_⟩
  have hh : ∀ᶠ n in atTop, ∀ k : Fin (B.period j.1),
      dist ((C.phaseChart ⟨j.1, k⟩).chart.symm (b.val, v n)).2
        (B.cyclePoint j.1 k b.val) < e :=
    eventually_all.mpr fun k => (tendsto_order.mp (hd0 k)).2 e he
  filter_upwards [hh] with n hn
  let k := phaseAfter j n
  have hmem : B.cyclePoint j.1 k.2 b.val ∈ U :=
    (B.cycle_points b' j.1).symm.subset ⟨k.2, rfl⟩
  have hs := ((YeChenII.BasinPhaseChart.mem_disk_iff (C.phaseChart k)
    (C.contains_closedBall b k)).mp (phase_iterate C b j x hx n).1).1
  have hparam : (b.val, v n) = (C.phaseChart k).chart (b.val, y n) :=
    Prod.ext ((C.phaseChart k).parameter_fixed _ hs).symm rfl
  have hdist : dist ((C.phaseChart k).chart.symm (b.val, v n)).2
      (B.cyclePoint j.1 k.2 b.val) < e := hn k.2
  rw [hparam, (C.phaseChart k).chart.left_inv hs] at hdist
  exact (infDist_le_dist_of_mem hmem).trans_lt hdist

private theorem critical_entry_tendsToCycle {d : ℕ} {B : ParameterBall d}
    (C : BasinCoordinates B) (b : C.domain) (i : Fin (2 * d - 2)) {n : ℕ}
    {j : BasinPhase B}
    (h : C.criticalOrbit b i n ∈ (C.phaseChart j).disk b.val (C.phaseRadius j.1)) :
    CyclesSpec.TendsToCycle (B.criticalPoint i b.val)
      (B.cycle ⟨b.val, C.subset_ball b.property⟩ j.1) := by
  let U := (B.cycle ⟨b.val, C.subset_ball b.property⟩ j.1).val
  let f := (C.rat b).val
  let x := B.criticalPoint i b.val
  change Tendsto (fun k => DiskSpec.sphericalDistToSet (f^[k] x) U) atTop (𝓝 0)
  apply (tendsto_add_atTop_iff_nat n).mp
  simp only [iterate_add_apply]
  exact disk_tendsToCycle C b j (f^[n] x) h

private def shrinkPhaseRadii {d : ℕ} {B : ParameterBall d} (C : BasinCoordinates B)
    (r : Fin B.cycleCount → ℝ) (hr : ∀ j, 0 < r j) (hle : ∀ j, r j ≤ C.phaseRadius j) :
    BasinCoordinates B :=
  { C with
    phaseRadius := r
    phaseRadius_pos := hr
    contains_closedBall := fun b j w hw => C.contains_closedBall b j w
      (closedBall_subset_closedBall (hle j.1) hw)
    transition := fun b j x hx => C.transition b j x
      (image_mono (closedBall_subset_closedBall (hle j.1)) hx)
    closedDisk_disjoint := fun b _ _ hjk => (C.closedDisk_disjoint b hjk).mono
      (image_mono (closedBall_subset_closedBall (hle _)))
      (image_mono (closedBall_subset_closedBall (hle _)))
    closedDisk_criticalFree := fun b j => (C.closedDisk_criticalFree b j).mono_left
      (image_mono (closedBall_subset_closedBall (hle _))) }

private def cycleDisks {d : ℕ} {B : ParameterBall d} (C : BasinCoordinates B)
    (b : C.domain) (j : Fin B.cycleCount) : Set S :=
  ⋃ k : Fin (B.period j), (C.phaseChart ⟨j, k⟩).disk b.val (C.phaseRadius j)

private theorem tends_eventually_cycleDisks {d : ℕ} {B : ParameterBall d}
    (C D : BasinCoordinates B) (b : C.domain) (hD : b.val ∈ D.domain)
    (j : Fin B.cycleCount) (x : S)
    (h : CyclesSpec.TendsToCycle x (B.cycle ⟨b.val, C.subset_ball b.property⟩ j)) :
    ∀ᶠ n in atTop, RatdefsSpec.ratIterate (C.rat b) n x ∈ cycleDisks D ⟨b.val, hD⟩ j := by
  let b' : B.ball := ⟨b.val, C.subset_ball b.property⟩
  let U := (B.cycle b' j).val
  let V := cycleDisks D ⟨b.val, hD⟩ j
  have hU : U = range (fun k => B.cyclePoint j k b.val) := B.cycle_points b' j
  have hN : U.Nonempty := hU.symm ▸ ⟨_, ⟨⟨0, B.period_pos j⟩, rfl⟩⟩
  have hUV : U ⊆ V := by
    rw [hU]
    rintro _ ⟨k, rfl⟩
    refine mem_iUnion.mpr ⟨k, (YeChenII.BasinPhaseChart.mem_disk_iff (D.phaseChart ⟨j, k⟩)
      (D.contains_closedBall ⟨b.val, hD⟩ ⟨j, k⟩)).mpr ⟨(D.centered ⟨b.val, hD⟩ ⟨j, k⟩).1, ?_⟩⟩
    rw [(D.centered ⟨b.val, hD⟩ ⟨j, k⟩).2]
    exact mem_ball_self (D.phaseRadius_pos j)
  have hOpen : IsOpen V :=
    isOpen_iUnion fun k => YeChenII.BasinPhaseChart.isOpen_disk (D.phaseChart ⟨j, k⟩)
      (D.contains_closedBall ⟨b.val, hD⟩ ⟨j, k⟩)
  have hComp : IsCompact U := by rw [hU]; exact (finite_range _).isCompact
  obtain ⟨ε, hε, hsub⟩ := hComp.exists_thickening_subset_open hOpen hUV
  change Tendsto (fun n => DiskSpec.sphericalDistToSet (RatdefsSpec.ratIterate (C.rat b) n x) U)
    atTop (𝓝 0) at h
  filter_upwards [(tendsto_order.mp h).2 ε hε] with n hn
  exact hsub ((mem_thickening_iff_infDist_lt hN).mpr (by
    rwa [← basinSphere_infDist _ hN]))

private theorem critical_has_entry {d : ℕ} {B : ParameterBall d} (C : BasinCoordinates B)
    (b : C.domain) (i : ↥B.attracted) : ∃ n, C.criticalOrbit b i.val n ∈ C.trappingSet b := by
  have h := tends_eventually_cycleDisks C C b b.property (B.assignedCycle i)
    (B.criticalPoint i.val b.val) (B.attracted_tends ⟨b.val, C.subset_ball b.property⟩ i)
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨k, hk⟩ := mem_iUnion.mp hn
  exact ⟨n, mem_iUnion.mpr ⟨⟨B.assignedCycle i, k⟩, hk⟩⟩

private theorem critical_entry_assigned {d : ℕ} {B : ParameterBall d} (C : BasinCoordinates B)
    (b : C.domain) (i : ↥B.attracted) {n : ℕ} {j : BasinPhase B}
    (hx : C.criticalOrbit b i.val n ∈ (C.phaseChart j).disk b.val (C.phaseRadius j.1)) :
    j.1 = B.assignedCycle i := by
  by_contra hne
  have h₁ := tends_eventually_cycleDisks C C b b.property j.1 (B.criticalPoint i.val b.val)
    (critical_entry_tendsToCycle C b i.val hx)
  have h₂ := tends_eventually_cycleDisks C C b b.property (B.assignedCycle i)
    (B.criticalPoint i.val b.val) (B.attracted_tends ⟨b.val, C.subset_ball b.property⟩ i)
  obtain ⟨m, hm₁, hm₂⟩ := (h₁.and h₂).exists
  obtain ⟨k, hk⟩ := mem_iUnion.mp hm₁
  obtain ⟨l, hl⟩ := mem_iUnion.mp hm₂
  exact Set.disjoint_left.mp (C.closedDisk_disjoint b
    (show (⟨j.1, k⟩ : BasinPhase B) ≠ ⟨B.assignedCycle i, l⟩ from
      fun e => hne (congrArg Sigma.fst e))) (image_mono ball_subset_closedBall hk)
    (image_mono ball_subset_closedBall hl)

private theorem unattracted_no_entry {d : ℕ} {B : ParameterBall d}
    (C : BasinCoordinates B) (b : C.domain) (i : Fin (2 * d - 2)) (hi : i ∉ B.attracted)
    (n : ℕ) : C.criticalOrbit b i n ∉ C.trappingSet b := by
  intro h
  obtain ⟨j, hj⟩ := mem_iUnion.mp h
  let b' : B.ball := ⟨b.val, C.subset_ball b.property⟩
  exact B.remaining_unattracted b' i hi (B.cycle b' j.1) (B.cycle_attracting b' j.1)
    (critical_entry_tendsToCycle C b i hj)

private theorem entry_record_ne_zero {d : ℕ} {B : ParameterBall d} (C : BasinCoordinates B)
    (b : C.domain) (hg : Generic (C.rat b)) (i : Fin (2 * d - 2))
    (n : ℕ) (j : BasinPhase B)
    (h : C.criticalOrbit b i n ∈ (C.phaseChart j).disk b.val (C.phaseRadius j.1)) :
    ((C.phaseChart j).chart (b.val, C.criticalOrbit b i n)).2 ≠ 0 := by
  let b' : B.ball := ⟨b.val, C.subset_ball b.property⟩
  have hcrit : B.criticalPoint i b.val ∈ criticalSet univ (C.rat b).val :=
    (B.critical_exhaustive b').subset ⟨i, rfl⟩
  have hs := ((YeChenII.BasinPhaseChart.mem_disk_iff (C.phaseChart j)
    (C.contains_closedBall b j)).mp h).1
  intro hzero
  have he := congrArg Prod.snd ((inverse_at_center (C.phaseChart j) hs hzero).symm.trans
    (inverse_at_center (C.phaseChart j) (C.centered b j).1 (C.centered b j).2))
  apply no_critical_lands_on_periodic hg hcrit (B.period_pos j.1)
  change RatdefsSpec.ratIterate (C.rat b) (B.period j.1) (C.criticalOrbit b i n) =
    C.criticalOrbit b i n
  change C.criticalOrbit b i n = B.cyclePoint j.1 j.2 b.val at he
  rw [he]
  exact (B.cycle_exact_period b' j.1 j.2).2.1

private def scaleFiber {n : ℕ} {V : Set (ParameterSpace n)} (hV : IsOpen V)
    (α : ParameterSpace n → ℂ) (hα : DifferentiableOn ℂ α V)
    (hnz : ∀ b ∈ V, α b ≠ 0) :
    OpenPartialHomeomorph (ParameterSpace n × ℂ) (ParameterSpace n × ℂ) :=
  { toFun := fun q => (q.1, α q.1 * q.2)
    invFun := fun q => (q.1, (α q.1)⁻¹ * q.2)
    source := Prod.fst ⁻¹' V
    target := Prod.fst ⁻¹' V
    map_source' := fun _ hq => hq
    map_target' := fun _ hq => hq
    left_inv' := fun q hq => Prod.ext rfl (by
      simp [hnz _ hq])
    right_inv' := fun q hq => Prod.ext rfl (by
      simp [hnz _ hq])
    continuousOn_toFun := by
      intro q hq
      exact (continuous_fst.continuousAt.prodMk
        (((hα.continuousOn.continuousAt (hV.mem_nhds hq)).comp continuous_fst.continuousAt).mul
          continuous_snd.continuousAt)).continuousWithinAt
    continuousOn_invFun := by
      intro q hq
      exact (continuous_fst.continuousAt.prodMk
        ((((hα.continuousOn.continuousAt (hV.mem_nhds hq)).comp continuous_fst.continuousAt).inv₀
          (hnz _ hq)).mul continuous_snd.continuousAt)).continuousWithinAt
    open_source := hV.preimage continuous_fst
    open_target := hV.preimage continuous_fst }

private def scalePhase {n : ℕ} {U V : Set (ParameterSpace n)}
    (L : BasinPhaseChart U) (hV : IsOpen V) (α : ParameterSpace n → ℂ)
    (hα : DifferentiableOn ℂ α V) (hnz : ∀ b ∈ V, α b ≠ 0) : BasinPhaseChart V :=
  { chart := L.chart.trans (scaleFiber hV α hα hnz)
    source_over := fun q hq => (L.parameter_fixed q hq.1) ▸ hq.2
    parameter_fixed := fun q hq => L.parameter_fixed q hq.1
    holomorphic := by
      intro q hq
      obtain ⟨c, W, hc, hW, hqw, hmap, hd⟩ := L.holomorphic q hq.1
      refine ⟨c, W ∩ Prod.fst ⁻¹' V, hc, hW.inter (hV.preimage continuous_fst),
        ⟨hqw, (L.parameter_fixed q hq.1) ▸ hq.2⟩, ?_, ?_⟩
      · intro v hv
        have hs := (hmap v hv.1).2
        refine ⟨(hmap v hv.1).1, hs, ?_⟩
        change (L.chart (v.1, (χ c).symm v.2)).1 ∈ V
        rw [L.parameter_fixed _ hs]
        exact hv.2
      · have hprod := (hα.comp differentiableOn_fst
          (show MapsTo Prod.fst (W ∩ Prod.fst ⁻¹' V) V from fun _ hv => hv.2)).mul
            (hd.mono inter_subset_left)
        apply hprod.congr
        intro v hv
        change α ((L.chart (v.1, (χ c).symm v.2)).1) *
          (L.chart (v.1, (χ c).symm v.2)).2 = _
        rw [L.parameter_fixed _ (hmap v hv.1).2]
        rfl }

private theorem scalePhase_source {n : ℕ} {U V : Set (ParameterSpace n)}
    (L : BasinPhaseChart U) (hV : IsOpen V) (α : ParameterSpace n → ℂ)
    (hα : DifferentiableOn ℂ α V) (hnz : ∀ b ∈ V, α b ≠ 0)
    {b : ParameterSpace n} {x : S} (hb : b ∈ V) (hx : (b, x) ∈ L.chart.source) :
    (b, x) ∈ (scalePhase L hV α hα hnz).chart.source := by
  refine ⟨hx, ?_⟩
  change (L.chart (b, x)).1 ∈ V
  rwa [L.parameter_fixed _ hx]

private theorem scalePhase_target {n : ℕ} {U V : Set (ParameterSpace n)}
    (L : BasinPhaseChart U) (hV : IsOpen V) (α : ParameterSpace n → ℂ)
    (hα : DifferentiableOn ℂ α V) (hnz : ∀ b ∈ V, α b ≠ 0)
    {b : ParameterSpace n} {w : ℂ} (hb : b ∈ V)
    (hw : (b, (α b)⁻¹ * w) ∈ L.chart.target) :
    (b, w) ∈ (scalePhase L hV α hα hnz).chart.target := ⟨hb, hw⟩

private theorem scalePhase_apply {n : ℕ} {U V : Set (ParameterSpace n)}
    (L : BasinPhaseChart U) (hV : IsOpen V) (α : ParameterSpace n → ℂ)
    (hα : DifferentiableOn ℂ α V) (hnz : ∀ b ∈ V, α b ≠ 0)
    {b : ParameterSpace n} {x : S} (hx : (b, x) ∈ L.chart.source) :
    ((scalePhase L hV α hα hnz).chart (b, x)).2 =
      α b * (L.chart (b, x)).2 := by
  change α (L.chart (b, x)).1 * (L.chart (b, x)).2 = _
  rw [L.parameter_fixed _ hx]

private def scaleBasinCoordinates {d : ℕ} {B : ParameterBall d} (C : BasinCoordinates B)
    (base : C.domain) (ρ : ℝ) (hρ : 0 < ρ) (hsub : ball base.val ρ ⊆ C.domain)
    (α : Fin B.cycleCount → Param d → ℂ)
    (hα : ∀ j, DifferentiableOn ℂ (α j) (ball base.val ρ))
    (hnz : ∀ j, ∀ b ∈ ball base.val ρ, α j b ≠ 0)
    (r : Fin B.cycleCount → ℝ) (hr : ∀ j, 0 < r j)
    (hle : ∀ j, ∀ b ∈ ball base.val ρ, ‖(α j b)⁻¹‖ * r j ≤ C.phaseRadius j) :
    BasinCoordinates B := by
  let V := ball base.val ρ
  let F := fun j : BasinPhase B =>
    scalePhase (C.phaseChart j) (V := V) isOpen_ball (α j.1) (hα j.1) (hnz j.1)
  have hmem (b : V) (j : BasinPhase B) (w : ℂ) (hw : w ∈ closedBall 0 (r j.1)) :
      (α j.1 b.val)⁻¹ * w ∈ closedBall 0 (C.phaseRadius j.1) := by
    rw [mem_closedBall, dist_zero_right, norm_mul]
    rw [mem_closedBall, dist_zero_right] at hw
    exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (hle j.1 _ b.property)
  have hsubset (b : V) (j : BasinPhase B) :
      (F j).closedDisk b.val (r j.1) ⊆ (C.phaseChart j).closedDisk b.val (C.phaseRadius j.1) := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hmem b j w hw, rfl⟩
  refine
    { center := base.val
      radius := ρ
      radius_pos := hρ
      subset_ball := hsub.trans C.subset_ball
      phaseChart := F
      phaseRadius := r
      phaseRadius_pos := hr
      contains_closedBall := fun b j w hw =>
        scalePhase_target _ isOpen_ball _ _ _ b.property
          (C.contains_closedBall ⟨b.val, hsub b.property⟩ j _ (hmem b j w hw))
      centered := ?_
      multiplier_bounds := fun b j => C.multiplier_bounds ⟨b.val, hsub b.property⟩ j
      transition := ?_
      closedDisk_disjoint := fun b _ _ h =>
        (C.closedDisk_disjoint ⟨b.val, hsub b.property⟩ h).mono (hsubset b _) (hsubset b _)
      closedDisk_criticalFree := fun b j =>
        (C.closedDisk_criticalFree ⟨b.val, hsub b.property⟩ j).mono_left (hsubset b j) }
  · intro b j
    have hc := C.centered ⟨b.val, hsub b.property⟩ j
    exact ⟨scalePhase_source _ isOpen_ball _ _ _ b.property hc.1,
      (scalePhase_apply _ isOpen_ball _ _ _ hc.1).trans (by rw [hc.2, mul_zero])⟩
  · intro b j x hx
    let b' : C.domain := ⟨b.val, hsub b.property⟩
    let k := nextBasinPhase B j
    filter_upwards [C.transition b' j x (hsubset b j hx)] with z hz
    have h1 : (b.val, z) ∈ (F j).chart.source :=
      scalePhase_source _ isOpen_ball _ _ _ b.property hz.1
    have h2 : (b.val, (C.rat b').val z) ∈ (F k).chart.source :=
      scalePhase_source _ isOpen_ball _ _ _ b.property hz.2.1
    refine ⟨h1, h2, ?_⟩
    have he₁ : ((F j).chart (b.val, z)).2 = α j.1 b.val * ((C.phaseChart j).chart (b.val, z)).2 :=
      scalePhase_apply _ isOpen_ball _ _ _ hz.1
    have he₂ : ((F k).chart (b.val, (C.rat b').val z)).2 =
        α j.1 b.val * ((C.phaseChart k).chart (b.val, (C.rat b').val z)).2 :=
      scalePhase_apply _ isOpen_ball _ _ _ hz.2.1
    change ((F k).chart (b.val, (C.rat b').val z)).2 = _
    have hraw : ((C.phaseChart k).chart (b.val, (C.rat b').val z)).2 = _ := hz.2.2
    rw [he₂, he₁, hraw]
    ring

private theorem orbit_charted {d : ℕ} {B : ParameterBall d} (base b : B.ball)
    (i : Fin (2 * d - 2)) (m : ℕ) :
    let o := fun z => RatdefsSpec.ratIterate (family B base z) m (B.criticalPoint i z)
    ChartedAt o b.val (degreeCoordinate (o b.val)) :=
  ChartedAt.rat_iterate (f := family B base) (B := B.ball) (i := B.chart)
    (b := fun v : Param d => v) (x := b.val)
    (hd := by have := B.degree_ge_two; omega) (isOpen_ball.mem_nhds b.property)
    (family_coefficient B base) (Eventually.of_forall fun _ => differentiableAt_id)
    (marked_charted (B.critical_holomorphic i) b _ (degree_chart_source _)) m
    (degree_chart_source _)

private theorem eventually_outside_scaled_disk {d : ℕ} {B : ParameterBall d}
    (C : BasinCoordinates B) (b₀ : C.domain) (j : BasinPhase B)
    (r : ℝ) (hle : r ≤ C.phaseRadius j.1)
    (g : Param d → S) (hg : ContinuousAt g b₀.val)
    (α : Param d → ℂ) (hα : ContinuousAt α b₀.val) (hα₀ : α b₀.val = 1)
    (h : g b₀.val ∉ (C.phaseChart j).closedDisk b₀.val r) :
    ∀ᶠ b in 𝓝 b₀.val, ∀ w ∈ closedBall 0 r,
      ((C.phaseChart j).chart.symm (b, (α b)⁻¹ * w)).2 ≠ g b := by
  apply (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually
  intro w hw
  let P := fun q : Param d × ℂ => (q.1, (α q.1)⁻¹ * q.2)
  have hp : P (b₀.val, w) = (b₀.val, w) := by simp [P, hα₀]
  have hneq : α b₀.val ≠ 0 := hα₀.symm ▸ one_ne_zero
  have hα' : ContinuousAt (fun q : Param d × ℂ => α q.1) (b₀.val, w) :=
    ContinuousAt.comp' (g := α) (f := Prod.fst) (x := (b₀.val, w)) hα continuous_fst.continuousAt
  have hP : ContinuousAt P (b₀.val, w) := continuous_fst.continuousAt.prodMk
    ((hα'.inv₀ hneq).mul continuous_snd.continuousAt)
  have htar := C.contains_closedBall b₀ j w (closedBall_subset_closedBall hle hw)
  have hinv := (C.phaseChart j).chart.continuousAt_symm htar
  have hcomp : ContinuousAt (fun q => ((C.phaseChart j).chart.symm (P q)).2) (b₀.val, w) :=
    continuous_snd.continuousAt.comp (ContinuousAt.comp (g := (C.phaseChart j).chart.symm)
      (f := P) (hp.symm ▸ hinv) hP)
  apply (hcomp.ne_iff_eventually_ne (ContinuousAt.comp (g := g) (f := Prod.fst) hg
    (continuous_fst.continuousAt (x := (b₀.val, w))))).mp
  change ((C.phaseChart j).chart.symm (P (b₀.val, w))).2 ≠ g b₀.val
  rw [show P (b₀.val, w) = (b₀.val, w) from hp]
  exact fun he => h ⟨w, hw, he⟩

set_option maxHeartbeats 1600000 in
private theorem normalizeCoordinates {d : ℕ} {B : ParameterBall d}
    (C : BasinCoordinates B) (b₀ : C.domain) (hg : Generic (C.rat b₀)) :
    ∃ R : BasinRecords B, R.center = b₀.val ∧ R.normalizationBase.val = b₀.val ∧
      ∀ j : BasinPhase B, ∀ i : Fin (2 * d - 2), ∀ m : ℕ,
        R.toBasinCoordinates.criticalOrbit R.normalizationBase i m ∉
          (R.phaseChart j).closedDisk b₀.val (R.phaseRadius j.1) \
            (R.phaseChart j).disk b₀.val (R.phaseRadius j.1) := by
  classical
  let base : B.ball := ⟨b₀.val, C.subset_ball b₀.property⟩
  let o := fun i m b => RatdefsSpec.ratIterate (family B base b) m (B.criticalPoint i b)
  have ho (i m) (b : C.domain) : o i m b.val = C.criticalOrbit b i m := by
    dsimp [o]
    rw [family_eq B base (C.subset_ball b.property)]
    rfl
  let rv := fun (j : Fin B.cycleCount) (v : Fin (B.period j) × Fin (2 * d - 2) × ℕ) =>
    ‖((C.phaseChart ⟨j, v.1⟩).chart (b₀.val, o v.2.1 v.2.2 b₀.val)).2‖
  choose r hr havoid using fun j => exists_radius_avoiding (C.phaseRadius j)
    (C.phaseRadius_pos j) (rv j)
  have hrpos (j) : 0 < r j := (hr j).1
  have hrlt (j) : r j < C.phaseRadius j := (hr j).2
  let D := shrinkPhaseRadii C r hrpos (fun j => (hrlt j).le)
  let bD : D.domain := ⟨b₀.val, b₀.property⟩
  have hboundary (j : BasinPhase B) (i : Fin (2 * d - 2)) (m : ℕ) :
      o i m b₀.val ∉ (C.phaseChart j).closedDisk b₀.val (r j.1) \
        (C.phaseChart j).disk b₀.val (r j.1) := by
    intro h
    have ht : ∀ w ∈ closedBall 0 (r j.1), (b₀.val, w) ∈ (C.phaseChart j).chart.target :=
      D.contains_closedBall bD j
    have hc := (mem_closedPhaseDisk_iff (C.phaseChart j) ht).mp h.1
    have hle : rv j.1 (j.2, i, m) ≤ r j.1 := by
      change ‖((C.phaseChart j).chart (b₀.val, o i m b₀.val)).2‖ ≤ r j.1
      simpa only [mem_closedBall, dist_zero_right] using hc.2
    have hge : r j.1 ≤ rv j.1 (j.2, i, m) := le_of_not_gt fun hl =>
      h.2 ((YeChenII.BasinPhaseChart.mem_disk_iff (C.phaseChart j) ht).mpr
        ⟨hc.1, by
          rw [mem_ball, dist_zero_right]
          exact hl⟩)
    exact havoid j.1 ⟨(j.2, i, m), le_antisymm hle hge⟩
  let n := fun i => Nat.find (critical_has_entry D bD i)
  have hmin (i : ↥B.attracted) : D.criticalOrbit bD i.val (n i) ∈ D.trappingSet bD :=
    Nat.find_spec (critical_has_entry D bD i)
  have hbefore (i : ↥B.attracted) (m : ℕ) (hm : m < n i) :
      D.criticalOrbit bD i.val m ∉ D.trappingSet bD :=
    Nat.find_min (critical_has_entry D bD i) hm
  have hpos (i : ↥B.attracted) : 1 ≤ n i := by
    by_contra! h
    have hn : n i = 0 := by omega
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hmin i)
    have hcrit : D.criticalOrbit bD i.val (n i) ∈ criticalSet univ (D.rat bD).val := by
      rw [hn]
      exact (B.critical_exhaustive base).subset ⟨i.val, rfl⟩
    exact Set.disjoint_left.mp (D.closedDisk_criticalFree bD j)
      (image_mono ball_subset_closedBall hj) hcrit
  have hphase (i : ↥B.attracted) :
      ∃ k : Fin (B.period (B.assignedCycle i)),
        D.criticalOrbit bD i.val (n i) ∈
          (D.phaseChart ⟨B.assignedCycle i, k⟩).disk b₀.val (r (B.assignedCycle i)) := by
    obtain ⟨⟨j, k⟩, hk⟩ := mem_iUnion.mp (hmin i)
    have he : j = B.assignedCycle i := critical_entry_assigned D bD i hk
    subst j
    exact ⟨k, hk⟩
  choose phase hentry using hphase
  let J := fun i : ↥B.attracted => (⟨B.assignedCycle i, phase i⟩ : BasinPhase B)
  let ℓ := fun (i : ↥B.attracted) b => ((C.phaseChart (J i)).chart (b, o i.val (n i) b)).2
  have hentry' (i : ↥B.attracted) : o i.val (n i) b₀.val ∈
      (C.phaseChart (J i)).disk b₀.val (r (J i).1) := by
    rw [ho]
    exact hentry i
  have hsource (i : ↥B.attracted) :
      (b₀.val, o i.val (n i) b₀.val) ∈ (C.phaseChart (J i)).chart.source :=
    ((YeChenII.BasinPhaseChart.mem_disk_iff (C.phaseChart (J i))
      (D.contains_closedBall bD (J i))).mp (hentry' i)).1
  have hℓmem (i : ↥B.attracted) : ℓ i b₀.val ∈ ball 0 (r (J i).1) :=
    ((YeChenII.BasinPhaseChart.mem_disk_iff (C.phaseChart (J i))
      (D.contains_closedBall bD (J i))).mp (hentry' i)).2
  have hℓ₀ (i : ↥B.attracted) : ℓ i b₀.val ≠ 0 := by
    dsimp [ℓ]
    rw [ho]
    exact entry_record_ne_zero D bD hg i.val (n i) (J i) (hentry i)
  have hoc (i m) : ContinuousAt (o i m) b₀.val :=
    ChartedAt.continuousAt (orbit_charted base base i m)
  have hℓ (i : ↥B.attracted) : ContinuousAt (ℓ i) b₀.val :=
    (charted_record (C.phaseChart (J i)) (orbit_charted base base i.val (n i))
      (hsource i)).continuousAt
  have hnearℓ : ∀ᶠ b in 𝓝 b₀.val, ∀ i : ↥B.attracted,
      (b, o i.val (n i) b) ∈ (C.phaseChart (J i)).chart.source ∧
        DifferentiableAt ℂ (ℓ i) b ∧ ℓ i b ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    have hs := ((continuous_id.continuousAt.prodMk (hoc i.val (n i)))
      ((C.phaseChart (J i)).chart.open_source.mem_nhds (hsource i)))
    filter_upwards [hs, (hℓ i).eventually_ne (hℓ₀ i),
      (show ∀ᶠ b in 𝓝 b₀.val, b ∈ B.ball from isOpen_ball.mem_nhds base.property)]
      with b hb hn hB
    exact ⟨hb, charted_record (C.phaseChart (J i)) (orbit_charted base ⟨b, hB⟩ i.val (n i)) hb, hn⟩
  let i₀ := fun j => (B.assignedCycle_surjective j).choose
  have hi₀ (j) : B.assignedCycle (i₀ j) = j := (B.assignedCycle_surjective j).choose_spec
  let α := fun j b => ℓ (i₀ j) b₀.val / ℓ (i₀ j) b
  have hα₀ (j) : α j b₀.val = 1 := div_self (hℓ₀ (i₀ j))
  have hαc (j) : ContinuousAt (α j) b₀.val :=
    continuousAt_const.div (hℓ (i₀ j)) (hℓ₀ (i₀ j))
  have hscales : ∀ᶠ b in 𝓝 b₀.val, ∀ j,
      ‖(α j b)⁻¹‖ * r j < C.phaseRadius j := by
    apply eventually_all.mpr
    intro j
    have hc := (((hαc j).inv₀ (by rw [hα₀]; exact one_ne_zero)).norm.mul_const (r j))
    apply hc.eventually_lt continuousAt_const
    change ‖(α j b₀.val)⁻¹‖ * r j < C.phaseRadius j
    rw [hα₀, inv_one, norm_one, one_mul]
    exact hrlt j
  have hentryNear : ∀ᶠ b in 𝓝 b₀.val, ∀ i : ↥B.attracted,
      α (J i).1 b * ℓ i b ∈ ball 0 (r (J i).1) := by
    refine eventually_all.mpr fun i => ?_
    apply (hαc (J i).1).mul (hℓ i)
    change ball 0 (r (J i).1) ∈ 𝓝 (α (J i).1 b₀.val * ℓ i b₀.val)
    rw [hα₀, one_mul]
    exact isOpen_ball.mem_nhds (hℓmem i)
  have hbeforeNear : ∀ᶠ b in 𝓝 b₀.val, ∀ (i : ↥B.attracted) (m : Fin (n i))
      (j : BasinPhase B), ∀ w ∈ closedBall 0 (r j.1),
        ((C.phaseChart j).chart.symm (b, (α j.1 b)⁻¹ * w)).2 ≠ o i.val m.val b := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun m => eventually_all.mpr fun j => ?_
    apply eventually_outside_scaled_disk C b₀ j _ (hrlt j.1).le
      (o i.val m.val) (hoc i.val m.val) (α j.1) (hαc j.1) (hα₀ j.1)
    intro hh
    apply hbefore i m.val m.isLt
    exact mem_iUnion.mpr ⟨j, by
      have hh' : o i.val m.val b₀.val ∈ (C.phaseChart j).disk b₀.val (r j.1) := by
        by_contra hn
        exact hboundary j i.val m.val ⟨hh, hn⟩
      rwa [ho] at hh'⟩
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.mp
    (Eventually.and (isOpen_ball.mem_nhds b₀.property)
      (hnearℓ.and (hscales.and (hentryNear.and hbeforeNear))))
  have hnear (b : Param d) (hb : b ∈ ball b₀.val ρ) := hρN hb
  have hsub : ball b₀.val ρ ⊆ C.domain := fun b hb => (hnear b hb).1
  have hαhol (j) : DifferentiableOn ℂ (α j) (ball b₀.val ρ) := by
    intro b hb
    have h := (hnear b hb).2.1 (i₀ j)
    have hc : DifferentiableAt ℂ (fun _ : Param d => ℓ (i₀ j) b₀.val) b :=
      differentiableAt_const _
    simpa only [α, div_eq_mul_inv] using
      (hc.fun_mul (h.2.1.fun_inv h.2.2)).differentiableWithinAt
  have hαnz (j) (b) (hb : b ∈ ball b₀.val ρ) : α j b ≠ 0 :=
    div_ne_zero (hℓ₀ (i₀ j)) ((hnear b hb).2.1 (i₀ j)).2.2
  let N := scaleBasinCoordinates C b₀ ρ hρ hsub α hαhol hαnz r hrpos
    (fun j b hb => ((hnear b hb).2.2.1 j).le)
  let bN : N.domain := ⟨b₀.val, mem_ball_self hρ⟩
  have hNmem (b : N.domain) : b.val ∈ ball b₀.val ρ := b.property
  have hoN (i : Fin (2 * d - 2)) (m : ℕ) (b : N.domain) :
      N.criticalOrbit b i m = o i m b.val := by
    have hB : b.val ∈ B.ball := C.subset_ball (hsub (hNmem b))
    change RatdefsSpec.ratIterate (B.rat ⟨b.val, hB⟩) m (B.criticalPoint i b.val) =
      RatdefsSpec.ratIterate (family B base b.val) m (B.criticalPoint i b.val)
    exact congrArg (fun f => RatdefsSpec.ratIterate f m (B.criticalPoint i b.val))
      (family_eq B base hB).symm
  have hrec (b : N.domain) (i : ↥B.attracted) :
      ((N.phaseChart (J i)).chart (b.val, N.criticalOrbit b i.val (n i))).2 =
        α (J i).1 b.val * ℓ i b.val :=
    (congrArg (fun x => ((N.phaseChart (J i)).chart (b.val, x)).2) (hoN i.val (n i) b)).trans
      (scalePhase_apply _ isOpen_ball _ _ _ ((hnear b.val (hNmem b)).2.1 i).1)
  have hfixed (b : N.domain) (j : Fin B.cycleCount) :
      α (J (i₀ j)).1 b.val * ℓ (i₀ j) b.val = ℓ (i₀ j) b₀.val := by
    change α (B.assignedCycle (i₀ j)) b.val * ℓ (i₀ j) b.val = _
    rw [hi₀]
    exact div_mul_cancel₀ _ ((hnear b.val (hNmem b)).2.1 (i₀ j)).2.2
  have hrecord_normalized (b : N.domain) (j : Fin B.cycleCount) :
      ((N.phaseChart (J (i₀ j))).chart (b.val, N.criticalOrbit b (i₀ j).val (n (i₀ j)))).2 =
        ((N.phaseChart (J (i₀ j))).chart (bN.val, N.criticalOrbit bN (i₀ j).val (n (i₀ j)))).2 :=
    ((hrec b (i₀ j)).trans (hfixed b j)).trans
      ((hrec bN (i₀ j)).trans (hfixed bN j)).symm
  let R : BasinRecords B :=
    { toBasinCoordinates := N
      normalizationBase := bN
      normalization_generic := hg
      normalizationLabel := i₀
      normalizationLabel_cycle := hi₀
      entryTime := n
      entryTime_pos := hpos
      entryPhase := phase
      entry_mem := ?_
      before_entry := ?_
      unattracted_no_entry := unattracted_no_entry N
      record_nonzero := ?_
      record_normalized := hrecord_normalized }
  · refine ⟨R, rfl, rfl, ?_⟩
    intro j i m
    have hD : (N.phaseChart j).closedDisk b₀.val (r j.1) =
        (C.phaseChart j).closedDisk b₀.val (r j.1) := by
      apply congrArg (fun f : ℂ → S => f '' closedBall 0 (r j.1))
      funext w
      change ((C.phaseChart j).chart.symm (b₀.val, (α j.1 b₀.val)⁻¹ * w)).2 = _
      rw [hα₀, inv_one, one_mul]
    have hO : (N.phaseChart j).disk b₀.val (r j.1) =
        (C.phaseChart j).disk b₀.val (r j.1) := by
      apply congrArg (fun f : ℂ → S => f '' ball 0 (r j.1))
      funext w
      change ((C.phaseChart j).chart.symm (b₀.val, (α j.1 b₀.val)⁻¹ * w)).2 = _
      rw [hα₀, inv_one, one_mul]
    change N.criticalOrbit bN i m ∉ (N.phaseChart j).closedDisk b₀.val (r j.1) \
      (N.phaseChart j).disk b₀.val (r j.1)
    rw [hD, hO, hoN]
    exact hboundary j i m
  · intro b i
    refine (YeChenII.BasinPhaseChart.mem_disk_iff (N.phaseChart (J i))
      (N.contains_closedBall b (J i))).mpr ⟨?_, ?_⟩
    · change (b.val, N.criticalOrbit b i.val (n i)) ∈ (N.phaseChart (J i)).chart.source
      exact (hoN i.val (n i) b).symm ▸
        scalePhase_source _ isOpen_ball _ _ _ (hNmem b) ((hnear b.val (hNmem b)).2.1 i).1
    · change ((N.phaseChart (J i)).chart (b.val, N.criticalOrbit b i.val (n i))).2 ∈
        ball 0 (r (J i).1)
      exact (hrec b i).symm ▸ (hnear b.val (hNmem b)).2.2.2.1 i
  · intro b i m hm hn
    obtain ⟨j, w, hw, he⟩ := mem_iUnion.mp hn
    exact (hnear b.val b.property).2.2.2.2 i ⟨m, hm⟩ j w
      (ball_subset_closedBall hw) (he.trans (hoN i.val m b))
  · intro b i
    change ((N.phaseChart (J i)).chart (b.val, N.criticalOrbit b i.val (n i))).2 ≠ 0
    exact (hrec b i).trans_ne
      (mul_ne_zero (hαnz _ _ (hNmem b)) ((hnear b.val (hNmem b)).2.1 i).2.2)

end Records

open RecordsSpec in
theorem periodicMultiplier_ne_zero : periodicMultiplier_ne_zero_type := by
  intro d B b hg x p hp
  let f := B.rat b
  have hfix : RatdefsSpec.ratIterate f p x = x := hp.2.1
  have hreg : ∀ k < p, RatdefsSpec.ratIterate f k x ∉ DegreeDefsSpec.criticalSet univ f.val := by
    intro k _ hk
    apply Records.no_periodic_critical hg hk hp.1
    change f.val^[p] (f.val^[k] x) = f.val^[k] x
    rw [(Function.Commute.iterate_iterate (Function.Commute.refl f.val) p k).eq]
    exact congrArg (RatdefsSpec.ratIterate f k) hfix
  have h := Records.iterate_deriv_ne_zero B b hg p x hreg
  rw [hfix] at h
  exact h

open RecordsSpec in
theorem basinMultiplier_ne_zero : basinMultiplier_ne_zero_type := by
  intro d B b hg j
  exact periodicMultiplier_ne_zero B b hg _ _
    (B.cycle_exact_period b j ⟨0, B.period_pos j⟩)

open RecordsSpec in
theorem basinRecords_exist : basinRecords_exist_type := by
  intro d B b₀ hg
  obtain ⟨C, b, hb⟩ :=
    Records.exists_unnormalizedCoordinates B b₀ hg (basinMultiplier_ne_zero B b₀ hg)
  have hsub : (⟨b.val, C.subset_ball b.property⟩ : B.ball) = b₀ := Subtype.ext hb
  have hrat : C.rat b = B.rat b₀ := congrArg B.rat hsub
  have hg' : ClHyperSpec.Generic (C.rat b) := by rwa [hrat]
  obtain ⟨R, hc, hbase, hboundary⟩ := Records.normalizeCoordinates C b hg'
  refine ⟨R, hc.trans hb, hbase.trans hb, ?_,
    YeChenII.BasinCoordinates.mapsTo_trappingSet R.toBasinCoordinates,
    Records.basinData_holomorphic R, Records.basinData_card R, Records.basinData_empty R⟩
  simpa only [hb] using hboundary

end YeChenII
