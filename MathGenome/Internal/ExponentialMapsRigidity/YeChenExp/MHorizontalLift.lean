import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MHorizontalLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHorizontal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLiftLocal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
import Batteries.Tactic.OpenPrivate

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

open private horizontalLinear horizontalLinear_apply horizontal_det holomorphic_smooth
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLiftLocal

namespace YeChenExp.MHorizontalLift

local notation "Jac" => Specs.YeChenExp.Base.Jac
local notation "expMap" => Specs.YeChenExp.Exp.f
local notation "chartDepth" => Specs.YeChenExp.MHorizontal.HorizontalChart.B
local notation "chartValue" => Specs.YeChenExp.MHorizontal.HorizontalChart.w

abbrev StretchData := Specs.YeChenExp.MHorizontalLift.StretchData
abbrev endpoint := @Specs.YeChenExp.MHorizontalLift.endpoint
abbrev stretchJacobian := @Specs.YeChenExp.MHorizontalLift.stretchJacobian

private theorem neg_real_mem {c : Parameter} {x : ℂ} (a : HorizontalChart c x)
    {N : ℝ} (hS : ENNReal.ofReal (Real.log N) < a.S) {t : ℝ} (ht : t ∈ Icc 1 N) :
    -(t : ℂ) ∈ horizontalChartDomain a.S :=
  horizontalChartDomain_neg_mem a.S t ht.1
    ((ENNReal.ofReal_le_ofReal (Real.log_le_log (zero_lt_one.trans_le ht.1) ht.2)).trans_lt hS)

private theorem chart_deriv_product {c : Parameter} {x z : ℂ}
    (a : HorizontalChart c x) (hz : z ∈ horizontalChartDomain a.S) :
    deriv ((expMap c)^[a.k]) (a.P z) * deriv a.P z = ((chartDepth a) : ℂ) := by
  have hF := (hasDerivAt_iterate c a.k (a.P z)).differentiableAt.hasDerivAt
  have hP := (a.univalent.1.2 z hz).hasDerivAt
  have hlin : HasDerivAt
      (fun w : ℂ => (a.h : ℂ) + ((chartDepth a) : ℂ) * w + I * ((chartValue a).im : ℂ)) ((chartDepth a) : ℂ) z := by
    simpa using ((((hasDerivAt_id z).const_mul ((chartDepth a) : ℂ)).const_add (a.h : ℂ)).add_const
      (I * ((chartValue a).im : ℂ)))
  have he : (fun w : ℂ => (a.h : ℂ) + ((chartDepth a) : ℂ) * w + I * ((chartValue a).im : ℂ)) =ᶠ[𝓝 z]
      ((expMap c)^[a.k]) ∘ a.P :=
    Filter.mem_of_superset (a.univalent.1.1.mem_nhds hz) fun w hw => (a.lift_eq w hw).symm
  exact (hF.comp z hP).deriv.symm.trans (hlin.congr_of_eventuallyEq he.symm).deriv

private theorem iterate_deriv_ne {c : Parameter} (k : ℕ) (x : ℂ) :
    deriv ((expMap c)^[k]) x ≠ 0 :=
  (iterate_conformal c.property k).2 x (mem_univ x)

theorem depth_ne_zero : Specs.YeChenExp.MHorizontalLift.depth_ne_zero_type := by
  intro c x a
  have hm : (-1 : ℂ) ∈ horizontalChartDomain a.S := by
    simpa using horizontalChartDomain_neg_mem a.S 1 le_rfl (by simpa using a.radius_pos)
  intro hB
  have hrest : ∀ z ∈ horizontalChartDomain a.S, (expMap c)^[a.k] (a.P z) = (expMap c)^[a.k] (a.P (-1)) := by
    intro z hz
    rw [a.lift_eq z hz, a.lift_eq (-1) hm]
    change (a.h : ℂ) + ((chartDepth a) : ℂ) * z + I * ((chartValue a).im : ℂ) =
      (a.h : ℂ) + ((chartDepth a) : ℂ) * (-1) + I * ((chartValue a).im : ℂ)
    simp [hB]
  have hconst : (fun z => (expMap c)^[a.k] (a.P z)) =ᶠ[𝓝 (-1 : ℂ)]
      fun _ => (expMap c)^[a.k] (a.P (-1)) := Filter.mem_of_superset (a.univalent.1.1.mem_nhds hm) hrest
  have hP : ContinuousAt a.P (-1) := (a.univalent.1.2 _ hm).continuousAt
  let G := (expMap c)^[a.k]
  have hd : Differentiable ℂ G := fun z => (hasDerivAt_iterate c a.k z).differentiableAt
  have hGa : AnalyticAt ℂ G (a.P (-1)) := hd.analyticAt _
  let e := (hGa.hasStrictDerivAt.hasStrictFDerivAt_equiv
    (iterate_deriv_ne a.k (a.P (-1)))).toOpenPartialHomeomorph G
  have he : a.P (-1) ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hev : ∀ᶠ z in 𝓝 (-1 : ℂ), z = (-1 : ℂ) := by
    filter_upwards [hconst, hP.preimage_mem_nhds (e.open_source.mem_nhds he),
      a.univalent.1.1.mem_nhds hm] with z hz hs hd
    exact a.univalent.2 hd hm (e.injOn hs he hz)
  have hf : Filter.NeBot (𝓝[≠] (-1 : ℂ)) := inferInstance
  have hpunc : ∀ᶠ z in 𝓝[≠] (-1 : ℂ), z ≠ (-1 : ℂ) := self_mem_nhdsWithin
  obtain ⟨z, hzne, hz⟩ := (hpunc.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  exact hzne hz

/-- Local injectivity of the iterate propagates equality along either direction
of a segment, including at the endpoints. -/
private theorem lifts_agree {c : Parameter} {k : ℕ} {N : ℝ} {p q : Icc (1 : ℝ) N → ℂ}
    (hp : Continuous p) (hq : Continuous q) (hproj : ∀ t, (expMap c)^[k] (p t) = (expMap c)^[k] (q t))
    (s : Icc (1 : ℝ) N) (hs : p s = q s) (t : Icc (1 : ℝ) N) : p t = q t := by
  let : PreconnectedSpace (Icc (1 : ℝ) N) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hcl : IsClopen {t | p t = q t} := by
    refine ⟨isClosed_eq hp hq, isOpen_iff_mem_nhds.mpr ?_⟩
    intro u hu
    change p u = q u at hu
    let G := (expMap c)^[k]
    have hd : Differentiable ℂ G := fun z => (hasDerivAt_iterate c k z).differentiableAt
    let e := ((hd.analyticAt (p u)).hasStrictDerivAt.hasStrictFDerivAt_equiv
      (iterate_deriv_ne k (p u))).toOpenPartialHomeomorph G
    have he : p u ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
    filter_upwards [hp.continuousAt (x := u).preimage_mem_nhds (e.open_source.mem_nhds he),
      hq.continuousAt (x := u).preimage_mem_nhds (e.open_source.mem_nhds (hu ▸ he))] with v hv hv'
    exact e.injOn hv hv' (hproj v)
  exact show t ∈ {t | p t = q t} from (hcl.eq_univ ⟨s, hs⟩).symm ▸ mem_univ t

private theorem coord_stretch {c : Parameter} {x : ℂ} (a : HorizontalChart c x)
    (t : ℝ) {z : ℂ} (hz : z ∈ horizontalChartDomain a.S)
    (htz : horizontalLinear t z ∈ horizontalChartDomain a.S) :
    (expMap c)^[a.k] (a.P (horizontalLinear t z)) =
      horizontalStretch a.h t ((expMap c)^[a.k] (a.P z)) := by
  rw [a.lift_eq _ htz, a.lift_eq _ hz, horizontalLinear_apply]
  change (a.h : ℂ) + ((chartDepth a) : ℂ) * _ + I * ((chartValue a).im : ℂ) =
    horizontalStretch a.h t ((a.h : ℂ) + ((chartDepth a) : ℂ) * z + I * ((chartValue a).im : ℂ))
  apply Complex.ext
  · rw [(horizontalStretch_coordinates _ _ _).1]
    simp [Specs.YeChenExp.CLiftLocal.horizontalStretch, mul_re]
    ring
  · rw [(horizontalStretch_coordinates _ _ _).2]
    simp [Specs.YeChenExp.CLiftLocal.horizontalStretch, mul_re, mul_im]

private theorem linear_real (t r : ℝ) : horizontalLinear t (r : ℂ) = (t * r : ℝ) := by
  simp [horizontalLinear_apply, Specs.YeChenExp.CLiftLocal.horizontalStretch]

private theorem linear_neg_one (t : ℝ) : horizontalLinear t (-1 : ℂ) = -(t : ℂ) := by
  simpa using linear_real t (-1)

private theorem segment_projection {c : Parameter} {x : ℂ} (a : HorizontalChart c x)
    {N : ℝ} (hS : ENNReal.ofReal (Real.log N) < a.S) (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ Icc 1 N) :
    (expMap c)^[a.k] (a.P (-(t : ℂ))) = horizontalStretch a.h t ((expMap c)^[a.k] x) := by
  have hm := neg_real_mem a hS (left_mem_Icc.mpr hN)
  have hmt := neg_real_mem a hS ht
  rw [ofReal_one] at hm
  rw [← linear_neg_one t] at hmt ⊢
  rw [coord_stretch a t hm hmt, a.mark]

private theorem continuous_trace {c : Parameter} {x : ℂ} (a : HorizontalChart c x)
    {N : ℝ} {p : ℝ → ℂ} (hp : Continuous p)
    (hm : MapsTo p (Icc (1 : ℝ) N) (horizontalChartDomain a.S)) :
    Continuous (fun t : Icc (1 : ℝ) N => a.P (p t)) := by
  have hP : ContinuousOn a.P (horizontalChartDomain a.S) :=
    fun z hz => (a.univalent.1.2 z hz).continuousAt.continuousWithinAt
  exact continuousOn_iff_continuous_domRestrict.mp (hP.comp hp.continuousOn hm)

private theorem stretch_injective (h t : ℝ) (ht : t ≠ 0) :
    Injective (horizontalStretch h t) := by
  intro x y he
  apply Complex.ext
  · have hr := congrArg Complex.re he
    rw [(horizontalStretch_coordinates _ _ _).1, (horizontalStretch_coordinates _ _ _).1] at hr
    exact sub_left_inj.mp (mul_left_cancel₀ ht (add_left_cancel hr))
  · simpa only [(horizontalStretch_coordinates _ _ _).2] using congrArg Complex.im he

theorem recover_source : Specs.YeChenExp.MHorizontalLift.recover_source_type := by
  intro c N x y a b hN ha hb hk hh he
  let p (t : Icc (1 : ℝ) N) := a.P (-(t.val : ℂ))
  let q (t : Icc (1 : ℝ) N) := b.P (-(t.val : ℂ))
  have hx : (expMap c)^[a.k] x = (expMap c)^[a.k] y := by
    apply stretch_injective a.h N (ne_of_gt (zero_lt_one.trans hN))
    calc
      horizontalStretch a.h N ((expMap c)^[a.k] x) =
          (expMap c)^[a.k] (a.P (-(N : ℂ))) :=
        (segment_projection a ha hN.le (right_mem_Icc.mpr hN.le)).symm
      _ = (expMap c)^[b.k] (b.P (-(N : ℂ))) := by rw [hk, he]
      _ = horizontalStretch a.h N ((expMap c)^[a.k] y) := by
        rw [segment_projection b hb hN.le (right_mem_Icc.mpr hN.le), hk, hh]
  have hproj (t : Icc (1 : ℝ) N) : (expMap c)^[a.k] (p t) = (expMap c)^[a.k] (q t) := by
    dsimp [p, q]
    rw [segment_projection a ha hN.le t.property, hk,
      segment_projection b hb hN.le t.property, ← hh, ← hk, hx]
  have hp : Continuous p :=
    continuous_trace a continuous_ofReal.neg (fun _ ht => neg_real_mem a ha ht)
  have hq : Continuous q :=
    continuous_trace b continuous_ofReal.neg (fun _ ht => neg_real_mem b hb ht)
  have h := lifts_agree hp hq hproj ⟨N, right_mem_Icc.mpr hN.le⟩ he
    ⟨1, left_mem_Icc.mpr hN.le⟩
  simpa [p, q, a.mark, b.mark] using h


private theorem linear_injective {t : ℝ} (ht : t ≠ 0) :
    Injective (horizontalLinear t) := by
  intro z w he
  apply Complex.ext
  · have hh := congrArg Complex.re he
    simp [horizontalLinear_apply, Specs.YeChenExp.CLiftLocal.horizontalStretch, mul_re] at hh
    exact hh.resolve_right ht
  · simpa [horizontalLinear_apply, Specs.YeChenExp.CLiftLocal.horizontalStretch, mul_im]
      using congrArg Complex.im he

private theorem stretchDerivative (h t : ℝ) (w : ℂ) :
    HasFDerivAt (horizontalStretch h t) (horizontalLinear t) w := by
  have he : horizontalStretch h t = fun z => horizontalLinear t z + ((h - t * h : ℝ) : ℂ) := by
    funext z
    apply Complex.ext
    · rw [(horizontalStretch_coordinates _ _ _).1]
      simp [horizontalLinear_apply, Specs.YeChenExp.CLiftLocal.horizontalStretch, mul_re]
      ring
    · rw [(horizontalStretch_coordinates _ _ _).2]
      simp [horizontalLinear_apply, Specs.YeChenExp.CLiftLocal.horizontalStretch, mul_im]
  rw [he]
  exact (horizontalLinear t).hasFDerivAt.add_const _

private theorem jacobian_of_projection {c : Parameter} {N : ℝ} {y : ℂ}
    (b : HorizontalChart c y) (hN : 1 < N) (hb : ENNReal.ofReal (Real.log N) < b.S)
    {F : ℂ → ℂ} (hd : DifferentiableAt ℝ F y) (hF : F y = b.P (-(N : ℂ)))
    (he : ((expMap c)^[b.k]) ∘ F =ᶠ[𝓝 y] horizontalStretch b.h N ∘ ((expMap c)^[b.k])) :
    Jac F y = N * ‖deriv b.P (-(N : ℂ)) / deriv b.P (-1)‖ ^ 2 := by
  let G := (expMap c)^[b.k]
  have hhol : D12Complex.HolomorphicOn univ G := (iterate_conformal c.property b.k).1
  have hG (z : ℂ) := ((hhol.2 z (mem_univ z)).restrictScalars ℝ).hasFDerivAt
  have hleft := (hG (F y)).comp y hd.hasFDerivAt
  have hright := (stretchDerivative b.h N (G y)).comp y (hG y)
  have heq := hleft.fderiv.symm.trans (hright.congr_of_eventuallyEq he).fderiv
  have hdets := congrArg ContinuousLinearMap.det heq
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp] at hdets
  change (fderiv ℝ G (F y)).det * Jac F y =
    (horizontalLinear N).det * (fderiv ℝ G y).det at hdets
  rw [horizontal_det, D12Complex.ConformalArea.real_jacobian _ _ hhol _ (mem_univ (F y)),
    D12Complex.ConformalArea.real_jacobian _ _ hhol _ (mem_univ y), hF] at hdets
  have hm := neg_real_mem b hb (left_mem_Icc.mpr hN.le)
  rw [ofReal_one] at hm
  have hp := chart_deriv_product b (neg_real_mem b hb (right_mem_Icc.mpr hN.le))
  have hq := chart_deriv_product b hm
  rw [b.mark] at hq
  have hP : deriv b.P (-1) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hq
    exact (ofReal_ne_zero.mpr (depth_ne_zero b)) hq.symm
  have hGend : deriv G (b.P (-(N : ℂ))) ≠ 0 := iterate_deriv_ne b.k _
  have hratio : deriv b.P (-(N : ℂ)) / deriv b.P (-1) =
      deriv G y / deriv G (b.P (-(N : ℂ))) := by
    apply (div_eq_div_iff hP hGend).2
    calc
      deriv b.P (-(N : ℂ)) * deriv G (b.P (-(N : ℂ))) = ((chartDepth b) : ℂ) :=
        (mul_comm _ _).trans hp
      _ = deriv G y * deriv b.P (-1) := hq.symm
  rw [hratio, norm_div, div_pow, ← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hGend))).2
  exact (mul_comm _ _).trans hdets

private theorem local_representative {c : Parameter} {N : ℝ} {x : ℂ}
    (a : HorizontalChart c x) (hN : 1 < N) (ha : ENNReal.ofReal (Real.log N) < a.S) :
    ∃ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ InjOn F U ∧
      ∀ {y : ℂ} (b : HorizontalChart c y), y ∈ U → ENNReal.ofReal (Real.log N) < b.S →
        b.k = a.k → b.h = a.h → F y = b.P (-(N : ℂ)) ∧
          Jac F y = N * ‖deriv b.P (-(N : ℂ)) / deriv b.P (-1)‖ ^ 2 := by
  let D := horizontalChartDomain a.S
  have ho : IsOpen D := a.univalent.1.1
  have hcont : Continuous (fun p : ℂ × ℝ => horizontalLinear p.2 p.1) := by
    simp only [horizontalLinear_apply, Specs.YeChenExp.CLiftLocal.horizontalStretch]
    fun_prop
  have hprod : ({(-1 : ℂ)} : Set ℂ) ×ˢ Icc (1 : ℝ) N ⊆
      (fun p : ℂ × ℝ => horizontalLinear p.2 p.1) ⁻¹' D := by
    intro p hp
    have hp1 : p.1 = -1 := hp.1
    change horizontalLinear p.2 p.1 ∈ D
    rw [hp1, linear_neg_one]
    exact neg_real_mem a ha hp.2
  obtain ⟨W, T, hW, _, hW1, hT, hWT⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (ho.preimage hcont) hprod
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW (-1) (hW1 (mem_singleton _))
  let V := Metric.ball (-1 : ℂ) r
  have hv : IsOpen V := Metric.isOpen_ball
  have hv1 : (-1 : ℂ) ∈ V := Metric.mem_ball_self hr
  have hseg {z : ℂ} (hz : z ∈ V) {t : ℝ} (ht : t ∈ Icc 1 N) :
      horizontalLinear t z ∈ D := @hWT (z, t) ⟨hsub hz, hT ht⟩
  have hone (z : ℂ) : horizontalLinear 1 z = z := by
    apply Complex.ext <;>
      simp [horizontalLinear_apply, Specs.YeChenExp.CLiftLocal.horizontalStretch, mul_re, mul_im]
  have hV : V ⊆ D := fun z hz => hone z ▸ hseg hz (left_mem_Icc.mpr hN.le)
  have hstretch : MapsTo (horizontalLinear N) V D :=
    fun _ hz => hseg hz (right_mem_Icc.mpr hN.le)
  have hdV : D12Complex.IsDomain V :=
    (D12Complex.isDomain_iff _).mpr ⟨hv, Metric.isConnected_ball hr⟩
  obtain ⟨K, hpair, _⟩ :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse V a.P hdV
      ⟨hv, fun z hz => a.univalent.1.2 z (hV hz)⟩ (a.univalent.2.mono hV)
  let U := a.P '' V
  let F := a.P ∘ horizontalLinear N ∘ K
  obtain ⟨_, hkhol, _, hkmap, hkleft, hkright⟩ := hpair
  have hsm : ContDiffOn ℝ ∞ F U :=
    (holomorphic_smooth a.univalent.1).comp
      ((horizontalLinear N).contDiff.contDiffOn.comp (holomorphic_smooth hkhol) hkmap)
      (hstretch.comp hkmap)
  refine ⟨U, F, hkhol.1, ⟨-1, hv1, a.mark⟩, hsm, ?_, ?_⟩
  · exact (a.univalent.2.comp (linear_injective (ne_of_gt (zero_lt_one.trans hN))).injOn
      hstretch).comp hkright.injOn hkmap
  · intro y b hy hb hk hh
    have hproj (w : ℂ) (hw : w ∈ U) (t : ℝ) (ht : t ∈ Icc 1 N) :
        (expMap c)^[a.k] (a.P (horizontalLinear t (K w))) = horizontalStretch a.h t ((expMap c)^[a.k] w) := by
      rw [coord_stretch a t (hV (hkmap hw)) (hseg (hkmap hw) ht), hkright hw]
    let p (t : Icc (1 : ℝ) N) := a.P (horizontalLinear t.val (K y))
    let q (t : Icc (1 : ℝ) N) := b.P (-(t.val : ℂ))
    have hp : Continuous p :=
      continuous_trace a (hcont.comp (continuous_const.prodMk continuous_id))
        (fun _ ht => hseg (hkmap hy) ht)
    have hq : Continuous q :=
      continuous_trace b continuous_ofReal.neg (fun _ ht => neg_real_mem b hb ht)
    have ht (t : Icc (1 : ℝ) N) : (expMap c)^[a.k] (p t) = (expMap c)^[a.k] (q t) := by
      dsimp [p, q]
      rw [hproj y hy _ t.property, ← hk, ← hh, segment_projection b hb hN.le t.property]
    have hstart : p ⟨1, left_mem_Icc.mpr hN.le⟩ = q ⟨1, left_mem_Icc.mpr hN.le⟩ := by
      simpa only [p, q, hone, ofReal_one, b.mark] using hkright hy
    have hend : F y = b.P (-(N : ℂ)) :=
      lifts_agree hp hq ht _ hstart ⟨N, right_mem_Icc.mpr hN.le⟩
    refine ⟨hend, jacobian_of_projection b hN hb
      ((hsm.differentiableOn (by simp) y hy).differentiableAt (hkhol.1.mem_nhds hy)) hend ?_⟩
    filter_upwards [hkhol.1.mem_nhds hy] with w hw
    simpa only [F, comp_apply, hk, hh] using hproj w hw N (right_mem_Icc.mpr hN.le)


theorem measurable_partition : Specs.YeChenExp.MHorizontalLift.measurable_partition_type := by
  intro c N d
  classical
  by_cases hA : d.A.Nonempty
  swap
  · have hAe : d.A = ∅ := not_nonempty_iff_eq_empty.mp hA
    refine ⟨fun _ => ∅, fun _ => ∅, fun _ => id, ?_, ?_, ?_⟩
    · simp [hAe]
    · simp [Pairwise, onFun]
    · simp
  let label (x : d.A) := ((d.chart x).k, (d.chart x).h)
  let fibre (l : ℕ × ℝ) := {w : ℂ | ∃ hw : w ∈ d.A, label ⟨w, hw⟩ = l}
  let L := range label
  let : Countable L := d.countable_labels.to_subtype
  let : Nonempty L := ⟨⟨label ⟨hA.some, hA.some_mem⟩, mem_range_self _⟩⟩
  choose U F ho hx hsm hinj hagree using
    fun x : d.A => local_representative (d.chart x) d.one_lt (d.radius x)
  let I (l : L) := {x : d.A // label x = l.val}
  have hcover (l : L) : ∃ sel : ℕ → I l, fibre l.val ⊆ ⋃ n, U (sel n).val := by
    have : Nonempty (I l) := by
      obtain ⟨x, hx⟩ := l.property
      exact ⟨⟨x, hx⟩⟩
    apply (HereditarilyLindelofSpace.isLindelof (fibre l.val)).indexed_countable_subcover
      (fun x : I l => U x.val) (fun x => ho x.val)
    rintro w ⟨hw, hl⟩
    exact mem_iUnion.mpr ⟨⟨⟨w, hw⟩, hl⟩, hx ⟨w, hw⟩⟩
  choose sel hsel using hcover
  obtain ⟨e, he⟩ := exists_surjective_nat (L × ℕ)
  let center (n : ℕ) : d.A := (sel (e n).1 (e n).2).val
  let t (n : ℕ) := fibre (e n).1.val ∩ U (center n)
  have htm (n : ℕ) : NullMeasurableSet (t n) planeArea :=
    (d.measurable_fiber (e n).1.val).inter ((ho (center n)).measurableSet.nullMeasurableSet)
  have hAunion : d.A = ⋃ n, t n := by
    ext w
    constructor
    · intro hw
      let l : L := ⟨label ⟨w, hw⟩, mem_range_self _⟩
      have hm : w ∈ fibre l.val := ⟨hw, rfl⟩
      obtain ⟨m, hm'⟩ := mem_iUnion.mp (hsel l hm)
      obtain ⟨n, hn⟩ := he (l, m)
      refine mem_iUnion.mpr ⟨n, ?_⟩
      change w ∈ fibre (e n).1.val ∩ U (sel (e n).1 (e n).2).val
      rw [hn]
      exact ⟨hm, hm'⟩
    · intro hw
      obtain ⟨n, hn⟩ := mem_iUnion.mp hw
      exact hn.1.choose
  refine ⟨disjointed t, U ∘ center, F ∘ center, hAunion.trans iUnion_disjointed.symm,
    disjoint_disjointed t, ?_⟩
  intro n
  refine ⟨NullMeasurableSet.disjointed htm n, ho _, fun y hy => ((disjointed_le t n) hy).2,
    hsm _, hinj _, ?_⟩
  have hEq (y : ℂ) (hy : y ∈ disjointed t n) :
      endpoint d y = F (center n) y ∧ stretchJacobian d y = Jac (F (center n)) y := by
    obtain ⟨⟨hyA, hlabel⟩, hyU⟩ := (show y ∈ t n from disjointed_le t n hy)
    let z : d.A := ⟨y, hyA⟩
    have hsame : label z = label (center n) := hlabel.trans (sel (e n).1 (e n).2).property.symm
    have hmatch := hagree (center n) (d.chart z) hyU (d.radius z)
      (congrArg Prod.fst hsame) (congrArg Prod.snd hsame)
    change Specs.YeChenExp.MHorizontalLift.endpoint d y = F (center n) y ∧
      Specs.YeChenExp.MHorizontalLift.stretchJacobian d y = Jac (F (center n)) y
    rw [Specs.YeChenExp.MHorizontalLift.endpoint, Specs.YeChenExp.MHorizontalLift.stretchJacobian,
      dite_eq_left hyA, dite_eq_left hyA]
    exact ⟨hmatch.1.symm, hmatch.2.symm⟩
  exact ⟨fun y hy => (hEq y hy).1, fun y hy => (hEq y hy).2⟩

/-- The partition yields a.e. measurability even for arbitrarily chosen
charts at the individual marks. Both functions are extended by zero. -/
theorem aemeasurable_stretch {c : Parameter} {N : ℝ} (d : StretchData c N) :
    AEMeasurable (endpoint d) planeArea ∧ AEMeasurable (stretchJacobian d) planeArea := by
  classical
  obtain ⟨s, U, F, hAs, _, hs⟩ := measurable_partition d
  have hpart (i : ℕ) :
      AEMeasurable (endpoint d) (planeArea.restrict (s i)) ∧
      AEMeasurable (stretchJacobian d) (planeArea.restrict (s i)) := by
    obtain ⟨hm, ho, hsub, hsm, _, hF, hJ⟩ := hs i
    have hJcont : ContinuousOn (Jac (F i)) (U i) :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        (hsm.continuousOn_fderiv_of_isOpen ho (by simp))
    refine ⟨((hsm.continuousOn.mono hsub).aemeasurable₀ hm).congr ?_,
      ((hJcont.mono hsub).aemeasurable₀ hm).congr ?_⟩
    · filter_upwards [ae_restrict_mem₀ hm] with x hx
      exact (hF hx).symm
    · filter_upwards [ae_restrict_mem₀ hm] with x hx
      exact (hJ hx).symm
  have he : AEMeasurable (endpoint d) (planeArea.restrict d.A) :=
    hAs.symm ▸ AEMeasurable.iUnion (fun i => (hpart i).1)
  have hj : AEMeasurable (stretchJacobian d) (planeArea.restrict d.A) :=
    hAs.symm ▸ AEMeasurable.iUnion (fun i => (hpart i).2)
  refine ⟨((aemeasurable_indicator_iff₀ d.measurable_A).2 he).congr (Eventually.of_forall ?_),
    ((aemeasurable_indicator_iff₀ d.measurable_A).2 hj).congr (Eventually.of_forall ?_)⟩
  · intro x
    by_cases h : x ∈ d.A
    · exact indicator_of_mem h _
    · change d.A.indicator (endpoint d) x = Specs.YeChenExp.MHorizontalLift.endpoint d x
      rw [indicator_of_notMem h, Specs.YeChenExp.MHorizontalLift.endpoint, dite_eq_right h]
  · intro x
    by_cases h : x ∈ d.A
    · exact indicator_of_mem h _
    · change d.A.indicator (stretchJacobian d) x =
        Specs.YeChenExp.MHorizontalLift.stretchJacobian d x
      rw [indicator_of_notMem h, Specs.YeChenExp.MHorizontalLift.stretchJacobian, dite_eq_right h]

theorem area_bound : Specs.YeChenExp.MHorizontalLift.area_bound_type := by
  intro c N d D K hD hK
  obtain ⟨s, U, F, hAs, hdisj, hs⟩ := measurable_partition d
  let w := D.indicator (fun _ : ℂ => (1 : ℝ≥0∞))
  let t (i : ℕ) := s i ∩ endpoint d ⁻¹' D
  have himage (i : ℕ) : endpoint d '' s i = F i '' s i := (hs i).2.2.2.2.2.1.image_eq
  have himageD (i : ℕ) : endpoint d '' t i = (F i '' s i) ∩ D := by
    rw [← himage i]
    exact image_inter_preimage _ _ _
  have hj (i : ℕ) (x : ℂ) (hx : x ∈ s i) : 0 ≤ Jac (F i) x := by
    rw [← (hs i).2.2.2.2.2.2 hx]
    have hxA : x ∈ d.A := hAs.symm ▸ mem_iUnion.mpr ⟨i, hx⟩
    rw [Specs.YeChenExp.MHorizontalLift.stretchJacobian, dite_eq_left hxA]
    exact mul_nonneg (zero_lt_one.trans d.one_lt).le (sq_nonneg _)
  have hdiff (i : ℕ) : DifferentiableOn ℝ (F i) (U i) :=
    (hs i).2.2.2.1.differentiableOn (by simp)
  have hsub (i : ℕ) :
      NullMeasurableSet (F i '' s i) planeArea ∧
      (∫⁻ y in F i '' s i, w y ∂planeArea) =
        ∫⁻ x in s i, ENNReal.ofReal |Jac (F i) x| * w (F i x) ∂planeArea := by
    have hsi := hs i
    obtain ⟨hm, ho, hsu, _, hi, _, _⟩ := hsi
    exact ⟨(area_substitution (s i) (F i) (fderiv ℝ (F i)) hm
      (fun x hx => ((hdiff i x (hsu hx)).differentiableAt (ho.mem_nhds (hsu hx))).hasFDerivAt
        |>.hasFDerivWithinAt) (hi.mono hsu)).1,
      plane_change (U i) (s i) (F i) (hdiff i) ho hsu hm (hi.mono hsu) w⟩
  have hslice (i : ℕ) :
      (∫⁻ x in s i, ENNReal.ofReal (stretchJacobian d x) * w (endpoint d x) ∂planeArea) =
        ∫⁻ y in endpoint d '' t i, (1 : ℝ≥0∞) ∂planeArea := by
    calc
      _ = ∫⁻ x in s i, ENNReal.ofReal |Jac (F i) x| * w (F i x) ∂planeArea := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem₀ (hs i).1] with x hx
        change ENNReal.ofReal (Specs.YeChenExp.MHorizontalLift.stretchJacobian d x) *
          w (Specs.YeChenExp.MHorizontalLift.endpoint d x) = _
        rw [abs_of_nonneg (hj i x hx), (hs i).2.2.2.2.2.1 hx, (hs i).2.2.2.2.2.2 hx]
      _ = ∫⁻ y in F i '' s i, w y ∂planeArea := (hsub i).2.symm
      _ = _ := by
        rw [himageD, inter_comm, ← Measure.restrict_restrict hD]
        exact lintegral_indicator hD _
  have hbound := weighted_partition_bound t (endpoint d) D K (fun _ => 1)
    (fun i j hij => (hdisj hij).mono inter_subset_left inter_subset_left)
    (fun i => by rw [himageD]; exact (hsub i).1.inter hD.nullMeasurableSet)
    hD.nullMeasurableSet
    (by rintro y ⟨x, hx, rfl⟩; obtain ⟨i, hi⟩ := mem_iUnion.mp hx; exact hi.2)
    measurable_const
    (by
      intro y
      by_cases hy : y ∈ D
      · refine (encard_le_encard ?_).trans (hK y hy)
        rintro x ⟨hx, hxy⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact ⟨hAs.symm ▸ mem_iUnion.mpr ⟨i, hi.1⟩, hxy⟩
      · have hempty : {x ∈ ⋃ i, t i | endpoint d x = y} = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          rintro x ⟨hx, rfl⟩
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact hy hi.2
        rw [hempty, encard_empty]
        exact zero_le)
  change (∫⁻ x in d.A, ENNReal.ofReal (stretchJacobian d x) * w (endpoint d x) ∂planeArea) ≤ _
  rw [hAs, lintegral_iUnion₀ (fun i => (hs i).1) hdisj.aedisjoint]
  simpa only [hslice, lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
    one_mul] using hbound

end YeChenExp.MHorizontalLift
