import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLiftLocal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLiftDef
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ConformalArea
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section

open Complex Filter Function Set
open scoped Topology ContDiff
open Specs.YeChenExp.CLiftLocal

namespace YeChenExp.CLiftData

private lemma chart_mem {M : ℝ} {U : Set ℂ} {G : ℂ → ℂ} {x : ℂ}
    (c : CLiftChart M U G x) {t : ℝ} (ht : t ∈ Icc 1 M) : (t : ℂ) ∈ c.domain :=
  c.segment_subset ⟨t, ht, rfl⟩

private lemma chart_regular {M : ℝ} {U : Set ℂ} {G : ℂ → ℂ} {x : ℂ}
    (hG : D12Complex.HolomorphicOn U G) (c : CLiftChart M U G x)
    {z : ℂ} (hz : z ∈ c.domain) :
    deriv G (c.J z) ≠ 0 ∧ deriv c.J z ≠ 0 := by
  have hcomp := ((hG.2 _ (c.mapsTo hz)).hasDerivAt.comp z
    (c.univalent.1.2 z hz).hasDerivAt)
  have hexp : HasDerivAt (fun w : ℂ => exp (I * (c.θ : ℂ) - (c.δ : ℂ) * w))
      (exp (I * (c.θ : ℂ) - (c.δ : ℂ) * z) * (-(c.δ : ℂ))) z := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id z).const_mul (c.δ : ℂ)).const_sub (I * (c.θ : ℂ))).cexp
  have heq : (fun w : ℂ => exp (I * (c.θ : ℂ) - (c.δ : ℂ) * w)) =ᶠ[𝓝 z] G ∘ c.J :=
    Filter.mem_of_superset (c.univalent.1.1.mem_nhds hz) fun w hw => (c.lift_eq w hw).symm
  have hprod : deriv G (c.J z) * deriv c.J z ≠ 0 := by
    rw [← hcomp.deriv, (hexp.congr_of_eventuallyEq heq.symm).deriv]
    exact mul_ne_zero (exp_ne_zero _) (neg_ne_zero.mpr (ofReal_ne_zero.mpr c.δ_pos.ne'))
  exact ⟨fun h => hprod (by simp [h]), fun h => hprod (by simp [h])⟩

private lemma chart_projection {M : ℝ} {U : Set ℂ} {G : ℂ → ℂ} {x : ℂ}
    (hM : 1 ≤ M) (c : CLiftChart M U G x) {t : ℝ} (ht : t ∈ Icc 1 M) :
    G (c.J (t : ℂ)) = radialStretch t (G x) := by
  have h₁ := c.lift_eq 1 (chart_mem c (left_mem_Icc.mpr hM))
  rw [c.at_one, mul_one] at h₁
  rw [c.lift_eq _ (chart_mem c ht), h₁, radialStretch, norm_exp]
  have hr : (I * (c.θ : ℂ) - (c.δ : ℂ)).re = -c.δ := by simp [mul_re]
  rw [hr, ← Real.exp_mul, ofReal_exp, ← exp_add]
  congr 1
  push_cast
  ring

theorem radialStretch_inverse : radialStretch_inverse_type := by
  intro M hM z hz
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hn : ‖radialStretch M z‖ = ‖z‖ ^ M := by
    rw [radialStretch, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
      mul_comm ‖z‖, ← Real.rpow_add_one hp.ne', sub_add_cancel]
  rw [radialStretch, hn, radialStretch, mul_assoc, ← ofReal_mul, ← Real.rpow_mul hp.le,
    ← Real.rpow_add hp]
  have he : M - 1 + M * (M⁻¹ - 1) = 0 := by
    field_simp
    ring
  rw [he, Real.rpow_zero, ofReal_one, mul_one]

private lemma regular_lifts_eq {M : ℝ} {U : Set ℂ} {G : ℂ → ℂ} {x y : ℂ}
    (hG : D12Complex.HolomorphicOn U G) (c : CLiftChart M U G x)
    (c' : CLiftChart M U G y)
    (htrace : ∀ t ∈ Icc (1 : ℝ) M, G (c.J (t : ℂ)) = G (c'.J (t : ℂ)))
    {s : ℝ} (hs : s ∈ Icc 1 M) (he : c.J (s : ℂ) = c'.J (s : ℂ)) :
    ∀ t ∈ Icc (1 : ℝ) M, c.J (t : ℂ) = c'.J (t : ℂ) := by
  let T := Icc (1 : ℝ) M
  let p (t : T) := c.J ((t : ℝ) : ℂ)
  let q (t : T) := c'.J ((t : ℝ) : ℂ)
  have hcontinuous (z : ℂ) (a : CLiftChart M U G z) :
      Continuous (fun t : T => a.J ((t : ℝ) : ℂ)) := by
    have hJ : ContinuousOn a.J a.domain :=
      fun w hw => (a.univalent.1.2 w hw).continuousAt.continuousWithinAt
    exact continuousOn_iff_continuous_domRestrict.mp
      (hJ.comp continuous_ofReal.continuousOn (fun t ht => chart_mem a ht))
  have hp : Continuous p := hcontinuous x c
  have hq : Continuous q := hcontinuous y c'
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hc : IsClopen {t | p t = q t} := by
    refine ⟨isClosed_eq hp hq, isOpen_iff_mem_nhds.mpr ?_⟩
    intro t ht
    change p t = q t at ht
    have hd : DifferentiableOn ℂ G U := fun z hz => (hG.2 z hz).differentiableWithinAt
    have hg : AnalyticAt ℂ G (p t) :=
      hd.analyticOnNhd hG.1 _ (c.mapsTo (chart_mem c t.property))
    let e := (hg.hasStrictDerivAt.hasStrictFDerivAt_equiv
      (chart_regular hG c (chart_mem c t.property)).1).toOpenPartialHomeomorph G
    have hmem : p t ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
    have hp' := hp.continuousAt (x := t).preimage_mem_nhds (e.open_source.mem_nhds hmem)
    have hq' := hq.continuousAt (x := t).preimage_mem_nhds
      (e.open_source.mem_nhds (ht ▸ hmem))
    filter_upwards [hp', hq'] with a ha hb
    exact e.injOn ha hb (htrace a a.property)
  have hu := hc.eq_univ ⟨⟨s, hs⟩, he⟩
  intro t ht
  have : (⟨t, ht⟩ : T) ∈ {a | p a = q a} := hu ▸ mem_univ _
  exact this

theorem chart_endpoint_unique : chart_endpoint_unique_type := by
  intro M U G x hM hG c c'
  apply regular_lifts_eq hG c c' _ (left_mem_Icc.mpr hM.le) _ M (right_mem_Icc.mpr hM.le)
  · intro t ht
    rw [chart_projection hM.le c ht, chart_projection hM.le c' ht]
  · simp only [ofReal_one, c.at_one, c'.at_one]

private def relabelChart {M : ℝ} {L : Type*} {x : ℂ} {l l' : L}
    (U : L → Set ℂ) (G : L → ℂ → ℂ) (h : l = l')
    (c : CLiftChart M (U l) (G l) x) : CLiftChart M (U l') (G l') x where
  θ := c.θ
  δ := c.δ
  δ_pos := c.δ_pos
  domain := c.domain
  J := c.J
  segment_subset := c.segment_subset
  univalent := c.univalent
  mapsTo := h ▸ c.mapsTo
  at_one := c.at_one
  lift_eq := h ▸ c.lift_eq

theorem endpoint_recovery : endpoint_recovery_type := by
  intro M L _ d x y hl he
  let c := d.chart x
  let c' : CLiftChart M (d.U (d.label x)) (d.G (d.label x)) (y : ℂ) :=
    relabelChart d.U d.G hl.symm (d.chart y)
  have hend : c.J (M : ℂ) = c'.J (M : ℂ) := by
    change c.J (M : ℂ) = (d.chart y).J (M : ℂ) at he
    exact he
  let G := d.G (d.label x)
  have hright : M ∈ Icc (1 : ℝ) M := right_mem_Icc.mpr d.one_lt.le
  have hleft : (1 : ℝ) ∈ Icc 1 M := left_mem_Icc.mpr d.one_lt.le
  have hr : radialStretch M (G x) = radialStretch M (G y) := by
    rw [← chart_projection d.one_lt.le c hright, ← chart_projection d.one_lt.le c' hright, hend]
  have hn (z : ℂ) (a : CLiftChart M (d.U (d.label x)) G z) : G z ≠ 0 := by
    have hh := a.lift_eq 1 (chart_mem a hleft)
    rw [a.at_one] at hh
    exact hh ▸ exp_ne_zero _
  have hstart : G x = G y := by
    have hh := congrArg (radialStretch M⁻¹) hr
    rw [radialStretch_inverse (zero_lt_one.trans d.one_lt) _ (hn x c),
      radialStretch_inverse (zero_lt_one.trans d.one_lt) _ (hn y c')] at hh
    exact hh
  have ht : ∀ t ∈ Icc (1 : ℝ) M, G (c.J (t : ℂ)) = G (c'.J (t : ℂ)) := by
    intro t ht
    exact (chart_projection d.one_lt.le c ht).trans
      ((congrArg (radialStretch t) hstart).trans (chart_projection d.one_lt.le c' ht).symm)
  apply Subtype.ext
  simpa only [ofReal_one, c.at_one, c'.at_one] using
    regular_lifts_eq (d.holomorphic (d.label x)) c c' ht hright hend 1 hleft

theorem endpoint_radial : endpoint_radial_type := by
  intro M L _ d x
  exact chart_projection d.one_lt.le (d.chart x) (right_mem_Icc.mpr d.one_lt.le)

theorem endpoint_cubic : endpoint_cubic_type := by
  intro L _ d x
  rw [endpoint_radial d x, radialStretch, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num,
    Real.rpow_natCast]

private def recenterCoord (z w : ℂ) : ℂ :=
  (z.re : ℂ) * w + I * (z.im : ℂ)

private lemma recenterCoord_one (z : ℂ) : recenterCoord z 1 = z := by
  simp [recenterCoord, mul_comm I]

private lemma recenterCoord_smooth (z : ℂ) : Differentiable ℂ (recenterCoord z) :=
  (differentiable_id.const_mul _).add (differentiable_const _)

private def recenteredChart {M : ℝ} {U : Set ℂ} {G : ℂ → ℂ} {x : ℂ}
    (c : CLiftChart M U G x) (z : ℂ) (hz : 0 < z.re)
    (hs : ∀ t ∈ Icc (1 : ℝ) M, recenterCoord z (t : ℂ) ∈ c.domain) :
    CLiftChart M U G (c.J z) where
  θ := c.θ - c.δ * z.im
  δ := c.δ * z.re
  δ_pos := mul_pos c.δ_pos hz
  J := c.J ∘ recenterCoord z
  domain := recenterCoord z ⁻¹' c.domain
  segment_subset := by rintro _ ⟨t, ht, rfl⟩; exact hs t ht
  univalent := by
    refine ⟨⟨c.univalent.1.1.preimage (recenterCoord_smooth z).continuous, ?_⟩, ?_⟩
    · exact fun w hw => (c.univalent.1.2 _ hw).comp w (recenterCoord_smooth z w)
    · intro a ha b hb he
      have hh := c.univalent.2 ha hb he
      exact (mul_left_cancel₀ (ofReal_ne_zero.mpr hz.ne') (add_right_cancel hh))
  mapsTo := fun _ hw => c.mapsTo hw
  at_one := congrArg c.J (recenterCoord_one z)
  lift_eq := by
    intro w hw
    rw [comp_apply, c.lift_eq _ hw]
    congr 1
    unfold recenterCoord
    push_cast
    ring

private lemma recenterCoord_real (z : ℂ) (t : ℝ) :
    recenterCoord z (t : ℂ) = horizontalStretch t z := by
  simp [recenterCoord, horizontalStretch, ofReal_mul, mul_comm (z.re : ℂ)]

theorem conjugates_compatible : conjugates_compatible_type := by
  intro M U G x y hM hG c c' z w hz hw hseg hseg' he
  let a := recenteredChart c z hz (fun t ht => recenterCoord_real z t ▸ hseg t ht)
  let b := recenteredChart c' w hw (fun t ht => recenterCoord_real w t ▸ hseg' t ht)
  have rebase (u v : ℂ) (h : u = v) (k : CLiftChart M U G u) :
      (h ▸ k : CLiftChart M U G v).J = k.J := by
    subst v
    rfl
  have hh := chart_endpoint_unique hM hG (he ▸ a : CLiftChart M U G (c'.J w)) b
  rw [rebase _ _ he] at hh
  change c.J (recenterCoord z (M : ℂ)) = c'.J (recenterCoord w (M : ℂ)) at hh
  simpa only [recenterCoord_real] using hh

private def horizontalLinear (M : ℝ) : ℂ →L[ℝ] ℂ :=
  (ofRealCLM.comp (M • reCLM)) + (imCLM.smulRight I)

private lemma horizontalLinear_apply (M : ℝ) (z : ℂ) :
    horizontalLinear M z = horizontalStretch M z := by
  simp [horizontalLinear, horizontalStretch, mul_comm I]

private lemma horizontal_det (M : ℝ) : (horizontalLinear M).det = M := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, horizontalLinear_apply, horizontalStretch,
    Complex.coe_basisOneI_repr, Complex.coe_basisOneI, Matrix.cons_val_zero,
    Matrix.cons_val_one]

private lemma holomorphic_smooth {U : Set ℂ} {f : ℂ → ℂ}
    (h : D12Complex.HolomorphicOn U f) : ContDiffOn ℝ ∞ f U := by
  have hd : DifferentiableOn ℂ f U := fun z hz => (h.2 z hz).differentiableWithinAt
  exact fun x hx =>
    (((hd.analyticOnNhd h.1 x hx).contDiffAt (n := ∞)).restrict_scalars
      (𝕜 := ℝ)).contDiffWithinAt

theorem local_stretch : local_stretch_type := by
  intro M L _ d x c
  let D := {p : ℂ × ℝ | recenterCoord p.1 (p.2 : ℂ) ∈ c.domain}
  have hD : IsOpen D := by
    apply c.univalent.1.1.preimage
    unfold recenterCoord
    fun_prop
  have hprod : ({(1 : ℂ)} : Set ℂ) ×ˢ Icc (1 : ℝ) M ⊆ D := by
    intro p hp
    have h1 : p.1 = 1 := hp.1
    have he : recenterCoord p.1 (p.2 : ℂ) = (p.2 : ℂ) := by simp [h1, recenterCoord]
    change recenterCoord p.1 (p.2 : ℂ) ∈ c.domain
    rw [he]
    exact chart_mem c hp.2
  obtain ⟨W, T, hW, _, hW1, hT, hWT⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hD hprod
  have hW1' : (1 : ℂ) ∈ W := hW1 (mem_singleton 1)
  have hpos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (hW.inter hpos) 1 ⟨hW1', by simp⟩
  let V := Metric.ball (1 : ℂ) r
  have hVo : IsOpen V := Metric.isOpen_ball
  have hV1 : (1 : ℂ) ∈ V := Metric.mem_ball_self hr
  have hseg (z : ℂ) (hz : z ∈ V) (t : ℝ) (ht : t ∈ Icc 1 M) :
      recenterCoord z (t : ℂ) ∈ c.domain := @hWT (z, t) ⟨(hrsub hz).1, hT ht⟩
  have hVsub : V ⊆ c.domain := by
    intro z hz
    simpa only [ofReal_one, recenterCoord_one] using hseg z hz 1 (left_mem_Icc.mpr d.one_lt.le)
  have hVstretch : MapsTo (horizontalStretch M) V c.domain := by
    intro z hz
    rw [← recenterCoord_real]
    exact hseg z hz M (right_mem_Icc.mpr d.one_lt.le)
  have hdV : D12Complex.IsDomain V :=
    (D12Complex.isDomain_iff _).mpr ⟨hVo, Metric.isConnected_ball hr⟩
  obtain ⟨K, hpair, hK⟩ :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse V c.J hdV
      ⟨hVo, fun z hz => c.univalent.1.2 z (hVsub hz)⟩ (c.univalent.2.mono hVsub)
  have ⟨_, hKhol, _, hKmap, hKleft, _⟩ := hpair
  have hxer : (x : ℂ) ∈ c.J '' V := ⟨1, hV1, c.at_one⟩
  have hKx : K x = 1 := by rw [← c.at_one]; exact hKleft hV1
  have hstretch1 : horizontalLinear M 1 = (M : ℂ) := by
    simp [horizontalLinear_apply, horizontalStretch]
  refine ⟨V, K, hVo, hV1, hVsub, ?_, hpair, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨(hrsub hz).2, fun t ht => recenterCoord_real z t ▸ hseg z hz t ht⟩
  · simp only [← horizontalLinear_apply]
    change ContDiffOn ℝ ∞ (c.J ∘ horizontalLinear M ∘ K) (c.J '' V)
    have hLin : ContDiffOn ℝ ∞ (horizontalLinear M) V :=
      (horizontalLinear M).contDiff.contDiffOn
    exact (holomorphic_smooth c.univalent.1).comp
      (hLin.comp (holomorphic_smooth hKhol) hKmap)
      (fun y hy => by simpa only [comp_apply, horizontalLinear_apply] using hVstretch (hKmap hy))
  · rintro y ⟨z, hz, hzy⟩ hl
    have hKy : K y = z := hzy ▸ hKleft hz
    let a := recenteredChart c z (hrsub hz).2 (hseg z hz)
    let b : CLiftChart M (d.U (d.label x)) (d.G (d.label x)) (y : ℂ) :=
      relabelChart d.U d.G hl (d.chart y)
    have hh : b.J (M : ℂ) = (hzy ▸ a : CLiftChart M (d.U (d.label x)) (d.G (d.label x)) (y : ℂ)).J (M : ℂ) :=
      chart_endpoint_unique d.one_lt (d.holomorphic (d.label x)) _ _
    have hJ (w : ℂ) (hw : c.J z = w) :
        (hw ▸ a : CLiftChart M (d.U (d.label x)) (d.G (d.label x)) w).J = a.J := by
      subst w
      rfl
    rw [hJ _ hzy] at hh
    change (d.chart y).J (M : ℂ) = c.J (horizontalStretch M (K y))
    rw [hKy, ← recenterCoord_real]
    exact hh
  · let S := horizontalLinear M
    have hh : S (K x) = (M : ℂ) := by rw [hKx]; exact hstretch1
    have hMmem := chart_mem c (right_mem_Icc.mpr d.one_lt.le)
    have hj := ((c.univalent.1.2 _ hMmem).restrictScalars ℝ).hasFDerivAt
    have hk := ((hKhol.2 _ hxer).restrictScalars ℝ).hasFDerivAt
    have hcomp := (hh ▸ hj : HasFDerivAt c.J (fderiv ℝ c.J (S (K x))) (S (K x))).comp
      (x : ℂ) (S.hasFDerivAt.comp (x : ℂ) hk)
    simp only [← horizontalLinear_apply]
    change Specs.YeChenExp.Base.Jac (c.J ∘ S ∘ K) x = _
    rw [Specs.YeChenExp.Base.Jac, hcomp.fderiv]
    simp only [hh, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    change (fderiv ℝ c.J (M : ℂ)).det * (S.det * (fderiv ℝ K x).det) = _
    rw [D12Complex.ConformalArea.real_jacobian _ _ c.univalent.1 _ hMmem,
      D12Complex.ConformalArea.real_jacobian _ _ hKhol _ hxer, (hK _ hxer).2, hKx,
      norm_div, norm_div, norm_one, div_pow, div_pow, one_pow]
    change ‖deriv c.J (M : ℂ)‖ ^ 2 * (S.det * (1 / ‖deriv c.J 1‖ ^ 2)) = _
    rw [horizontal_det]
    ring

theorem threefold_jacobian_limit : threefold_jacobian_limit_type := by
  intro ι L _ l d x hr
  have h i := local_stretch (d i) (x i) ((d i).chart (x i))
  choose V K hVo hxV _ _ hpair hF he hJac using h
  refine ⟨fun i y => ((d i).chart (x i)).J (horizontalStretch 3 (K i y)), ?_, ?_⟩
  · intro i
    exact ⟨((d i).chart (x i)).J '' V i, (hpair i).2.1.1,
      ⟨1, hxV i, ((d i).chart (x i)).at_one⟩, hF i, he i⟩
  · simp only [hJac]
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul (hr.pow 2)

end YeChenExp.CLiftData
