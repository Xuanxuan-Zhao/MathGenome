import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClMulti
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Cauchy
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Metric
open scoped Topology Interval

namespace YeChenII

open ClMultiSpec
open ClParamdefsSpec (ParameterSpace ParameterSphereHolomorphicOn)
open D12Complex (SphereCoordinate sphereCoordinate)

private theorem parameterDerivBound {n : ℕ} {f : ParameterSpace n → ℂ}
    {U : Set (ParameterSpace n)} {x : ParameterSpace n} {r M : ℝ}
    (hU : IsOpen U) (hd : DifferentiableOn ℂ f U) (hr : 0 < r)
    (hball : closedBall x r ⊆ U) (hb : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M / r := by
  have hx := hball (mem_closedBall_self hr.le)
  have hdx := hd.differentiableAt (hU.mem_nhds hx)
  apply ContinuousLinearMap.opNorm_le_bound
  · exact div_nonneg ((norm_nonneg _).trans (hb x (mem_closedBall_self hr.le))) hr.le
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : ParameterSpace n := ((‖v‖ : ℂ)⁻¹) • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hvn.le,
      inv_mul_cancel₀ hvn.ne']
  let line : ℂ → ParameterSpace n := fun z => x + z • w
  have hline (z : ℂ) : HasDerivAt line w z := by
    simpa [line] using ((hasDerivAt_id z).smul_const w).const_add x
  have hm : MapsTo line (closedBall (0 : ℂ) r) (closedBall x r) := by
    intro z hz
    simpa [line, mem_closedBall, dist_eq_norm, norm_smul, hw] using hz
  have hdline : DifferentiableOn ℂ (f ∘ line) (closedBall (0 : ℂ) r) :=
    (hd.mono hball).comp (fun z _ => (hline z).differentiableAt.differentiableWithinAt) hm
  have hdf : HasFDerivAt f (fderiv ℂ f x) (line 0) := by simpa [line] using hdx.hasFDerivAt
  have hder : HasDerivAt (f ∘ line) ((fderiv ℂ f x) w) 0 :=
    hdf.comp_hasDerivAt 0 (hline 0)
  have hc : ‖(fderiv ℂ f x) w‖ ≤ M / r := by
    rw [← hder.deriv]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      ⟨hdline.mono ball_subset_closedBall,
        hdline.continuousOn.mono closure_ball_subset_closedBall⟩
      (fun z hz => hb (line z) (hm (sphere_subset_closedBall hz)))
  have heq : (‖v‖ : ℂ) • w = v := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hvn.ne'), one_smul]
  calc
    ‖fderiv ℂ f x v‖ = ‖v‖ * ‖fderiv ℂ f x w‖ := by
      rw [← heq, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hvn.le]
      rw [heq]
    _ ≤ (M / r) * ‖v‖ := by
      rw [mul_comm (M / r)]
      exact mul_le_mul_of_nonneg_left hc hvn.le

theorem parameterHolomorphicLimit : parameterHolomorphicLimit_type := by
  classical
  intro n U f g hU hf hg
  let D := fun j => fderiv ℂ (f j)
  have hlocal (x : ParameterSpace n) (hx : x ∈ U) :
      ∃ r > 0, ball x r ⊆ U ∧ UniformCauchySeqOn D atTop (ball x r) := by
    obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    let r := R / 3
    have hr : 0 < r := by dsimp [r]; positivity
    have hbig : closedBall x (2 * r) ⊆ U :=
      (closedBall_subset_ball (by dsimp [r]; linarith)).trans hsub
    have hs : ball x r ⊆ U :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hbig
    refine ⟨r, hr, hs, Metric.uniformCauchySeqOn_iff.mpr ?_⟩
    intro ε hε
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hg _
      hbig (isCompact_closedBall x (2 * r))
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hu.uniformCauchySeqOn
      (ε * r / 2) (by positivity)
    obtain ⟨J, hJ⟩ := eventually_atTop.mp hf
    refine ⟨max N J, fun j hj k hk y hy => ?_⟩
    have hdj := hJ j ((le_max_right N J).trans hj)
    have hdk := hJ k ((le_max_right N J).trans hk)
    have hsmall : closedBall y r ⊆ closedBall x (2 * r) := by
      intro z hz
      have hz' := mem_closedBall.mp hz
      have hy' := mem_ball.mp hy
      exact mem_closedBall.mpr (by linarith [dist_triangle z y x])
    have hbound := parameterDerivBound hU (hdj.sub hdk) hr (hsmall.trans hbig)
      (M := ε * r / 2) (fun z hz => by
        have hb := hN j ((le_max_left N J).trans hj) k ((le_max_left N J).trans hk) z (hsmall hz)
        rw [dist_eq_norm] at hb
        exact hb.le)
    rw [fderiv_sub (hdj.differentiableAt (hU.mem_nhds (hs hy)))
      (hdk.differentiableAt (hU.mem_nhds (hs hy)))] at hbound
    change ‖D j y - D k y‖ ≤ ε * r / 2 / r at hbound
    rw [dist_eq_norm]
    exact hbound.trans_lt ((div_lt_iff₀ hr).mpr (by nlinarith))
  have hex : ∀ x, ∃ L, Tendsto (fun j => D j x) atTop (𝓝 L) ∨ x ∉ U := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨r, hr, _, hC⟩ := hlocal x hx
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hC.cauchySeq (mem_ball_self hr))
      exact ⟨L, Or.inl hL⟩
    · exact ⟨0, Or.inr hx⟩
  choose L hL using hex
  have hlim : TendstoLocallyUniformlyOn D L atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_filter]
    intro x hx
    obtain ⟨r, hr, hs, hC⟩ := hlocal x hx
    exact (hC.tendstoUniformlyOn_of_tendsto (fun y hy =>
      (hL y).resolve_right (not_not_intro (hs hy)))).tendstoUniformlyOnFilter.mono_right
      (le_principal_iff.mpr (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)))
  let F := fun j => if DifferentiableOn ℂ (f j) U then f j else fun _ => 0
  have hFdiff (j : ℕ) : DifferentiableOn ℂ (F j) U := by
    unfold F
    split_ifs with h
    · exact h
    · exact differentiableOn_const _
  have hevent : ∀ᶠ j in atTop, F j = f j := hf.mono (fun j hj => by simp [F, hj])
  have hFlim : TendstoLocallyUniformlyOn F g atTop U :=
    hg.congr_inseparable (hevent.mono (fun j hj x _ => by rw [hj]))
  have hDlim : TendstoLocallyUniformlyOn (fderiv ℂ ∘ F) L atTop U :=
    hlim.congr_inseparable (hevent.mono (fun j hj x _ => by simp [D, hj]))
  have hd (x) (hx : x ∈ U) : HasFDerivAt g (L x) x :=
    hasFDerivAt_of_tendsto_locally_uniformly_on' hU hDlim hFdiff (fun _ => hFlim.tendsto_at) hx
  exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
    hlim.congr_right (fun x hx => (hd x hx).fderiv.symm)⟩


open private coordinate_open coordinate_continuousAt coordinate_exists
  coordinate_inverse_continuous from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

private theorem parameterSphereContinuousAt {n : ℕ} {U : Set (ParameterSpace n)}
    {f : ParameterSpace n → D12Complex.RiemannSphere}
    (hf : ParameterSphereHolomorphicOn U f) {x : ParameterSpace n} (hx : x ∈ U) :
    ContinuousAt f x := by
  obtain ⟨c, V, ho, hmem, _, hm, hd⟩ := hf.2 x hx
  have h := (coordinate_inverse_continuous c).continuousAt.comp
    (hd.differentiableAt (ho.mem_nhds hmem)).continuousAt
  apply h.congr
  filter_upwards [ho.mem_nhds hmem] with y hy
  exact (sphereCoordinate c).left_inv (hm hy)

private theorem parameterSphereChart {n : ℕ} {U V : Set (ParameterSpace n)}
    {f : ParameterSpace n → D12Complex.RiemannSphere}
    (hf : ParameterSphereHolomorphicOn U f) (_hV : IsOpen V) (hVU : V ⊆ U)
    {c : SphereCoordinate} (hm : MapsTo f V (sphereCoordinate c).source) :
    DifferentiableOn ℂ (sphereCoordinate c ∘ f) V := by
  intro x hx
  obtain ⟨d, W, ho, hmem, _, hmap, hd⟩ := hf.2 x (hVU hx)
  have htrans := D12Complex.sphereCoordinate_transition d c (f x)
    (hmap hmem) (hm hx)
  have h := htrans.differentiableAt.comp x (hd.differentiableAt (ho.mem_nhds hmem))
  apply DifferentiableAt.differentiableWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hmem] with y hy
  exact congrArg (sphereCoordinate c) ((sphereCoordinate d).left_inv (hmap hy)).symm

open private sphereMetric dist_chordal from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.SphericalLimits

section SphereLimit

local instance : MetricSpace D12Complex.RiemannSphere := sphereMetric
local instance : CompactSpace D12Complex.RiemannSphere := D12Complex.sphere_compact

theorem parameterSphereHolomorphicLimit : parameterSphereHolomorphicLimit_type := by
  intro n U f g hU hf hg
  have hlim : TendstoLocallyUniformlyOn f g atTop U :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr fun K hKU hK =>
      Metric.tendstoUniformlyOn_iff.mpr (by
        simpa only [dist_comm, dist_chordal] using hg K hKU hK)
  have hcont : ContinuousOn g U := hlim.continuousOn
    (Frequently.of_forall fun j x hx => (parameterSphereContinuousAt (hf j) hx).continuousWithinAt)
  have hchart (x) (hx : x ∈ U) (c : SphereCoordinate) (hc : g x ∈ (sphereCoordinate c).source) :
      ∃ r > 0, ball x r ⊆ U ∧ MapsTo g (ball x r) (sphereCoordinate c).source ∧
        (∀ᶠ j in atTop, MapsTo (f j) (ball x r) (sphereCoordinate c).source) ∧
        DifferentiableOn ℂ (sphereCoordinate c ∘ g) (ball x r) ∧
        TendstoLocallyUniformlyOn (fun j => fderiv ℂ (sphereCoordinate c ∘ f j))
          (fderiv ℂ (sphereCoordinate c ∘ g)) atTop (ball x r) := by
    have hgc := (hcont x hx).continuousAt (hU.mem_nhds hx)
    have hh : U ∩ g ⁻¹' (sphereCoordinate c).source ∈ 𝓝 x :=
      inter_mem (hU.mem_nhds hx) (hgc ((coordinate_open c).mem_nhds hc))
    obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hh
    have hK := (closedBall_subset_ball (half_lt_self hR)).trans hsub
    have hKU : closedBall x (R / 2) ⊆ U := hK.trans inter_subset_left
    have hmu : MapsTo g (closedBall x (R / 2)) (sphereCoordinate c).source :=
      hK.trans inter_subset_right
    have hh := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim
      _ hKU (isCompact_closedBall x (R / 2))
    obtain ⟨⟨_, _, _, hm⟩, hclim⟩ :=
      D12Complex.SphericalLimits.uniform_chart_convergence (isCompact_closedBall x (R / 2))
        (hcont.mono hKU) (coordinate_open c) hmu
        (fun p hp => (coordinate_continuousAt c p hp).continuousWithinAt) hh
    have hBU := ball_subset_closedBall.trans hKU
    have hmaps : ∀ᶠ j in atTop, MapsTo (f j) (ball x (R / 2)) (sphereCoordinate c).source :=
      hm.mono (fun j hj y hy => (hj y (ball_subset_closedBall hy)).1)
    have hd := parameterHolomorphicLimit isOpen_ball
      (hmaps.mono (fun j hj => parameterSphereChart (hf j) isOpen_ball hBU hj))
      (hclim.tendstoLocallyUniformlyOn.mono ball_subset_closedBall)
    exact ⟨R / 2, half_pos hR, hBU, hmu.mono_left ball_subset_closedBall, hmaps, hd⟩
  refine ⟨⟨hU, fun x hx => ?_⟩, fun x hx c hc => ?_⟩
  · obtain ⟨c, hc⟩ := coordinate_exists (g x)
    obtain ⟨r, hr, hsub, hm, _, hd, _⟩ := hchart x hx c hc
    exact ⟨c, ball x r, isOpen_ball, mem_ball_self hr, hsub, hm, hd⟩
  · obtain ⟨r, hr, hsub, hm, he, _, hd⟩ := hchart x hx c hc
    exact ⟨r, hr, hsub, hm, he, hd⟩

end SphereLimit

private theorem parameterIdentityConvex {n : ℕ} {U : Set (ParameterSpace n)}
    {f g : ParameterSpace n → ℂ} {x : ParameterSpace n}
    (ho : IsOpen U) (hc : Convex ℝ U) (hx : x ∈ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) (he : f =ᶠ[𝓝 x] g) :
    EqOn f g U := by
  intro y hy
  let line : ℂ → ParameterSpace n := fun z => x + z • (y - x)
  have hline : Differentiable ℂ line := fun z =>
    (((hasDerivAt_id z).smul_const (y - x)).const_add x).differentiableAt
  let W := line ⁻¹' U
  have hW : IsOpen W := ho.preimage hline.continuous
  have hWc : IsPreconnected W :=
    ((hc.translate_preimage_right x).linear_preimage
      (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (y - x)).restrictScalars ℝ)).isPreconnected
  have hx0 : (0 : ℂ) ∈ W := by simpa [W, line] using hx
  have hx1 : (1 : ℂ) ∈ W := by simpa [W, line, add_comm] using hy
  have hl : line 0 = x := by simp [line]
  have he' : f ∘ line =ᶠ[𝓝 (0 : ℂ)] g ∘ line :=
    he.comp_tendsto (hl ▸ hline.continuous.continuousAt)
  have hfa := (hf.comp hline.differentiableOn (mapsTo_preimage line U)).analyticOnNhd hW
  have hga := (hg.comp hline.differentiableOn (mapsTo_preimage line U)).analyticOnNhd hW
  simpa [line, add_comm] using hfa.eqOn_of_preconnected_of_eventuallyEq hga hWc hx0 he' hx1

private theorem eqOn_of_locally_eqOn {X Y : Type*} [TopologicalSpace X]
    {f g : X → Y} {U : Set X} {x : X} (hc : IsPreconnected U) (hx : x ∈ U)
    (he : f =ᶠ[𝓝 x] g)
    (hlocal : ∀ t ∈ U, ∃ V ∈ 𝓝 t, ∀ p ∈ V, (f =ᶠ[𝓝 p] g) → EqOn f g V) :
    EqOn f g U := by
  let W := {t | f =ᶠ[𝓝 t] g}
  have hW : IsOpen W := isOpen_setOfPred_eventually_nhds
  have hall := hc.subset_of_closure_inter_subset hW ⟨x, hx, he⟩ ?_
  · exact fun y hy => (hall hy).self_of_nhds
  · intro t ht
    obtain ⟨V, hV, hl⟩ := hlocal t ht.2
    obtain ⟨p, hpV, hpW⟩ := mem_closure_iff_nhds.mp ht.1 V hV
    exact Filter.mem_of_superset hV (hl p hpV hpW)

theorem parameterIdentity : parameterIdentity_type := by
  intro n U f g x ho hc hx hf hg he
  apply eqOn_of_locally_eqOn hc hx he
  intro t ht
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ht)
  exact ⟨ball t r, ball_mem_nhds _ hr, fun p hp hpEq =>
    parameterIdentityConvex isOpen_ball (convex_ball _ _) hp (hf.mono hsub) (hg.mono hsub) hpEq⟩

theorem parameterSphereIdentity : parameterSphereIdentity_type := by
  intro n U f g x hc hx hf hg he
  apply eqOn_of_locally_eqOn hc hx he
  intro t ht
  by_cases htEq : f t = g t
  · obtain ⟨c, hfc⟩ := coordinate_exists (f t)
    have hgc : g t ∈ (sphereCoordinate c).source := htEq ▸ hfc
    let V := U ∩ (f ⁻¹' (sphereCoordinate c).source ∩ g ⁻¹' (sphereCoordinate c).source)
    have hV : V ∈ 𝓝 t := inter_mem (hf.1.mem_nhds ht)
      (inter_mem (parameterSphereContinuousAt hf ht ((coordinate_open c).mem_nhds hfc))
        (parameterSphereContinuousAt hg ht ((coordinate_open c).mem_nhds hgc)))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
    have hBU : ball t r ⊆ U := hsub.trans inter_subset_left
    have hfm : MapsTo f (ball t r) (sphereCoordinate c).source := fun p hp => (hsub hp).2.1
    have hgm : MapsTo g (ball t r) (sphereCoordinate c).source := fun p hp => (hsub hp).2.2
    refine ⟨ball t r, ball_mem_nhds _ hr, fun p hp hpeq q hq => ?_⟩
    have h := parameterIdentityConvex isOpen_ball (convex_ball _ _) hp
      (parameterSphereChart hf isOpen_ball hBU hfm) (parameterSphereChart hg isOpen_ball hBU hgm)
      (hpeq.fun_comp (sphereCoordinate c))
    exact (sphereCoordinate c).injOn (hfm hq) (hgm hq) (h hq)
  · have hne : ∀ᶠ y in 𝓝 t, f y ≠ g y :=
      ((parameterSphereContinuousAt hf ht).ne_iff_eventually_ne
        (parameterSphereContinuousAt hg ht)).mp htEq
    exact ⟨_, hne, fun _ hp hpEq => False.elim (hp hpEq.self_of_nhds)⟩

theorem parameterMaximum : parameterMaximum_type := by
  intro n U f t ho hc ht hf hm
  exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hc ho hf ht hm


theorem parameterIntervalIntegral : parameterIntervalIntegral_type := by
  intro n U a b F hU hc hd x hx
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let r := R / 3
  have hr : 0 < r := by dsimp [r]; positivity
  let J := uIcc a b
  let K := closedBall x (2 * r)
  have hKU : K ⊆ U :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hsub
  have hxK : x ∈ K := mem_closedBall_self (by linarith)
  have hBJ : ball x r ⊆ U := by
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hKU
  have hKJ : IsCompact (K ×ˢ J) := (isCompact_closedBall _ _).prod isCompact_uIcc
  have hcontK := hc.mono (prod_mono hKU (Subset.rfl : J ⊆ uIcc a b))
  obtain ⟨M, _, hbound⟩ :=
    (hKJ.image_of_continuousOn hcontK).isBounded.exists_pos_norm_le
  let F' := fun y s => fderiv ℂ (fun z => F z s) y
  have hslice (y) (hy : y ∈ U) : ContinuousOn (F y) J :=
    hc.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hy, hs⟩)
  have hder (s) (hs : s ∈ J) (y) (hy : y ∈ U) :
      HasFDerivAt (fun z => F z s) (F' y s) y :=
    ((hd s hs).differentiableAt (hU.mem_nhds hy)).hasFDerivAt
  have hnorm (s) (hs : s ∈ J) (y) (hy : y ∈ ball x r) : ‖F' y s‖ ≤ M / r := by
    have hsmall : closedBall y r ⊆ K := by
      intro z hz
      have hz' := mem_closedBall.mp hz
      have hy' := mem_ball.mp hy
      exact mem_closedBall.mpr (by linarith [dist_triangle z y x])
    exact parameterDerivBound hU (hd s hs) hr (hsmall.trans hKU) fun z hz =>
      hbound _ (mem_image_of_mem _ (show (z, s) ∈ K ×ˢ J from ⟨hsmall hz, hs⟩))
  have hdercont : ContinuousOn (F' x) J := by
    have hu := Metric.uniformContinuousOn_iff.mp
      (hKJ.uniformContinuousOn_of_continuous hcontK)
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    obtain ⟨δ, hδ, hclose⟩ := hu (ε * r / 2) (by positivity)
    refine ⟨δ, hδ, fun t ht hts => ?_⟩
    have hsmall : closedBall x r ⊆ K := closedBall_subset_closedBall (by linarith)
    have hb := parameterDerivBound hU ((hd t ht).sub (hd s hs)) hr (hsmall.trans hKU)
      (M := ε * r / 2) (fun z hz => by
        have hb := hclose (z, t) ⟨hsmall hz, ht⟩ (z, s) ⟨hsmall hz, hs⟩
          (by simpa [Prod.dist_eq, abs_of_pos hδ, hδ] using hts)
        simpa only [dist_eq_norm, Pi.sub_apply] using hb.le)
    rw [fderiv_sub (hder t ht x hx).differentiableAt (hder s hs x hx).differentiableAt] at hb
    rw [dist_eq_norm]
    exact hb.trans_lt ((div_lt_iff₀ hr).mpr (by nlinarith))
  apply DifferentiableAt.differentiableWithinAt
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := F') (bound := fun _ => M / r) (ball_mem_nhds x hr)
    ?_ ((hslice x hx).intervalIntegrable)
    ((hdercont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall (fun s hs => hnorm s (uIoc_subset_uIcc hs)))
    (intervalIntegrable_const) (Eventually.of_forall (fun s hs y hy =>
      hder s (uIoc_subset_uIcc hs) y (hBJ hy)))).differentiableAt
  filter_upwards [hU.mem_nhds hx] with y hy
  exact ((hslice y hy).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc

theorem parameterContourIntegral : parameterContourIntegral_type := by
  intro n U a b γ F hU hγ hγ' hc hd
  apply parameterIntervalIntegral hU
  · have hproj : ContinuousOn (fun p : ParameterSpace n × ℝ => γ p.2) (U ×ˢ uIcc a b) :=
      hγ.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    exact (hc.comp (continuous_fst.continuousOn.prodMk hproj)
      (fun p hp => ⟨hp.1, mem_image_of_mem _ hp.2⟩)).mul
      (hγ'.comp continuous_snd.continuousOn (fun _ hp => hp.2))
  · intro s hs
    exact (hd (γ s) (mem_image_of_mem _ hs)).mul_const _

end YeChenII
