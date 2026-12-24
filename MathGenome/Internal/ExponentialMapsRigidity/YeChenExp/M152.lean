import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M152
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRepresentatives
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section

open Set Filter Metric Function
open scoped Topology unitInterval

namespace YeChenExp

private theorem holomorphic_id_on {V : Set ℂ} (hV : IsOpen V) :
    D12Complex.HolomorphicOn V (id : ℂ → ℂ) :=
  ⟨hV, fun _ _ => differentiableAt_id⟩

private theorem rescaled_entire (c : ℂ) (r : ℕ → ℝ) (l : ℕ → ℕ) (i : ℕ) :
    Differentiable ℂ (rescaledIterate c r l i) := by
  have hf : Differentiable ℂ (f c) := fun z => (hasDerivAt_f c z).differentiableAt
  have hscale : Differentiable ℂ (fun z : ℂ => (r i : ℂ) * z) := by fun_prop
  exact ((hf.iterate (l i)).comp hscale).div_const _

private theorem exists_rescaled_inverse {c : ℂ} (hc : c ≠ 0)
    {r : ℕ → ℝ} {l : ℕ → ℕ} {i : ℕ} (hr : r i ≠ 0)
    {p x y : ℂ} {R : ℝ} (hx : x ∈ ball p R)
    (ha : ∀ j < l i, rescaledOrbit c r (fun _ => j) i ∉ ball p R)
    (hy : rescaledIterate c r l i y = x) :
    ∃ J : ℂ → ℂ, UnivalentOn (ball p R) J ∧ J x = y ∧
      RightInvOn J (rescaledIterate c r l i) (ball p R) := by
  let s : ℂ := r i
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  let V := ball (s * p) (‖s‖ * R)
  have hV (z : ℂ) : s * z ∈ V ↔ z ∈ ball p R := by
    change dist (s * z) (s * p) < ‖s‖ * R ↔ dist z p < R
    rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm,
      mul_lt_mul_iff_of_pos_left (norm_pos_iff.mpr hs)]
  have hxV := (hV x).mpr hx
  let : ContractibleSpace V := (convex_ball _ _).contractibleSpace ⟨_, hxV⟩
  have hDom : D12Complex.IsDomain V :=
    ⟨⟨_, hxV⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩
  have havoid (j : ℕ) (hj : j < l i) : a c j ∉ V := by
    intro hjV
    apply ha j hj
    apply (hV _).mp
    change s * (a c j / s) ∈ V
    rwa [mul_div_cancel₀ _ hs]
  have he : (f c)^[l i] (s * y) = s * x := by
    change (f c)^[l i] (s * y) / s = x at hy
    simpa [mul_comm] using (div_eq_iff hs).mp hy
  obtain ⟨g, ⟨_, hgx, hgu, hgf⟩, _, _⟩ :=
    MarkedLog.exists_markedInverseBranch hc hDom inferInstance havoid hxV he
  change g (s * x) = s * y at hgx
  have hgD : D12Complex.HolomorphicOn V g := hgu.1
  have hgI : InjOn g V := hgu.2
  let J := fun z => g (s * z) / s
  refine ⟨J, ⟨⟨isOpen_ball, fun z hz => ?_⟩, ?_⟩, ?_, ?_⟩
  · have hscale : DifferentiableAt ℂ (fun w : ℂ => s * w) z := by fun_prop
    exact ((hgD.2 _ ((hV z).mpr hz)).comp z hscale).div_const s
  · intro u hu v hv huv
    change g (s * u) / s = g (s * v) / s at huv
    exact mul_left_cancel₀ hs (hgI ((hV u).mpr hu) ((hV v).mpr hv)
      ((div_left_inj' hs).mp huv))
  · change g (s * x) / s = y
    rw [hgx, mul_div_cancel_left₀ _ hs]
  · intro z hz
    have hh := hgf ((hV z).mpr hz)
    change (f c)^[l i] (g (s * z)) = s * z at hh
    change (f c)^[l i] (s * (g (s * z) / s)) / s = z
    rw [mul_div_cancel₀ _ hs, hh, mul_div_cancel_left₀ _ hs]

private theorem rescaled_inverse_eqOn {c : ℂ} (hc : c ≠ 0)
    {r : ℕ → ℝ} {l : ℕ → ℕ} {i : ℕ} (hr : r i ≠ 0)
    {V : Set ℂ} (hV : IsPreconnected V) {x : ℂ} (hx : x ∈ V)
    {J H : ℂ → ℂ} (hJ : ContinuousOn J V) (hH : ContinuousOn H V)
    (hJF : RightInvOn J (rescaledIterate c r l i) V)
    (hHF : RightInvOn H (rescaledIterate c r l i) V) (he : J x = H x) :
    EqOn J H V := by
  let s : ℂ := r i
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have h := MarkedLog.iterate_lifts_eqOn hc (l i) hV hx
    (continuousOn_const.mul hJ : ContinuousOn (fun z => s * J z) V)
    (continuousOn_const.mul hH : ContinuousOn (fun z => s * H z) V)
    (fun z hz => by
      apply (div_left_inj' hs).mp
      exact (hJF hz).trans (hHF hz).symm)
    (congrArg (s * ·) he)
  exact fun z hz => mul_left_cancel₀ hs (h hz)

/-- If a disk admits inverse branches through every marked preimage eventually,
local convergence to the identity near one point extends across the disk. -/
private theorem propagate_on_disk {U : FreeUltrafilter} {c : ℂ} (hc : c ≠ 0)
    {r : ℕ → ℝ} (hr : ∀ i, r i ≠ 0) {l : ℕ → ℕ}
    {p : ℂ} {R : ℝ}
    (ha : ∀ᶠ i in freeFilter U, ∀ j < l i, rescaledOrbit c r (fun _ => j) i ∉ ball p R)
    {x q : ℂ} {d : ℝ} (hx : x ∈ ball p R) (hxD : x ∈ ball q d)
    (hconv : HolomorphicConvergesOn (freeFilter U) (fun _ => ball q d) (ball q d)
      (rescaledIterate c r l) id) :
    ∀ y ∈ ball p R, ∃ t > 0, HolomorphicConvergesOn (freeFilter U)
      (fun _ => ball y t) (ball y t) (rescaledIterate c r l) id := by
  classical
  let : (freeFilter U).NeBot := U.1.neBot
  let F := rescaledIterate c r l
  let B := ball p R
  -- Start with the inverse near the point where forward convergence is known.
  obtain ⟨u, v, hu, hv, _, g, H, _, _, hgid, _, hH, hconvH, hderH⟩ :=
    regularInverseGermConvergence (freeFilter U) (fun _ => ball q d) (ball q d)
      F id x univ hconv hxD (by simp) isOpen_univ (mem_univ x)
  have hgid' : EqOn g id (ball x v) := hgid
  have hvx : x ∈ ball (id x) v := mem_ball_self hv
  have hsingleton : {x} ⊆ ball (id x) v := singleton_subset_iff.mpr hvx
  have hHv : Tendsto (fun i => H i x) (freeFilter U) (𝓝 x) := by
    have ht := TendstoUniformlyOn.tendsto_at
      (hconvH.2.2 isCompact_singleton hsingleton).2 (mem_singleton x)
    simpa only [hgid' (mem_ball_self hv), id_eq] using ht
  have hHd : Tendsto (fun i => deriv (H i) x) (freeFilter U) (𝓝 1) := by
    have hg' : deriv g x = 1 := by
      rw [Filter.EventuallyEq.deriv_eq (hgid'.eventuallyEq_of_mem (ball_mem_nhds x hv))]
      exact deriv_id (𝕜 := ℂ) (x := x)
    have ht := TendstoUniformlyOn.tendsto_at
      (hderH 1 isCompact_singleton hsingleton).2 (mem_singleton x)
    simpa only [iteratedDeriv_one, hg'] using ht
  let T := B ∩ ball x v
  have hxT : x ∈ T := ⟨hx, mem_ball_self hv⟩
  have hTc : IsPreconnected T := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hTo : IsOpen T := isOpen_ball.inter isOpen_ball
  have hBranches : ∀ᶠ i in freeFilter U, ∃ J : ℂ → ℂ,
      UnivalentOn B J ∧ RightInvOn J (F i) B ∧ EqOn J (H i) T := by
    filter_upwards [ha, hH, hconvH.2.1] with i hai hi hhol
    obtain ⟨J, hJ, hJx, hJF⟩ :=
      exists_rescaled_inverse hc (hr i) hx hai (hi.2.2.2 (mem_ball_self hv))
    exact ⟨J, hJ, hJF, rescaled_inverse_eqOn hc (hr i) hTc hxT
      (fun z hz => (hJ.1.2 z hz.1).continuousAt.continuousWithinAt)
      (fun z hz => (hhol.2 z hz.2).continuousAt.continuousWithinAt)
      (hJF.mono inter_subset_left) (hi.2.2.2.mono inter_subset_right) hJx⟩
  let J (i : ℕ) : ℂ → ℂ := if h : ∃ J : ℂ → ℂ,
      UnivalentOn B J ∧ RightInvOn J (F i) B ∧ EqOn J (H i) T then h.choose else id
  have hJ : ∀ᶠ i in freeFilter U,
      UnivalentOn B (J i) ∧ RightInvOn (J i) (F i) B ∧ EqOn (J i) (H i) T := by
    filter_upwards [hBranches] with i hi
    simpa only [J, dite_eq_left hi] using hi.choose_spec
  -- The shared inverse on the overlap determines the value and derivative at x.
  have hJdata : ∀ᶠ i in freeFilter U,
      UnivalentOn B (J i) ∧ J i x ∈ closedBall x 1 ∧
      deriv (J i) x ∈ closedBall 1 (1 / 2) := by
    filter_upwards [hJ, hHv (closedBall_mem_nhds x zero_lt_one),
      hHd (closedBall_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with i hi hval hder
    refine ⟨hi.1, ?_, ?_⟩
    · change H i x ∈ closedBall x 1 at hval
      simpa only [hi.2.2 hxT] using hval
    · rw [Filter.EventuallyEq.deriv_eq (hi.2.2.eventuallyEq_of_mem (hTo.mem_nhds hxT))]
      exact hder
  have hDom : D12Complex.IsDomain B :=
    ⟨⟨x, hx⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩
  obtain ⟨G, hG, _, _, hconvG⟩ := koebe_marked_ultralimit U (fun _ => B) B J
    (fun _ => x) x (closedBall x 1) (closedBall 1 (1 / 2))
    hDom hx tendsto_const_nhds (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    (by norm_num [Metric.mem_closedBall, dist_comm (0 : ℂ) 1])
    hJdata (fun _ _ h => Eventually.of_forall fun _ => h)
  have hGt : EqOn G id T := by
    intro z hz
    have h₁ := ((hconvG.2.2 (isCompact_singleton (x := z))
      (singleton_subset_iff.mpr hz.1)).2.tendsto_at (mem_singleton z))
    have h₂ := ((hconvH.2.2 (isCompact_singleton (x := z))
      (singleton_subset_iff.mpr hz.2)).2.tendsto_at (mem_singleton z))
    have h₂' := h₂.congr' (hJ.mono fun i hi => (hi.2.2 hz).symm)
    rw [hgid' hz.2] at h₂'
    exact tendsto_nhds_unique h₁ h₂'
  have hGd : DifferentiableOn ℂ G B := fun z hz => (hG.1.2 z hz).differentiableWithinAt
  have hGa : AnalyticOnNhd ℂ G B := hGd.analyticOnNhd isOpen_ball
  have hGB : EqOn G id B :=
    hGa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
      (convex_ball _ _).isPreconnected hx (hGt.eventuallyEq_of_mem (hTo.mem_nhds hxT))
  have hJB : HolomorphicConvergesOn (freeFilter U) (fun _ => B) B J id :=
    ⟨holomorphic_id_on isOpen_ball, hconvG.2.1, fun K hK hKB =>
      let h := hconvG.2.2 hK hKB
      ⟨h.1, h.2.congr_right (hGB.mono hKB)⟩⟩
  -- Inverting the limit of the continued branches recovers the forward iterates.
  intro y hy
  obtain ⟨s, t, hs, ht, hsB, P, Q, _, _, hP, _, hQ, hconvQ, _⟩ :=
    regularInverseGermConvergence (freeFilter U) (fun _ => B) B J id y univ
      hJB hy (by simp) isOpen_univ (mem_univ y)
  have heQ : ∀ᶠ i in freeFilter U, EqOn (Q i) (F i) (ball y t) := by
    filter_upwards [hQ, hJ] with i hQi hJi z hz
    have hm := hsB (ball_subset_closedBall (hQi.2.2.1 hz))
    have h := hJi.2.1 hm.1
    rw [hQi.2.2.2 hz] at h
    exact h.symm
  exact ⟨t, ht, holomorphic_id_on isOpen_ball,
    Eventually.of_forall fun i => ⟨isOpen_ball, fun z _ => rescaled_entire c r l i z⟩,
    fun K hK hKt => by
      have h := hconvQ.2.2 hK hKt
      exact ⟨h.1, (h.2.congr_right ((show EqOn P id (ball y t) from hP).mono hKt)).congr
        (heQ.mono fun i hi => hi.mono hKt)⟩⟩


private theorem punctured_ball_preconnected {R : ℝ} (hR : 0 < R) :
    IsPreconnected (ball (0 : ℂ) R \ {0}) := by
  have hImage : Complex.exp '' {z : ℂ | z.re < Real.log R} = ball (0 : ℂ) R \ {0} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, Complex.exp_ne_zero z⟩
      rw [mem_ball, dist_zero_right, Complex.norm_exp, ← Real.exp_log hR]
      exact Real.exp_lt_exp.mpr hz
    · rintro ⟨hw, hw₀⟩
      have hne : w ≠ 0 := hw₀
      refine ⟨Complex.log w, ?_, Complex.exp_log hne⟩
      change (Complex.log w).re < Real.log R
      rw [Complex.log_re]
      exact Real.log_lt_log (norm_pos_iff.mpr hne) (by simpa using hw)
  rw [← hImage]
  exact (convex_halfSpace_re_lt _).isPreconnected.image _ Complex.continuous_exp.continuousOn

private theorem locally_identity_on_compact {L : Filter ℕ} {F : ℕ → ℂ → ℂ}
    {A K : Set ℂ} (hA : IsOpen A) (hK : IsCompact K) (hKA : K ⊆ A)
    (h : ∀ z ∈ A, ∃ t > 0, HolomorphicConvergesOn L (fun _ => ball z t) (ball z t) F id) :
    TendstoUniformlyOn F id L K := by
  have hloc : TendstoLocallyUniformlyOn F id L A := by
    intro u hu z hz
    obtain ⟨t, ht, hconv⟩ := h z hz
    have ht' : closedBall z (t / 2) ⊆ ball z t := closedBall_subset_ball (half_lt_self ht)
    exact ⟨closedBall z (t / 2),
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z (half_pos ht)),
      (hconv.2.2 (isCompact_closedBall z (t / 2)) ht').2 u hu⟩
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hA).mp hloc K hKA hK

/-- Positive rescaled iterates cannot have an identity limit on a disk that
meets the component at zero of the complement of their limiting singular set. -/
theorem no_identity_limit_on_singular_complement :
    Specs.YeChenExp.M152.no_identity_limit_on_singular_complement_type := by
  classical
  change ∀ (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (δ : ℝ)
    (n l : ℕ → ℕ) (z : ℂ) (ρ : ℝ),
    c ≠ 0 → Recurs c → IsScale U r → 0 < δ → 0 < ρ →
    (∀ᶠ k in freeFilter U, n k ≤ cutoffTime c r δ k) →
    (∀ᶠ k in freeFilter U, 1 ≤ l k ∧ l k ≤ n k) →
    (ball z ρ ∩ singularComplementComponent c U r n).Nonempty →
    ¬ HolomorphicConvergesOn (freeFilter U) (fun _ => ball z ρ)
      (ball z ρ) (rescaledIterate c r l) id
  intro c U r δ n l z ρ hc hrec hr hδ _ hn hl hmeet hconv
  let : (freeFilter U).NeBot := U.1.neBot
  let S := singularSet c U r n
  let Ω := singularComplementComponent c U r n
  let X := Ω \ ({0} : Set ℂ)
  let F := rescaledIterate c r l
  have hS : IsClosed S := isClosed_singularSet c U r n
  have hΩ : IsOpen Ω := hS.isOpen_compl.connectedComponentIn
  have hΩS : Ω ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hΩconn : IsPreconnected Ω := isPreconnected_connectedComponentIn
  have hX : IsOpen X := hΩ.sdiff isClosed_singleton
  have hballS : ball (0 : ℂ) δ ⊆ Sᶜ :=
    fun _ hw hws => Set.disjoint_left.mp (singularSet_disjoint_ball c U r n δ hrec hr hδ hn) hws hw
  have hballΩ : ball (0 : ℂ) δ ⊆ Ω :=
    (convex_ball _ _).isPreconnected.subset_connectedComponentIn (mem_ball_self hδ) hballS
  let A : Set ℂ := {w ∈ X | ∃ t > 0, HolomorphicConvergesOn (freeFilter U)
    (fun _ => ball w t) (ball w t) F id}
  have hAof {w q : ℂ} {d : ℝ} (hw : w ∈ X) (hwD : w ∈ ball q d)
      (h : HolomorphicConvergesOn (freeFilter U) (fun _ => ball q d) (ball q d) F id) :
      w ∈ A := by
    obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball w hwD
    refine ⟨hw, t, ht, holomorphic_id_on isOpen_ball,
      Eventually.of_forall fun i => ⟨isOpen_ball, fun y _ => rescaled_entire c r l i y⟩,
      fun K hK hKt => ⟨Eventually.of_forall fun _ => hKt, (h.2.2 hK (hKt.trans hsub)).2⟩⟩
  have hA : IsOpen A := Metric.isOpen_iff.mpr fun w ⟨hwX, t, ht, h⟩ => by
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp (hX.inter isOpen_ball) w
      ⟨hwX, mem_ball_self ht⟩
    exact ⟨s, hs, fun y hy => hAof (hsub hy).1 (hsub hy).2 h⟩
  have hAne : A.Nonempty := by
    obtain ⟨w, hwDΩ, hw₀⟩ :=
      (dense_compl_singleton (0 : ℂ)).inter_open_nonempty
        (ball z ρ ∩ Ω) (isOpen_ball.inter hΩ) hmeet
    exact ⟨w, hAof ⟨hwDΩ.2, hw₀⟩ hwDΩ.1 hconv⟩
  have hsep : X ⊆ A ∪ interior Aᶜ := by
    intro p hp
    obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hX.mem_nhds hp)
    have hB : ball p R ⊆ X := ball_subset_closedBall.trans hsub
    have hdisj : Disjoint (closedBall p R) S :=
      Set.disjoint_left.mpr fun w hw => hΩS (hsub hw).1
    have ha : ∀ᶠ i in freeFilter U, ∀ j < l i, rescaledOrbit c r (fun _ => j) i ∉ ball p R := by
      filter_upwards [eventually_orbit_avoids_compact c U r n (closedBall p R)
        (isCompact_closedBall _ _) hdisj, hl] with i hav hli j hj
      intro hjB
      by_cases hj0 : j = 0
      · subst j
        have hzero : rescaledOrbit c r (fun _ => 0) i = 0 := by simp [rescaledOrbit, a]
        rw [hzero] at hjB
        exact (hB hjB).2 rfl
      · exact hav j (by omega) (hj.le.trans hli.2) (ball_subset_closedBall hjB)
    by_cases h : (ball p R ∩ A).Nonempty
    · obtain ⟨x, hxB, _, d, hd, hdx⟩ := h
      exact Or.inl ⟨hp, propagate_on_disk hc (fun i => (hr.1 i).ne') ha
        hxB (mem_ball_self hd) hdx p (mem_ball_self hR)⟩
    · refine Or.inr (mem_interior_iff_mem_nhds.mpr ?_)
      exact mem_of_superset (ball_mem_nhds p hR) fun w hw hwa => h ⟨w, hw, hwa⟩
  have hdisjA : Disjoint A (interior Aᶜ) :=
    disjoint_compl_right.mono_right interior_subset
  let P := ball (0 : ℂ) δ \ ({0} : Set ℂ)
  have hPX : P ⊆ X := fun w hw => ⟨hballΩ hw.1, hw.2⟩
  -- On the punctured disk, one point of convergence would give convergence
  -- on a full circle and force a zero of an iterate by Rouché.
  have hPA : Disjoint P A := by
    by_contra hdisj
    have hmeets : (P ∩ A).Nonempty := not_disjoint_iff_nonempty_inter.mp hdisj
    have hsub := (punctured_ball_preconnected hδ).subset_left_of_subset_union hA
      isOpen_interior hdisjA (hPX.trans hsep) hmeets
    let R := δ / 2
    have hR : 0 < R := half_pos hδ
    have hKA : sphere (0 : ℂ) R ⊆ A := by
      intro w hw
      have hw' : ‖w‖ = R := by simpa [mem_sphere] using hw
      exact hsub ⟨by simpa only [mem_ball, dist_zero_right, hw'] using (half_lt_self hδ : R < δ),
        fun he => by have : w = 0 := he; subst w; simp at hw'; exact hR.ne' hw'.symm⟩
    have hunif := locally_identity_on_compact hA (isCompact_sphere 0 R) hKA
      (fun w hw => hw.2)
    have hsmall := Metric.tendstoUniformlyOn_iff.mp hunif R hR
    obtain ⟨i, hsmalli, hli⟩ := (hsmall.and hl).exists
    have hzero (w : ℂ) : F i w ≠ 0 :=
      div_ne_zero (iterate_ne_zero hc hli.1 _) (Complex.ofReal_ne_zero.mpr (hr.1 i).ne')
    obtain ⟨_, s, t, hst, htt, hsum⟩ :=
      D12Complex.Rouche.circle univ 0 R id (F i) hR (holomorphic_id_on isOpen_univ)
        ⟨isOpen_univ, fun w _ => rescaled_entire c r l i w⟩ (subset_univ _) (by
        intro w hw
        simpa only [dist_eq_norm, id_eq, norm_sub_rev,
          show ‖w‖ = R by simpa [mem_sphere] using hw] using hsmalli w hw)
    have hs : s = {0} := by
      ext w
      simp only [hst, Finset.mem_singleton, id_eq]
      exact ⟨And.right, fun he => he ▸ ⟨mem_ball_self hR, rfl⟩⟩
    have ht : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => hzero w ((htt w).mp hw).2
    simp [hs, ht, analyticOrderNatAt] at hsum
  have hsepΩ : Ω ⊆ A ∪ interior Aᶜ := by
    intro w hw
    by_cases h : w = 0
    · subst w
      refine Or.inr (mem_interior_iff_mem_nhds.mpr ?_)
      refine mem_of_superset (ball_mem_nhds 0 hδ) fun w hw hwa => ?_
      exact Set.disjoint_left.mp hPA ⟨hw, hwa.1.2⟩ hwa
    · exact hsep ⟨hw, h⟩
  have hΩA := hΩconn.subset_left_of_subset_union hA isOpen_interior hdisjA hsepΩ
    (hAne.mono fun w hw => ⟨hw.1.1, hw⟩)
  exact (hΩA (hballΩ (mem_ball_self hδ))).1.2 rfl

end YeChenExp
