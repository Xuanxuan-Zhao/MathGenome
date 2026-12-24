import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiExitShift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPatches
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.RingMetric

open Set Filter Metric Function
open scoped Topology

noncomputable section

namespace YeChenII

open HiExitShiftSpec
open private sourceRadius_pos sourceRadius_tendsto level_mem_family iterate_maps_level
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
open private rescaledKernel_domain plane_holomorphic_analytic prefix_holomorphic
  terminalChart_injective full_prefix_limit rescaled_prefix_link derivative_regular_degree
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
open private eventually_mapsTo_compact from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open D12Complex (sphereCoordinate)

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}

private theorem kernel_radius_bound (hK : HasRescaledKernel h)
    (hc : ∀ᶠ n in freeFilter u,
      (h.levels.history n).source ∈ (sphereCoordinate h.sourceCoord).source) :
    IsPlaneHyperbolic h.kernel ∧ ∃ l > (0 : ℝ),
      ∀ z ∈ h.kernel, l * planeCoveringRadius h.kernel z ≤ infDist z (frontier h.kernel) := by
  let : (freeFilter u).NeBot := u.val.neBot
  let U := fun n => HiSourceCompactSpec.sourceLevel (h.levels.history n)
  let x := fun n => (h.levels.history n).source
  let s := fun n => HiSourceCompactSpec.sourceRadius (h.levels.history n)
  let E := h.complementLimit
  let Q := fun n => KerneldefsSpec.scaledComplement h.sourceCoord h.sourcePhase (x n) (s n) (U n)
  let ε := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hhaus : KerneldefsSpec.TendstoSphericalHausdorff (freeFilter u) Q E := by
    simpa [Q, U, s, x, E, HiSourceCompactSpec.sourceRadius, HiSourceCompactSpec.sourceLevel,
      HiRescaledSpec.RescaledHistory.sourceScale, HiLevelSequenceSpec.LevelHistory.radius,
      HiLevelSequenceSpec.LevelHistory.mark, RatdefsSpec.ratIterate] using hK.2.2
  have hn (k : ℕ) : ∃ n, x n ∈ (sphereCoordinate h.sourceCoord).source ∧ dist (s n) 0 < ε k ∧
      (∀ a ∈ Q n, ∃ b ∈ E, sphericalDist a b < ε k) ∧
      (∀ b ∈ E, ∃ a ∈ Q n, sphericalDist b a < ε k) :=
    (hc.and (((Metric.tendsto_nhds.mp (sourceRadius_tendsto h.levels)) _ (hε k)).and
      (hhaus _ (hε k)))).exists
  choose τ hτ using hn
  have hs : Tendsto (s ∘ τ) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [hε₀.eventually_lt_const he] with k hk
    exact (hτ k).2.1.trans hk
  have hQ : KerneldefsSpec.TendstoSphericalHausdorff atTop (Q ∘ τ) E := by
    intro e he
    filter_upwards [hε₀.eventually_lt_const he] with k hk
    constructor
    · intro a ha
      obtain ⟨b, hb, hab⟩ := (hτ k).2.2.1 a ha
      exact ⟨b, hb, hab.trans hk⟩
    · intro b hb
      obtain ⟨a, ha, hba⟩ := (hτ k).2.2.2 b hb
      exact ⟨a, ha, hba.trans hk⟩
  obtain ⟨⟨σ, hσ, ht⟩, l, b, hl, hb, hbds⟩ := h.levels.uniform_thickness
  have hm (k : ℕ) := level_mem_family h.levels (τ k) (h.levels.history (τ k)).length
  have hfamily : IsUniformlyThick (range (U ∘ τ)) := by
    refine ⟨⟨σ, hσ, ?_⟩, l, b, hl, hb, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact ht _ (hm k)
    · rintro _ ⟨k, rfl⟩
      exact hbds _ (hm k)
  have hsc : KernelDistanceSpec.PointedScales (U ∘ τ) (x ∘ τ) (s ∘ τ)
      (fun _ => h.sourceCoord) :=
    ⟨hfamily, fun k => ⟨(h.levels.history (τ k)).source_mem_level, (hτ k).1,
      sourceRadius_pos h.levels (τ k)⟩, hs, 1, 1, one_pos, one_pos,
      Eventually.of_forall fun _ => by simp [U, x, s, HiSourceCompactSpec.sourceRadius]⟩
  have hlimit := pointedLimits (U ∘ τ) (x ∘ τ) (s ∘ τ) (fun _ => h.sourceCoord)
    (fun _ => h.sourcePhase) E hsc hK.1 hQ
  exact ⟨hlimit.2.2.1, l, hl, fun z hz =>
    (hlimit.2.2.2.2.2 l b hl hb (fun k => (hbds _ (hm k)).2) z hz).1⟩

theorem rescaledKernel_compl_noIsolated : rescaledKernel_compl_noIsolated_type := by
  intro d f u h hK hc y hy r hr
  obtain ⟨hB, l, hl, hbound⟩ := kernel_radius_bound hK hc
  by_contra! hno
  have hpunct : {w : ℂ | 0 < ‖w - y‖ ∧ ‖w - y‖ < r} ⊆ h.kernel := by
    intro w hw
    by_contra hwB
    exact hno w hwB (sub_ne_zero.mp (norm_pos_iff.mp hw.1))
      (by simpa [DiskSpec.disk, Metric.mem_ball, dist_eq_norm] using hw.2)
  have ho : IsOpen h.kernel := (isDomain_pointedKernel h.complementLimit hK.1 hK.2.1).2.1
  have hycl : y ∈ closure h.kernel := by
    have hsub : ball y r \ {y} ⊆ h.kernel := by
      intro w hw
      exact hpunct ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hw.2),
        by simpa [Metric.mem_ball, dist_eq_norm] using hw.1⟩
    apply closure_mono hsub
    apply Metric.mem_closure_iff.mpr
    intro e he
    let v := min r e / 2
    have hv : 0 < v := half_pos (lt_min hr he)
    have hvmin : v < min r e := half_lt_self (lt_min hr he)
    let w := y + (v : ℂ)
    have hd : dist y w = v := by
      rw [dist_comm, dist_eq_norm]
      simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
    refine ⟨w, ⟨?_, ?_⟩, hd.trans_lt (hvmin.trans_le (min_le_right _ _))⟩
    · rw [Metric.mem_ball, dist_comm, hd]
      exact hvmin.trans_le (min_le_left _ _)
    · intro hw
      have heq := mem_singleton_iff.mp hw
      rw [heq, dist_self] at hd
      exact hv.ne' hd.symm
  have hyfront : y ∈ frontier h.kernel := ⟨hycl, by simpa [ho.interior_eq] using hy⟩
  let t := r / Real.exp (1 / l + 1)
  have ht : 0 < t := div_pos hr (Real.exp_pos _)
  have htr : t < r := (div_lt_iff₀ (Real.exp_pos _)).mpr
    (lt_mul_of_one_lt_right hr (Real.one_lt_exp_iff.mpr (by positivity)))
  let z := y + (t : ℂ)
  have hz : ‖z - y‖ = t := by simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hzp : z ∈ {w : ℂ | 0 < ‖w - y‖ ∧ ‖w - y‖ < r} := by
    exact ⟨hz.symm ▸ ht, hz.symm ▸ htr⟩
  have hmono := coveringRadius_mono (M := .plane) (puncturedDisk_isPlaneHyperbolic y r)
    hB hpunct z
  change CoverdefsSpec.planeCoveringRadius _ z ≤ CoverdefsSpec.planeCoveringRadius _ z at hmono
  rw [puncturedDiskCoveringRadius hzp.1 hzp.2, hz] at hmono
  have hlog : Real.log (r / t) = 1 / l + 1 := by
    have he : r / t = Real.exp (1 / l + 1) := by
      dsimp [t]
      field_simp
    rw [he, Real.log_exp]
  rw [hlog] at hmono
  have hf := (mul_le_mul_of_nonneg_left hmono hl.le).trans
    ((hbound z (hpunct hzp)).trans (infDist_le_dist_of_mem hyfront))
  rw [dist_eq_norm, hz] at hf
  have hg : l * (2 * t * (1 / l + 1)) = t * (2 + 2 * l) := by field_simp
  rw [hg] at hf
  nlinarith [mul_pos ht hl]

/-- Stop a path in an open ambient set at its first visit to a closed complement. -/
private theorem path_first_exit {B D : Set ℂ} (hB : IsOpen B)
    {x w : ℂ} (hx : x ∈ B) (hw : w ∉ B)
    (q : Path x w) (hq : ∀ t, q t ∈ D) :
    ∃ y ∈ frontier B, ∃ p : Path x y, (∀ t, p t ∈ D) ∧
      ∀ t : unitInterval, t < 1 → p t ∈ B := by
  let E := Icc (0 : ℝ) 1 ∩ q.extend ⁻¹' Bᶜ
  have hE : IsCompact E := isCompact_Icc.inter_right (hB.isClosed_compl.preimage q.continuous_extend)
  have h1 : 1 ∈ E := ⟨right_mem_Icc.mpr zero_le_one, by simpa [q.extend_one] using hw⟩
  obtain ⟨τ, hτ, hle⟩ := hE.exists_isLeast ⟨1, h1⟩
  have hτpos : 0 < τ := by
    refine lt_of_le_of_ne hτ.1.1 ?_
    rintro rfl
    exact hτ.2 (by simpa using hx)
  have hbefore : ∀ s ∈ Ico 0 τ, q.extend s ∈ B := by
    intro s hs
    by_contra hsB
    exact hs.2.not_ge (hle ⟨⟨hs.1, hs.2.le.trans hτ.1.2⟩, hsB⟩)
  let y := q.extend τ
  have hycl : y ∈ closure B := by
    apply closure_mono (image_subset_iff.mpr hbefore)
      (image_closure_subset_closure_image q.continuous_extend (mem_image_of_mem _ ?_))
    rw [closure_Ico hτpos.ne]
    exact right_mem_Icc.mpr hτpos.le
  let p : Path x y :=
    { toFun := fun t => q.extend ((t : ℝ) * τ)
      continuous_toFun := q.continuous_extend.comp (by fun_prop)
      source' := by simp
      target' := by simp [y] }
  refine ⟨y, ⟨hycl, by simpa [hB.interior_eq] using hτ.2⟩, p, ?_, ?_⟩
  · intro t
    exact hq (Set.projIcc 0 1 zero_le_one ((t : ℝ) * τ))
  · intro t ht
    exact hbefore _ ⟨mul_nonneg t.2.1 hτpos.le,
      by simpa using mul_lt_mul_of_pos_right (show (t : ℝ) < 1 from ht) hτpos⟩

private theorem restricted_prefix_convergence (hh : HasRescaledHistory h)
    {C : Set ℂ} (ho : IsOpen C) (hsub : C ⊆ h.kernel)
    (k : RescaledLagSequence h) {G : ℂ → ℂ}
    (hc : TendstoLocallyUniformlyOn (freeFilter u) dist
      (fun n => h.prefixDomain (k.val n) n) (fun n => h.prefix (k.val n) n) h.kernel G) :
    CompactConvergenceSpec.HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun n => h.prefixDomain (k.val n) n) (fun n => h.prefix (k.val n) n) C G :=
  ⟨ho, (terminalChart_injective hh).mono fun _ hn => prefix_holomorphic _ hn,
    ⟨fun K hK hKC => hc.1 K hK (hKC.trans hsub),
      fun K hK hKC e he => hc.2 K hK (hKC.trans hsub) e he⟩⟩

private theorem positive_exit_shift
    (hh : HasRescaledHistory h) {j : RescaledLag h} {G : ℂ → ℂ}
    (hG : HasRescaledPrefixLimit j G) {C : Set ℂ} {α : ℝ}
    (ho : IsOpen C) (hCB : C ⊆ h.kernel) (hFC : MapsTo h.F C (disk 0 α))
    {z : ℂ} (hz : z ∈ C) (hzreg : deriv G z ≠ 0) :
    ∃ s > (0 : ℝ), ∃ k : RescaledLagSequence h, Quotient.mk _ k = j ∧
      ∀ᶠ n in freeFilter u,
        h.terminalChart n '' disk (G z) s ⊆ (h.levels.history n).level (k.val n) ∧
        MapsTo (ratIterate f (k.val n)) (h.terminalChart n '' disk (G z) s)
          (h.terminalChart n '' disk 0 α) := by
  let : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨hG, k, hk, hconv⟩ := hG
  have hgC := restricted_prefix_convergence hh ho hCB k hconv
  have hfC := restricted_prefix_convergence hh ho hCB
    (⟨fun _ => 0, Eventually.of_forall fun _ => Nat.zero_le _⟩ : RescaledLagSequence h)
    (full_prefix_limit hh)
  have hGn : GermSpec.ComponentwiseNonconstant C G := by
    intro x hx he
    have hope : IsOpen (connectedComponentIn C x) := ho.connectedComponentIn
    have he' : G =ᶠ[𝓝 x] fun _ => G x :=
      Filter.eventually_of_mem (hope.mem_nhds (mem_connectedComponentIn hx)) he
    have heB := (plane_holomorphic_analytic hG).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (rescaledKernel_domain hh).2.isPreconnected (hCB hx) he'
    apply hzreg
    have hez : G =ᶠ[𝓝 z] fun _ => G x :=
      Filter.eventually_of_mem ((rescaledKernel_domain hh).1.mem_nhds (hCB hz)) heB
    rw [hez.deriv_eq]
    simp
  have hdeg := derivative_regular_degree (holomorphicLimit hgC)
    hGn hz hzreg
  obtain ⟨r, s, hr, hs, hclosed, _, _, hinv, _⟩ :=
    regularInverseGermConvergence (M := .plane) (N := .plane) () () hgC hz trivial trivial hdeg
  have hclosedC : closedBall z r ⊆ C := fun w hw => (hclosed hw).2.1
  have hsrc := eventuallyContainsCompacts_pointedKernel hh.2.2.2.1.1
    hh.2.2.2.1.2.1 hh.2.2.2.1.2.2 _ (isCompact_closedBall z r) (hclosedC.trans hCB)
  have hmap := eventually_mapsTo_compact hfC (isOpen_ball : IsOpen (disk 0 α)) hFC
    (isCompact_closedBall z r) hclosedC
  have hfull := (full_prefix_limit hh).1 _ (isCompact_closedBall z r) (hclosedC.trans hCB)
  refine ⟨s, hs, k, hk, ?_⟩
  filter_upwards [hinv, hsrc, hmap, hfull, k.property] with n hn hsource hmapn hfn hjn
  have lift (v : ℂ) (hv : v ∈ disk (G z) s) :
      ∃ w ∈ closedBall z r, w ∈ h.prefixDomain (k.val n) n ∧ h.prefix (k.val n) n w = v := by
    obtain ⟨w, hw, hwv⟩ := hn.2.2 hv
    exact ⟨w, ball_subset_closedBall hw, (hn.1 (ball_subset_closedBall hw)).2.1, hwv⟩
  constructor
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hd, hval⟩ := lift v hv
    rw [← hval, rescaled_prefix_link hd]
    apply iterate_maps_level (h.levels.history n) hjn
    have hm := hsource hw
    rwa [← scaledDomain_eq_planeComplement] at hm
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hd, hval⟩ := lift v hv
    refine ⟨h.prefix 0 n w, hmapn hw, ?_⟩
    rw [rescaled_prefix_link (hfn hw), ← hval, rescaled_prefix_link hd]
    let N := (h.levels.history n).length
    let jₙ := k.val n
    change (f.val^[N - 0]) (h.sourceChart n w) =
      (f.val^[jₙ]) ((f.val^[N - jₙ]) (h.sourceChart n w))
    rw [Nat.sub_zero, ← Function.iterate_add_apply, Nat.add_sub_of_le hjn]

theorem rescaledLocalRelation_exitShift : rescaledLocalRelation_exitShift_type := by
  intro d f u h j V T α hh hα hrel C a b ha hT hVC hTC L Li hexit
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hLiL (z : ℂ) : Li (L z) = z := by
    dsimp [L, Li]
    simp [haC]
  have hLLi (z : ℂ) : L (Li z) = z := by
    dsimp [L, Li]
    field_simp
    exact sub_add_cancel z b
  have hLimg (P : Set ℂ) : L '' P = Li ⁻¹' P := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [mem_preimage, hLiL] using hw
    · intro hz
      exact ⟨Li z, hz, hLLi z⟩
  have hLic : Continuous Li := by dsimp [Li]; fun_prop
  have hLc : Continuous L := by dsimp [L]; fun_prop
  have hLiD (w : ℂ) : HasDerivAt Li (1 / (a : ℂ)) w := by
    simpa [Li] using ((hasDerivAt_id w).sub_const b).div_const (a : ℂ)
  obtain ⟨⟨v, r, hr, rfl⟩, hVB, _, hTreg, G, hG, heq⟩ := hrel
  have hv : v ∈ disk v r := mem_ball_self hr
  have hB := rescaledKernel_domain hh
  have hF := plane_holomorphic_analytic hh.2.2.2.2.2.2.1.1
  have hGa := plane_holomorphic_analytic hG.1
  have hC : IsOpen C ∧ IsPreconnected C ∧ C ⊆ h.kernel := by
    dsimp [C]
    cases he : h.terminal with
    | positiveScale =>
      have ho : IsOpen (h.kernel ∩ h.F ⁻¹' disk 0 α) :=
        hF.continuousOn.isOpen_inter_preimage hB.1 isOpen_ball
      exact ⟨ho.connectedComponentIn, isPreconnected_connectedComponentIn,
        (connectedComponentIn_subset _ _).trans inter_subset_left⟩
    | smallerScale => exact ⟨hB.1, hB.2.isPreconnected, Subset.rfl⟩
  let U := L '' C
  have hUo : IsOpen U := by rw [show U = Li ⁻¹' C from hLimg C]; exact hC.1.preimage hLic
  have hUc : IsPreconnected U := hC.2.1.image L hLc.continuousOn
  have hHU : AnalyticOnNhd ℂ (G ∘ Li) U := by
    intro w hw
    have hwC : Li w ∈ C := by rwa [show U = Li ⁻¹' C from hLimg C] at hw
    have hLiA : AnalyticAt ℂ Li w := by
      dsimp [Li]
      exact (analyticAt_id.sub analyticAt_const).div_const
    exact (hGa _ (hC.2.2 hwC)).comp hLiA
  have hTU : T '' disk v r = L '' disk v r := Set.image_congr hT
  let x := T v
  have hxV : x ∈ T '' disk v r := mem_image_of_mem T hv
  have hxB : x ∈ h.kernel := (hTreg hv).1
  have hxU : x ∈ U := by
    change T v ∈ U
    rw [hT hv]
    exact mem_image_of_mem L (hVC hv)
  have hloc : G ∘ Li =ᶠ[𝓝 x] h.F := by
    have ho : IsOpen (T '' disk v r) := by rw [hTU, hLimg]; exact isOpen_ball.preimage hLic
    filter_upwards [ho.mem_nhds hxV] with w hw
    obtain ⟨q, hq, rfl⟩ := hw
    change G (Li (T q)) = h.F (T q)
    rw [hT hq, hLiL, heq hq, Function.comp_apply, hT hq]
  have hxreg : deriv (G ∘ Li) x ≠ 0 := by
    rw [hloc.deriv_eq]
    exact (hTreg hv).2
  let E := {w ∈ U | deriv (G ∘ Li) w = 0}
  have hEo : IsOpen (U \ E) := by
    have he : U \ E = U ∩ (deriv (G ∘ Li)) ⁻¹' ({0} : Set ℂ)ᶜ := by
      ext w
      simp [E]
    rw [he]
    exact hHU.deriv.continuousOn.isOpen_inter_preimage hUo isClosed_singleton.isOpen_compl
  have hEiso (z : ℂ) (hz : z ∈ E) : ∃ s > 0, ball z s ∩ E ⊆ {z} := by
    have hne : ∀ᶠ w in 𝓝[≠] z, deriv (G ∘ Li) w ≠ 0 :=
      not_frequently.mp fun hf => hxreg
        (hHU.deriv.eqOn_zero_of_preconnected_of_frequently_eq_zero hUc hz.1 hf hxU)
    rw [eventually_nhdsWithin_iff] at hne
    obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hne
    refine ⟨s, hs, fun w hw => mem_singleton_iff.mpr ?_⟩
    by_contra hne
    exact hsub hw.1 hne hw.2.2
  obtain ⟨z, hzU, hzB⟩ := hexit
  obtain ⟨_, _, _, hc⟩ := hh.2.2.1
  have hc' : ∀ᶠ n in freeFilter u,
      (h.levels.history n).source ∈ (sphereCoordinate h.sourceCoord).source :=
    hc.mono fun _ hn => hn.1
  obtain ⟨w, hwD, hwB⟩ : ∃ w ∈ U \ E, w ∉ h.kernel := by
    by_cases hzE : z ∈ E
    · obtain ⟨s, hs, hsub⟩ := hEiso z hzE
      obtain ⟨t, ht, htU⟩ := Metric.isOpen_iff.mp hUo z hzU
      obtain ⟨w, hwB, hwz, hw⟩ := rescaledKernel_compl_noIsolated hh.2.2.2.1 hc'
        z hzB (min s t) (lt_min hs ht)
      have hw' : dist w z < min s t := hw
      refine ⟨w, ⟨htU (hw'.trans_le (min_le_right _ _)), ?_⟩, hwB⟩
      intro hwE
      exact hwz (hsub ⟨hw'.trans_le (min_le_left _ _), hwE⟩)
    · exact ⟨z, ⟨hzU, hzE⟩, hzB⟩
  have hxD : x ∈ U \ E := ⟨hxU, fun hxE => hxreg hxE.2⟩
  obtain ⟨q, hq⟩ := joinedIn_diff_discrete ⟨⟨x, hxU⟩, hUo, hUc⟩
    (fun _ he => he.1) hEo hEiso x hxD w hwD
  obtain ⟨y, hy, p, hp, hbefore⟩ := path_first_exit hB.1 hxB hwB q hq
  let O := connectedComponentIn (h.kernel ∩ U) x
  have hO := connectedComponentIn_subset (h.kernel ∩ U) x
  have hident : EqOn h.F (G ∘ Li) O :=
    (hF.mono (hO.trans inter_subset_left)).eqOn_of_preconnected_of_eventuallyEq
      (hHU.mono (hO.trans inter_subset_right)) isPreconnected_connectedComponentIn
      (mem_connectedComponentIn ⟨hxB, hxU⟩) hloc.symm
  refine ⟨G, hG, heq, x, hxV, y, hy, p, fun t => ⟨(hp t).1, ?_⟩,
    hbefore, hident, ?_⟩
  · exact fun ht => (hp t).2 ⟨(hp t).1, ht⟩
  · intro he
    have hyU : y ∈ U := by simpa using (hp 1).1
    have hyC : Li y ∈ C := by rwa [show U = Li ⁻¹' C from hLimg C] at hyU
    have hyder : deriv G (Li y) ≠ 0 := by
      intro hzero
      have hcomp := ((hGa _ (hC.2.2 hyC)).differentiableAt.hasDerivAt.comp y (hLiD y)).deriv
      rw [hzero, zero_mul] at hcomp
      exact (hp 1).2 ⟨(hp 1).1, by simpa using hcomp⟩
    have hmaps : MapsTo h.F C (disk 0 α) := by
      intro z hz
      have hz' : z ∈ h.positiveComponent α := by simpa [C, he] using hz
      exact (connectedComponentIn_subset _ _ hz').2
    exact positive_exit_shift hh hG hC.1 hC.2.2 hmaps hyC hyder

end YeChenII
