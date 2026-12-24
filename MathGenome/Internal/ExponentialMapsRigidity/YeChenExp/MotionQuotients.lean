import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MotionQuotients
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicMotion
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal

noncomputable section

open D12Complex Filter Metric Set
open D12Complex.SphericalLimits

namespace YeChenExp

open Specs.YeChenExp.MotionQuotients

abbrev motionQuotient := Specs.YeChenExp.MotionQuotients.motionQuotient
abbrev motionVelocity := Specs.YeChenExp.MotionQuotients.motionVelocity

theorem exists_periodicMotion {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hclosure : closure (ball a r) ⊆ ({0} : Set ℂ)ᶜ)
    (hrep : ∀ param ∈ ball a r, ∀ n z, PeriodicPoint param n z → Repelling param n z)
    {param₀ : ℂ} (hbase : param₀ ∈ ball a r) :
    ∃ h, IsPeriodicMotion (ball a r) param₀ h := by
  obtain ⟨h, _, hhol, hbij, _⟩ := periodicMotion a r hr hclosure hrep param₀ hbase
  exact ⟨h, hhol, hbij⟩

theorem motionQuotient_holomorphic_omits : motionQuotient_holomorphic_omits_type := by
  intro U param₀ h hm b c d htriple
  obtain ⟨hb, hc, hd, hcb, hdb, hdc⟩ := htriple
  obtain ⟨hb₀, hbhol⟩ := hm.1 b hb
  obtain ⟨hc₀, hchol⟩ := hm.1 c hc
  obtain ⟨hd₀, hdhol⟩ := hm.1 d hd
  have hden (param : ℂ) (hp : param ∈ U) : h param c - h param b ≠ 0 :=
    sub_ne_zero.mpr fun heq => hcb ((hm.2 param hp).injOn hc hb heq)
  refine ⟨⟨hbhol.1, fun param hp =>
    ((hdhol.2 param hp).sub (hbhol.2 param hp)).div
      ((hchol.2 param hp).sub (hbhol.2 param hp)) (hden param hp)⟩, ?_, ?_⟩
  · intro param hp
    change (h param d - h param b) / (h param c - h param b) ≠ 0 ∧
      (h param d - h param b) / (h param c - h param b) ≠ 1
    refine ⟨div_ne_zero (sub_ne_zero.mpr fun heq =>
      hdb ((hm.2 param hp).injOn hd hb heq)) (hden param hp), ?_⟩
    intro heq
    have heq' := (div_eq_iff (hden param hp)).mp heq
    rw [one_mul] at heq'
    exact hdc ((hm.2 param hp).injOn hd hc (sub_left_inj.mp heq'))
  · change (h param₀ d - h param₀ b) / (h param₀ c - h param₀ b) = _
    rw [hb₀, hc₀, hd₀]

private theorem parameterBall_domain {a : ℂ} {r : ℝ} {param₀ : ℂ}
    (hbase : param₀ ∈ ball a r) : IsDomain (ball a r) :=
  ⟨⟨param₀, hbase⟩, isOpen_ball, isPreconnected_ball⟩

private def motionQuotientFamily (param₀ : ℂ) (h : ℂ → ℂ → ℂ) : Set (ℂ → ℂ) :=
  {q | ∃ b c d, DistinctPeriodicTriple param₀ b c d ∧ q = motionQuotient h b c d}

private theorem motionQuotientFamily_holomorphic {U : Set ℂ} {param₀ : ℂ}
    {h : ℂ → ℂ → ℂ} (hm : IsPeriodicMotion U param₀ h) :
    ∀ q ∈ motionQuotientFamily param₀ h, HolomorphicOn U q := by
  rintro q ⟨b, c, d, htriple, rfl⟩
  exact (motionQuotient_holomorphic_omits U param₀ h hm b c d htriple).1

private theorem motionQuotientFamily_omits {U : Set ℂ} {param₀ : ℂ}
    {h : ℂ → ℂ → ℂ} (hm : IsPeriodicMotion U param₀ h) :
    ∀ q ∈ motionQuotientFamily param₀ h, ∀ param ∈ U, q param ≠ 0 ∧ q param ≠ 1 := by
  rintro q ⟨b, c, d, htriple, rfl⟩
  exact (motionQuotient_holomorphic_omits U param₀ h hm b c d htriple).2.1

private theorem motionQuotientFamily_normal {U : Set ℂ} {param₀ : ℂ}
    {h : ℂ → ℂ → ℂ} (hU : IsDomain U) (hm : IsPeriodicMotion U param₀ h) :
    NormalOn U (motionQuotientFamily param₀ h) :=
  normal_of_omits_two U _ 0 1 hU zero_ne_one
    (motionQuotientFamily_holomorphic hm) (motionQuotientFamily_omits hm)

/-- A bound at the base excludes the identically infinite subsequential limit. -/
private theorem normal_finite_subsequence {U : Set ℂ} {𝓕 : Set (ℂ → ℂ)}
    {param₀ : ℂ} (hU : IsDomain U) (hbase : param₀ ∈ U)
    (hh : ∀ q ∈ 𝓕, HolomorphicOn U q) (hn : NormalOn U 𝓕)
    (q : ℕ → ℂ → ℂ) (hq : ∀ n, q n ∈ 𝓕) {M : ℝ}
    (hbounded : ∀ᶠ n in atTop, ‖q n param₀‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (F : ℂ → RiemannSphere), StrictMono φ ∧
      SphericalLocallyUniformOn (fun n => sphereFinite ∘ q (φ n)) F U ∧
      (∀ z ∈ U, F z ≠ sphereInfty) ∧ HolomorphicOn U (scalarFinitePart F) ∧
      TendstoLocallyUniformlyOn (q ∘ φ) (scalarFinitePart F) atTop U := by
  obtain ⟨φ, F, hφ, hconv, hfinite | hinfty⟩ := normal_subsequence U 𝓕 hU hh hn q hq
  · exact ⟨φ, F, hφ, hconv, hfinite⟩
  · exfalso
    have hε : 0 < 1 / Real.sqrt (1 + M ^ 2) := by positivity
    have hclose := hconv {param₀} isCompact_singleton (singleton_subset_iff.mpr hbase) _ hε
    have hb := hφ.tendsto_atTop.eventually hbounded
    obtain ⟨n, hn, hbn⟩ := (hclose.and hb).exists
    have hdist := hn param₀ (mem_singleton _)
    rw [hinfty hbase] at hdist
    change Chordal.chordal sphereInfty (sphereFinite (q (φ n) param₀)) < _ at hdist
    rw [(Chordal.chordal_infty.2 _).2] at hdist
    have hsq : ‖q (φ n) param₀‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbn _
    exact (not_lt_of_ge (one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (add_le_add_right hsq 1)))) hdist

private theorem normal_compact_upper_bound {U : Set ℂ} {𝓕 : Set (ℂ → ℂ)}
    {param₀ : ℂ} (hU : IsDomain U) (hbase : param₀ ∈ U)
    (hh : ∀ q ∈ 𝓕, HolomorphicOn U q) (hn : NormalOn U 𝓕)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) (M : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ q ∈ 𝓕, ‖q param₀‖ ≤ M → ∀ z ∈ K, ‖q z‖ ≤ B := by
  by_contra! hfail
  have bad (n : ℕ) : ∃ q ∈ 𝓕, ‖q param₀‖ ≤ M ∧ ∃ z ∈ K, (n : ℝ) + 1 < ‖q z‖ :=
    hfail ((n : ℝ) + 1) (by positivity)
  choose q hq hbaseBound z hz hlarge using bad
  obtain ⟨φ, F, hφ, _, _, hF, hconv⟩ :=
    normal_finite_subsequence hU hbase hh hn q hq (Eventually.of_forall hbaseBound)
  have hcont : ContinuousOn (scalarFinitePart F) K :=
    fun w hw => (hF.2 w (hKU hw)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hcont.norm).bddAbove
  have hnear := Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU.2.1).mp hconv K hKU hK) 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
  obtain ⟨k, hk⟩ := exists_nat_gt B
  let n := max N k
  have he := hN n (le_max_left _ _) (z (φ n)) (hz (φ n))
  have hle : B < (φ n : ℝ) :=
    hk.trans_le (Nat.cast_le.mpr ((le_max_right N k).trans (hφ.id_le n)))
  have hnorm := hB (mem_image_of_mem (fun w => ‖scalarFinitePart F w‖) (hz (φ n)))
  have htriangle := norm_le_norm_add_norm_sub (scalarFinitePart F (z (φ n))) (q (φ n) (z (φ n)))
  rw [dist_eq_norm] at he
  change ‖scalarFinitePart F (z (φ n)) - q (φ n) (z (φ n))‖ < 1 at he
  linarith [hlarge (φ n)]

theorem motionQuotient_bounds : motionQuotient_bounds_type := by
  intro a r param₀ h
  dsimp only
  intro hbase hm K hK hKU m M hmpos _
  have hU := parameterBall_domain hbase
  have upper := normal_compact_upper_bound hU hbase (motionQuotientFamily_holomorphic hm)
    (motionQuotientFamily_normal hU hm) hK hKU
  obtain ⟨B, _, hB⟩ := upper M
  obtain ⟨A, hApos, hA⟩ := upper m⁻¹
  refine ⟨A⁻¹, B, inv_pos.mpr hApos, ?_⟩
  intro b c d htriple hratio param hp
  have hswap : DistinctPeriodicTriple param₀ b d c := by
    obtain ⟨hb, hc, hd, hcb, hdb, hdc⟩ := htriple
    exact ⟨hb, hd, hc, hdb, hcb, hdc.symm⟩
  have inv_ratio (s t : ℂ) : ‖t / s‖⁻¹ = ‖s / t‖ := by
    rw [← norm_inv, inv_div]
  have hsub := (motionQuotient_holomorphic_omits _ _ _ hm b c d htriple).2
  have hsub' := (motionQuotient_holomorphic_omits _ _ _ hm b d c hswap).2
  have hrecip : ‖motionQuotient h b d c param₀‖ ≤ m⁻¹ := by
    rw [show motionQuotient h b d c param₀ = (c - b) / (d - b) from hsub'.2, ← inv_ratio]
    exact inv_anti₀ hmpos hratio.1
  have hlower := hA _ ⟨b, d, c, hswap, rfl⟩ hrecip param hp
  change ‖(h param c - h param b) / (h param d - h param b)‖ ≤ A at hlower
  rw [← inv_ratio] at hlower
  have hpos : 0 < ‖motionQuotient h b c d param‖ :=
    norm_pos_iff.mpr (hsub.1 param (hKU hp)).1
  have hupper : ‖motionQuotient h b c d param₀‖ ≤ M := by
    simpa only [motionQuotient, hsub.2] using hratio.2
  refine ⟨?_, hB _ ⟨b, c, d, htriple, rfl⟩ hupper param hp⟩
  change ‖motionQuotient h b c d param‖⁻¹ ≤ A at hlower
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hpos) hlower

private theorem omitting_tendsto_zero {U : Set ℂ} {𝓕 : Set (ℂ → ℂ)} {param₀ : ℂ}
    (hU : IsDomain U) (hbase : param₀ ∈ U) (hh : ∀ q ∈ 𝓕, HolomorphicOn U q)
    (hn : NormalOn U 𝓕) (homit : ∀ q ∈ 𝓕, ∀ param ∈ U, q param ≠ 0)
    (q : ℕ → ℂ → ℂ) (hq : ∀ n, q n ∈ 𝓕)
    (hzero : Tendsto (fun n => q n param₀) atTop (nhds 0)) :
    TendstoLocallyUniformlyOn q (fun _ => 0) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU.2.1]
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hfail
  simp only [eventually_atTop, not_exists, not_forall, not_lt] at hfail
  choose i hi w hw hfar using hfail
  have hi' : Tendsto i atTop atTop :=
    tendsto_atTop.mpr fun n => eventually_atTop.mpr ⟨n, fun m hm => hm.trans (hi m)⟩
  have hsmall : ∀ᶠ n in atTop, ‖q (i n) param₀‖ ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp (hzero.comp hi') 1 one_pos] with n hn
    exact le_of_lt (by simpa [dist_eq_norm] using hn)
  obtain ⟨φ, F, hφ, hlim, hfin, _, hconv⟩ :=
    normal_finite_subsequence hU hbase hh hn (q ∘ i) (fun n => hq (i n)) hsmall
  have hbaseZero : scalarFinitePart F param₀ = 0 :=
    tendsto_nhds_unique (hconv.tendsto_at hbase) (hzero.comp (hi'.comp hφ.tendsto_atTop))
  have hFbase : F param₀ = sphereFinite (0 : ℂ) := by
    rw [← hbaseZero]
    exact sphere_eq_finiteCoordinate_of_ne_infty (hfin param₀ hbase)
  have hFzero : EqOn F (fun _ => sphereFinite (0 : ℂ)) U := by
    rcases spherical_limit_omits U ((q ∘ i) ∘ φ) F 0 hU
      (fun n => hh _ (hq (i (φ n)))) hlim (fun n z hz => homit _ (hq _) z hz) with h | h
    · exact (h param₀ hbase hFbase).elim
    · exact h
  have hconvK := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU.2.1).mp hconv K hKU hK
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hconvK ε hε).exists
  have hclose := hn (w (φ n)) (hw (φ n))
  have hlimzero : scalarFinitePart F (w (φ n)) = 0 := by
    simp [scalarFinitePart, hFzero (hKU (hw (φ n)))]
  exact (not_lt_of_ge (hfar (φ n))) (by
    simpa only [hlimzero, Function.comp_apply] using hclose)

theorem motionQuotient_tendsto_zero : motionQuotient_tendsto_zero_type := by
  intro a r param₀ h
  dsimp only
  intro hbase hm b c d htriple hzero
  have hU := parameterBall_domain hbase
  apply omitting_tendsto_zero hU hbase (motionQuotientFamily_holomorphic hm)
    (motionQuotientFamily_normal hU hm) (fun q hq z hz =>
      (motionQuotientFamily_omits hm q hq z hz).1)
    (fun n => motionQuotient h (b n) (c n) (d n))
    (fun n => ⟨b n, c n, d n, htriple n, rfl⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sub_zero, (motionQuotient_holomorphic_omits _ _ _ hm _ _ _ (htriple _)).2.2]
    using hzero

private theorem motionQuotient_deriv {U : Set ℂ} {param₀ : ℂ} {h : ℂ → ℂ → ℂ}
    (hbase : param₀ ∈ U) (hm : IsPeriodicMotion U param₀ h)
    {b c d : ℂ} (htriple : DistinctPeriodicTriple param₀ b c d) :
    deriv (motionQuotient h b c d) param₀ =
      ((d - b) / (c - b)) *
        ((motionVelocity h param₀ d - motionVelocity h param₀ b) / (d - b) -
         (motionVelocity h param₀ c - motionVelocity h param₀ b) / (c - b)) := by
  obtain ⟨hb, hc, hd, hcb, hdb, _⟩ := htriple
  obtain ⟨hb₀, hbhol⟩ := hm.1 b hb
  obtain ⟨hc₀, hchol⟩ := hm.1 c hc
  obtain ⟨hd₀, hdhol⟩ := hm.1 d hd
  have hden : h param₀ c - h param₀ b ≠ 0 := by
    rw [hc₀, hb₀]
    exact sub_ne_zero.mpr hcb
  have hder := (((hdhol.2 param₀ hbase).hasDerivAt.sub
    (hbhol.2 param₀ hbase).hasDerivAt).div ((hchol.2 param₀ hbase).hasDerivAt.sub
    (hbhol.2 param₀ hbase).hasDerivAt) hden).deriv
  change deriv (motionQuotient h b c d) param₀ = _ at hder
  rw [hder]
  simp only [Pi.sub_apply, hb₀, hc₀, hd₀, motionVelocity, Specs.YeChenExp.MotionQuotients.motionVelocity]
  field_simp [sub_ne_zero.mpr hcb, sub_ne_zero.mpr hdb]


theorem motionVelocity_chord_bound : motionVelocity_chord_bound_type := by
  intro a r param₀ h
  dsimp only
  intro hbase hm m M hmpos hmM
  have hU := parameterBall_domain hbase
  obtain ⟨B, hB⟩ := (normal_iff_sphericalDeriv_bounded _ _ hU
    (motionQuotientFamily_holomorphic hm)).mp (motionQuotientFamily_normal hU hm)
    {param₀} isCompact_singleton (singleton_subset_iff.mpr hbase)
  have hM : 0 ≤ M := hmpos.le.trans hmM
  refine ⟨max B 1 * (1 + M ^ 2) / m, by positivity, ?_⟩
  intro b c d htriple hratio
  let q := motionQuotient h b c d
  have hq := hB q ⟨b, c, d, htriple, rfl⟩ param₀ (mem_singleton _)
  have hqbase : q param₀ = (d - b) / (c - b) :=
    (motionQuotient_holomorphic_omits _ _ _ hm _ _ _ htriple).2.2
  change ‖deriv q param₀‖ / (1 + ‖q param₀‖ ^ 2) ≤ B at hq
  have hder := (div_le_iff₀ (by positivity)).mp (hq.trans (le_max_left B 1))
  have hscale : 1 + ‖q param₀‖ ^ 2 ≤ 1 + M ^ 2 := by
    rw [hqbase]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hratio.2 _) _
  have hderBound := hder.trans (mul_le_mul_of_nonneg_left hscale
    (zero_le_one.trans (le_max_right B 1)))
  change ‖deriv (motionQuotient h b c d) param₀‖ ≤ _ at hderBound
  rw [motionQuotient_deriv hbase hm htriple, norm_mul] at hderBound
  apply (le_div_iff₀ hmpos).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hratio.1 (norm_nonneg _)).trans hderBound

end YeChenExp
