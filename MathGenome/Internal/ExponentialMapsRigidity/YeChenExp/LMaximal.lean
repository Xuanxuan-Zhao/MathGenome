import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LMaximal
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitial
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153
noncomputable section

open Filter Set Metric Function D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.LMaximal
open private rescaled_holomorphic from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInitial
open private sphereMetric sphere_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra

variable {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {D s t : ℕ → ℕ} {a : ℂ}

private theorem holomorphic_of_locallyUniform_identity {V : Set ℂ} (hV : IsOpen V)
    (h : TendstoLocallyUniformlyOn (rescaledIterate c r s) id (freeFilter U) V) :
    HolomorphicConvergesOn (freeFilter U) (fun _ => univ) V (rescaledIterate c r s) id :=
  ⟨⟨hV, fun _ _ => differentiableAt_id⟩,
    Eventually.of_forall fun n => rescaled_holomorphic c r s n isOpen_univ,
    fun _ hK hKV => ⟨Eventually.of_forall fun _ => subset_univ _,
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mp h _ hKV hK⟩⟩

private theorem locallyUniform_of_holomorphic {V : Set ℂ} {H : ℂ → ℂ}
    (h : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) V (rescaledIterate c r s) H) :
    TendstoLocallyUniformlyOn (rescaledIterate c r s) H (freeFilter U) V :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact h.1.1).mpr
    fun _ hKV hK => (h.2.2 hK hKV).2

private theorem subset_identity_set {V : Set ℂ} (hV : IsOpen V)
    (h : TendstoLocallyUniformlyOn (rescaledIterate c r s) id (freeFilter U) V) :
    V ⊆ identityConvergenceSet c U r s := by
  intro z hz
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hz)
  exact mem_sUnion_of_mem (mem_ball_self hρ) ⟨z, ρ, hρ, rfl, h.mono hsub⟩

private theorem candidate_base_subset (hD : a ∈ identityConvergenceSet c U r D)
    (hs : ReturnCandidate c U r D a s) :
    returnComponent c U r D a ⊆ returnComponent c U r s a :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hD) (subset_identity_set (returnComponent_isDomain hD).2.1 hs.2.2)

private theorem spherical_uniform {O : ℕ → Set ℂ} {V K : Set ℂ} {F : ℕ → ℂ → ℂ}
    {G : ℂ → Sphere} (hK : IsCompact K) (hKV : K ⊆ V)
    (h : Specs.YeChenExp.NormalUltra.SphericalCompactConvergesOn (freeFilter U)
      O V (fun n => sphereFinite ∘ F n) G) :
    let := sphereMetric
    TendstoUniformlyOn (fun n => sphereFinite ∘ F n) G (freeFilter U) K := by
  let := sphereMetric
  exact Metric.tendstoUniformlyOn_iff.mpr
    (by simpa only [sphere_dist, Specs.YeChenExp.Base.chordal] using (h K hK hKV).2)

private theorem extend_identity (hc : c ≠ 0) (hr : IsScale U r) (htpos : PositiveTime U t)
    (ht : a ∈ identityConvergenceSet c U r t) (hst : ∀ᶠ n in freeFilter U, s n ≤ t n)
    (hs : a ∈ identityConvergenceSet c U r s) :
    TendstoLocallyUniformlyOn (rescaledIterate c r s) id (freeFilter U)
      (returnComponent c U r t a) := by
  let : (freeFilter U).NeBot := U.1.neBot
  let A := returnComponent c U r t a
  have hA := returnComponent_isDomain ht
  have ha : a ∈ A := mem_connectedComponentIn ht
  obtain ⟨G, hG, _⟩ := initialIterate_limit hc hr htpos ht hst
  have hhol : ∀ᶠ n in freeFilter U, HolomorphicOn univ (rescaledIterate c r s n) :=
    Eventually.of_forall fun n => rescaled_holomorphic c r s n isOpen_univ
  have hnear := tendsto_identityConvergenceSet c U r s
  let := sphereMetric
  have hGa : G a = sphereFinite a := tendsto_nhds_unique
    ((spherical_uniform isCompact_singleton (singleton_subset_iff.mpr ha) hG).tendsto_at
      (mem_singleton a))
    (continuous_sphereFinite.continuousAt.tendsto.comp (hnear.tendsto_at hs))
  rcases finite_spherical_ultralimit U (fun _ => univ) A (rescaledIterate c r s) G
      hA hhol hG with ⟨_, hlim⟩ | hinfty
  · have hu := locallyUniform_of_holomorphic hlim
    have heq : EqOn (scalarFinitePart G) id A := by
      have hdiff : DifferentiableOn ℂ (scalarFinitePart G) A :=
        fun z hz => (hlim.1.2 z hz).differentiableWithinAt
      have hAnalytic := hdiff.analyticOnNhd hA.2.1
      apply hAnalytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id hA.2.2 ha
      filter_upwards [hA.2.1.mem_nhds ha, (isOpen_identityConvergenceSet c U r s).mem_nhds hs]
        with z hz hz'
      exact tendsto_nhds_unique (hu.tendsto_at hz) (hnear.tendsto_at hz')
    exact hu.congr_right heq
  · exact (OnePoint.coe_ne_infty a (hGa.symm.trans (hinfty ha))).elim

private theorem earlier_component_subset (hc : c ≠ 0) (hr : IsScale U r)
    (htpos : PositiveTime U t) (ht : a ∈ identityConvergenceSet c U r t)
    (hst : ∀ᶠ n in freeFilter U, s n ≤ t n) (hs : a ∈ identityConvergenceSet c U r s) :
    returnComponent c U r t a ⊆ returnComponent c U r s a :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ht)
    (subset_identity_set (returnComponent_isDomain ht).2.1 (extend_identity hc hr htpos ht hst hs))

theorem returnCandidate_nesting_conditional : returnCandidate_nesting_type := by
  intro c U r D s t a hc hr hD hs ht hst
  have ha := mem_connectedComponentIn hD
  exact earlier_component_subset hc hr ht.1
    (connectedComponentIn_subset _ _ (candidate_base_subset hD ht ha)) hst
    (connectedComponentIn_subset _ _ (candidate_base_subset hD hs ha))

private theorem choose_maximal_candidate (hc : c ≠ 0) (hr : IsScale U r)
    (hpos : PositiveTime U D) (hD : a ∈ identityConvergenceSet c U r D) :
    ∃ d, ReturnCandidate c U r D a d ∧
      ∀ s, ReturnCandidate c U r D a s → returnComponent c U r s a ⊆ returnComponent c U r d a := by
  classical
  let C := {s | ReturnCandidate c U r D a s}
  let V (s : C) := returnComponent c U r s.1 a
  have hself : D ∈ C :=
    ⟨hpos, Eventually.of_forall fun _ => le_rfl,
      (tendsto_identityConvergenceSet c U r D).mono (connectedComponentIn_subset _ _)⟩
  let : Nonempty C := ⟨⟨D, hself⟩⟩
  let W := ⋃ s, V s
  have hopen (s : C) : IsOpen (V s) := (isOpen_identityConvergenceSet c U r s.1).connectedComponentIn
  have hW : IsOpen W := isOpen_iUnion hopen
  have hdir : Directed (· ⊆ ·) V := by
    intro s t
    rcases eventually_le_total U.1 s.1 t.1 with h | h
    · exact ⟨s, Subset.rfl, returnCandidate_nesting_conditional hc hr hD s.2 t.2 h⟩
    · exact ⟨t, returnCandidate_nesting_conditional hc hr hD t.2 s.2 h, Subset.rfl⟩
  let := hW.locallyCompactSpace
  let E := CompactExhaustion.choice W
  let K (k : ℕ) : Set ℂ := Subtype.val '' E k
  have hcK (k : ℕ) : IsCompact (K k) := (E.isCompact k).image continuous_subtype_val
  have hKW (k : ℕ) : K k ⊆ W := fun _ ⟨z, _, hz⟩ => hz ▸ z.2
  have hmono : Monotone K := fun _ _ hij => image_mono (E.subset hij)
  have hcofinal (L : Set ℂ) (hL : IsCompact L) (hLW : L ⊆ W) : ∃ k, L ⊆ K k := by
    have himage : (Subtype.val : W → ℂ) '' (Subtype.val ⁻¹' L) = L := by
      rw [Subtype.image_preimage_val, inter_eq_right.mpr hLW]
    obtain ⟨k, hk⟩ := E.exists_superset_of_isCompact (Subtype.isCompact_iff.mpr (himage.symm ▸ hL))
    exact ⟨k, himage ▸ image_mono hk⟩
  have hcover (k : ℕ) : ∃ s, K k ⊆ V s :=
    (hcK k).elim_directed_cover V hopen (hKW k) hdir
  choose pick hpick using hcover
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  let B (k : ℕ) := {n | 0 < (pick k).1 n ∧ (pick k).1 n ≤ D n ∧
    ∀ z ∈ K k, dist z (rescaledIterate c r (pick k).1 n z) < ε k}
  have hB (k : ℕ) (_ : 0 < k) : B k ∈ freeFilter U := by
    have hu := (tendsto_identityConvergenceSet c U r (pick k).1).mono
      (connectedComponentIn_subset _ a)
    have hKu := (tendstoLocallyUniformlyOn_iff_forall_isCompact (hopen (pick k))).mp
      hu (K k) (hpick k) (hcK k)
    exact (pick k).2.1.and ((pick k).2.2.1.and (Metric.tendstoUniformlyOn_iff.mp hKu _ (hε k)))
  let J := diagonalIndex B
  let d (n : ℕ) := (pick (J n)).1 n
  have hJ := tendsto_diagonalIndex U B hB
  have hgood : ∀ᶠ n in freeFilter U, n ∈ B (J n) :=
    (hJ.eventually_ge_atTop 1).mono fun n hn =>
      (diagonalIndex_greatest B n).1.2 (J n) hn le_rfl
  have hdlim : TendstoLocallyUniformlyOn (rescaledIterate c r d) id (freeFilter U) W := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hW).mpr
    intro L hLW hL
    obtain ⟨j, hj⟩ := hcofinal L hL hLW
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro η hη
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
    filter_upwards [hgood, hJ.eventually_ge_atTop (max j k)] with n hn hlarge z hz
    have hZj := hmono ((le_max_left j k).trans hlarge) (hj hz)
    have hbound : ε (J n) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
      exact (le_max_right j k).trans hlarge
    exact ((hn.2.2 z hZj).trans_le hbound).trans hk
  have hbase : returnComponent c U r D a ⊆ W := subset_iUnion V ⟨D, hself⟩
  refine ⟨d, ⟨hgood.mono fun _ h => h.1, hgood.mono fun _ h => h.2.1, hdlim.mono hbase⟩, ?_⟩
  intro s hs
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (candidate_base_subset hD hs (mem_connectedComponentIn hD))
    ((subset_iUnion V ⟨s, hs⟩).trans (subset_identity_set hW hdlim))

private theorem chordal_zero_le_norm (z : ℂ) :
    Chordal.chordal (sphereFinite z) (sphereFinite 0) ≤ ‖z‖ := by
  rw [Chordal.chordal_finite, sub_zero]
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one, mul_one]
  exact div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))

private theorem lower_bound_for_initial_time (hc : c ≠ 0) (hr : IsScale U r)
    (htpos : PositiveTime U t) (ht : a ∈ identityConvergenceSet c U r t)
    {j : ℕ → ℕ} (hj : ∀ᶠ n in freeFilter U, j n ≤ t n)
    (hmark : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in freeFilter U, ε ≤ ‖rescaledIterate c r j n a‖)
    {K : Set ℂ} (hK : IsCompact K) (hKn : K.Nonempty) (hsub : K ⊆ returnComponent c U r t a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in freeFilter U, ∀ z ∈ K, ε ≤ ‖rescaledIterate c r j n z‖ := by
  let := sphereMetric
  let : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨G, hG, hclass⟩ := initialIterate_limit hc hr htpos ht hj
  have hsafe : ContinuousOn G K ∧ ∀ z ∈ K, G z ≠ sphereFinite 0 := by
    rcases hclass with ⟨b, hb⟩ | ⟨H, hH, hzero, heq, _⟩
    · have hb0 : b ≠ sphereFinite 0 := by
        intro he
        have ha := mem_connectedComponentIn ht
        have hu := spherical_uniform isCompact_singleton (singleton_subset_iff.mpr ha) hG
        have hlim := hu.tendsto_at (mem_singleton a)
        rw [hb ha, he] at hlim
        change Tendsto (OnePoint.some ∘ fun n => rescaledIterate c r j n a)
          (freeFilter U) (𝓝 (OnePoint.some (0 : ℂ))) at hlim
        have hplane : Tendsto (fun n => rescaledIterate c r j n a) (freeFilter U) (𝓝 0) :=
          ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.tendsto_nhds_iff).mpr hlim
        obtain ⟨ε, hε, hbound⟩ := hmark
        have hsmall := hplane.eventually (ball_mem_nhds (0 : ℂ) hε)
        obtain ⟨n, h1, h2⟩ := (hsmall.and hbound).exists
        exact ((mem_ball_zero_iff.mp h1).not_ge h2)
      exact ⟨continuousOn_const.congr (hb.mono hsub), fun z hz => hb (hsub hz) ▸ hb0⟩
    · refine ⟨(continuous_sphereFinite.comp_continuousOn
          (fun z hz => (hH.1.2 z (hsub hz)).continuousAt.continuousWithinAt)).congr
          (heq.mono hsub), ?_⟩
      intro z hz he
      exact hzero z (hsub hz) (OnePoint.coe_injective ((heq (hsub hz)).symm.trans he))
  let distZero (z : ℂ) := dist (G z) (sphereFinite 0)
  have hcontinuous : ContinuousOn distZero K :=
    continuous_dist.comp_continuousOn (hsafe.1.prodMk continuousOn_const)
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hKn hcontinuous
  have hδ : 0 < distZero w := dist_pos.mpr (hsafe.2 w hw)
  refine ⟨distZero w / 2, half_pos hδ, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (spherical_uniform hK hsub hG)
    _ (half_pos hδ)] with n hn z hz
  have hle : distZero w ≤ distZero z := hmin hz
  have htri := dist_triangle (G z) (sphereFinite (rescaledIterate c r j n z)) (sphereFinite 0)
  have hnorm := chordal_zero_le_norm (rescaledIterate c r j n z)
  rw [← sphere_dist] at hnorm
  change distZero z ≤ _ at htri
  have hclose := hn z hz
  change dist (G z) (sphereFinite (rescaledIterate c r j n z)) < distZero w / 2 at hclose
  linarith

private theorem lower_bound_for_initial_segment (hc : c ≠ 0) (hr : IsScale U r)
    (htpos : PositiveTime U t) (ht : a ∈ identityConvergenceSet c U r t)
    (hmark : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in freeFilter U,
      ∀ j ≤ t n, ε ≤ ‖rescaledIterate c r (fun _ => j) n a‖)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ returnComponent c U r t a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in freeFilter U, ∀ j ≤ t n, ∀ z ∈ K,
      ε ≤ ‖rescaledIterate c r (fun _ => j) n z‖ := by
  classical
  let : (freeFilter U).NeBot := U.1.neBot
  by_cases hKn : K.Nonempty
  swap
  · exact ⟨1, one_pos, Eventually.of_forall fun _ _ _ z hz => (hKn ⟨z, hz⟩).elim⟩
  by_contra hn
  let B (k : ℕ) := {n | ∃ j ≤ t n, ∃ z ∈ K,
    ‖rescaledIterate c r (fun _ => j) n z‖ < 1 / ((k : ℝ) + 1)}
  have hB (k : ℕ) (_ : 0 < k) : B k ∈ freeFilter U := by
    have hε : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hbad : ∀ᶠ n in U.1, ¬ ∀ j ≤ t n, ∀ z ∈ K,
        1 / ((k : ℝ) + 1) ≤ ‖rescaledIterate c r (fun _ => j) n z‖ :=
      Ultrafilter.eventually_not.mpr (fun h => hn ⟨_, hε, h⟩)
    exact hbad.mono fun n hn => by simpa only [B, mem_ofPred_eq, not_forall, not_le, exists_prop] using hn
  let J := diagonalIndex B
  have hJ := tendsto_diagonalIndex U B hB
  have hgood : ∀ᶠ n in freeFilter U, n ∈ B (J n) :=
    (hJ.eventually_ge_atTop 1).mono fun n hn =>
      (diagonalIndex_greatest B n).1.2 (J n) hn le_rfl
  let j (n : ℕ) := if hn : n ∈ B (J n) then Classical.choose hn else 0
  have hj : ∀ᶠ n in freeFilter U, j n ≤ t n ∧ ∃ z ∈ K,
      ‖rescaledIterate c r j n z‖ < 1 / ((J n : ℝ) + 1) := by
    filter_upwards [hgood] with n hn
    have hjn : j n = Classical.choose hn := dite_eq_left hn
    simpa only [rescaledIterate, hjn] using Classical.choose_spec hn
  obtain ⟨ε, hε, hmark⟩ := hmark
  obtain ⟨δ, hδ, hbound⟩ := lower_bound_for_initial_time hc hr htpos ht
    (hj.mono fun _ h => h.1) ⟨ε, hε, (hmark.and hj).mono fun n h => h.1 _ h.2.1⟩ hK hKn hsub
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨n, ⟨_, z, hz, hsmall⟩, hnδ, hkJ⟩ :=
    (hj.and (hbound.and (hJ.eventually_ge_atTop k))).exists
  have hdiv : (1 : ℝ) / ((J n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  exact ((hsmall.trans_le hdiv).trans hk).not_ge (hnδ z hz)

private theorem tendsto_minimum_ratio_of_ineffective (hr : IsScale U r)
    (ht : t ∉ effectiveTimes c U r) :
    Tendsto (fun n => b c (t n) / ENNReal.ofReal (r n)) (freeFilter U) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  obtain ⟨δ, _, hδ, hdη⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
  have hbad : ∀ᶠ n in U.1, b c (t n) < ENNReal.ofReal (δ * r n) :=
    (Ultrafilter.eventually_not.mpr fun h =>
      ht ⟨δ, ENNReal.ofReal_pos.mp hδ, h⟩).mono fun _ h => lt_of_not_ge h
  filter_upwards [hbad] with n hn
  rw [ENNReal.ofReal_mul (ENNReal.ofReal_pos.mp hδ).le] at hn
  exact ((ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr (hr.1 n)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr hn).le.trans hdη.le

private theorem avoid_singular_set (hc : c ≠ 0) (hrec : Recurs c) (hr : IsScale U r)
    (htpos : PositiveTime U t) (ht : a ∈ identityConvergenceSet c U r t)
    (hineff : t ∉ effectiveTimes c U r)
    (hlower : ∀ K : Set ℂ, IsCompact K → K ⊆ returnComponent c U r t a →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in freeFilter U, ∀ j ≤ t n, ∀ z ∈ K,
        ε ≤ ‖rescaledIterate c r (fun _ => j) n z‖) :
    Disjoint (returnComponent c U r t a) (closedSingularSet c U r) := by
  let A := returnComponent c U r t a
  have hA := (returnComponent_isDomain ht).2.1
  change Disjoint A (closure (singularCandidateSet c U r))
  rw [singularCandidateSet_eq_effectiveLimits c U r hrec hr]
  apply Set.disjoint_left.mpr
  intro v hv hvB
  have hhit : (A ∩ insert 0 {z | ∃ i ∈ effectiveTimes c U r,
      (∀ᶠ n in freeFilter U, 1 ≤ i n) ∧
      Tendsto (rescaledOrbit c r i) (freeFilter U) (𝓝 z)}).Nonempty :=
    mem_closure_iff_nhds.mp hvB A (hA.mem_nhds hv)
  obtain ⟨w, hw, hwS⟩ := hhit
  rcases hwS with hw0 | ⟨i, hi, hipos, hilim⟩
  · exact returnComponent_omits_zero hc hr htpos ht (hw0 ▸ hw)
  · obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds hw)
    have hρ' := half_pos hρ
    have hK := (closedBall_subset_ball (half_lt_self hρ)).trans hsub
    obtain ⟨ε, hε, hb⟩ := hlower _ (isCompact_closedBall w (ρ / 2)) hK
    have hmem := hilim.eventually (closedBall_mem_nhds w hρ')
    obtain ⟨δ, hδ, hi⟩ := (mem_effectiveTimes_iff c U r i hr).mp hi
    apply hineff
    refine (mem_effectiveTimes_iff c U r t hr).mpr ⟨min δ ε, lt_min hδ hε, ?_⟩
    filter_upwards [hi, hb, hmem] with n hpre hpost hn j hj hjt
    by_cases hji : j ≤ i n
    · exact (min_le_left _ _).trans (hpre _ hj hji)
    have hdiff : j - i n ≤ t n := (Nat.sub_le ..).trans hjt
    have heq : rescaledIterate c r (fun _ => j - i n) n (rescaledOrbit c r i n) =
        rescaledOrbit c r (fun _ => j) n := by
      have h := congrFun (rescaledIterate_add c r (fun _ => j - i n) i n (hr.1 n).ne') (0 : ℂ)
      rw [comp_apply, rescaledIterate_zero, rescaledIterate_zero] at h
      rw [← h]
      change YeChenExp.a c (j - i n + i n) / (r n : ℂ) = YeChenExp.a c j / (r n : ℂ)
      rw [Nat.sub_add_cancel (le_of_not_ge hji)]
    exact (min_le_right _ _).trans (heq ▸ hpost _ hdiff _ hn)

theorem maximalReturn_conditional
    (h153 : Specs.YeChenExp.M153.countability_and_exclusion_of_identity_limits_type) :
    maximalReturn_type := by
  intro c μ U r D a hreg hr _ hpos hD hmark
  have hc : c ≠ 0 := hreg.1.1
  obtain ⟨d, hd, hmax⟩ := choose_maximal_candidate hc hr hpos hD
  have hda := connectedComponentIn_subset _ _ (candidate_base_subset hD hd (mem_connectedComponentIn hD))
  have hineff : d ∉ effectiveTimes c U r := by
    intro heff
    obtain ⟨V, ⟨z, ρ, hρ, rfl, hconv⟩, _⟩ := Set.mem_sUnion.mp hda
    have hhol := holomorphic_of_locallyUniform_identity isOpen_ball hconv
    exact (h153 c μ U r hreg hr).2.2 d z ρ heff hd.1 hρ
      ⟨hhol.1, Eventually.of_forall fun n => rescaled_holomorphic c r d n isOpen_ball,
        fun K hK hsub => ⟨Eventually.of_forall fun _ => hsub, (hhol.2.2 hK hsub).2⟩⟩
  obtain ⟨ε, hε, hmark⟩ := hmark
  have hlower := fun (K : Set ℂ) (hK : IsCompact K) (hKA : K ⊆ returnComponent c U r d a) =>
    lower_bound_for_initial_segment hc hr hd.1 hda
    ⟨ε, hε, (hmark.and hd.2.1).mono fun n hn j hj => hn.1 j (hj.trans hn.2)⟩ hK hKA
  refine ⟨d, hd, hmax, ?_, tendsto_minimum_ratio_of_ineffective hr hineff, hlower,
    avoid_singular_set hc hreg.2 hr hd.1 hda hineff hlower⟩
  intro s hs hsd hsa
  have hsub := earlier_component_subset hc hr hd.1 hda hsd hsa
  have hsc : ReturnCandidate c U r D a s :=
    ⟨hs, (hsd.and hd.2.1).mono fun _ h => h.1.trans h.2,
      (tendsto_identityConvergenceSet c U r s).mono
        ((candidate_base_subset hD hd).trans (hsub.trans (connectedComponentIn_subset _ _)))⟩
  exact (hmax s hsc).antisymm hsub

end YeChenExp

theorem _root_.«YeChenExp».«maximalReturn» : _root_.«Specs».«YeChenExp».«LMaximal».«maximalReturn_type» :=
  @_root_.«YeChenExp».«maximalReturn_conditional» (@_root_.«YeChenExp».«countability_and_exclusion_of_identity_limits»)
theorem _root_.«YeChenExp».«returnCandidate_nesting» : _root_.«Specs».«YeChenExp».«LMaximal».«returnCandidate_nesting_type» :=
  @_root_.«YeChenExp».«returnCandidate_nesting_conditional»
