import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiProfile
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRadialData
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRegularSource
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPrefix
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
import Batteries.Tactic.OpenPrivate

open Set Filter Metric
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec RatdefsSpec HistorySpec LimitSpec HiRescaledSpec HiRadialDataSpec
open HiLogderSpec HiPatchesSpec HiProfileSpec GermSpec CompactConvergenceSpec
open D12Complex (finiteCoordinate)
open D12Complex.Mobius

abbrev radialCriticalPrefix := @HiProfileSpec.radialCriticalPrefix
abbrev radialCriticalPrefixDomain := @HiProfileSpec.radialCriticalPrefixDomain
abbrev IsRadialPastTime := @HiProfileSpec.IsRadialPastTime
abbrev HasRadialFiniteLimit := @HiProfileSpec.HasRadialFiniteLimit
abbrev IsRadialCriticalCoordinates := @HiProfileSpec.IsRadialCriticalCoordinates
abbrev IsRadialProfile := @HiProfileSpec.IsRadialProfile
abbrev radialProfileDerivative := @HiProfileSpec.radialProfileDerivative

open private full_iterate_convergence from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRegularSource
open private degree_one_of_injOn componentwiseNonconstant_of_injOn
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}

private theorem profile_patch_convergence
    (hh : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) :
    HasRescaledPatchConvergence h := by
  obtain ⟨_, _, ⟨_, _, _, hsource⟩, hkernel, _, htarget, hF, _, _⟩ :=
    hh.elim And.left And.left
  refine ⟨hkernel, ?_, full_iterate_convergence hF⟩
  rcases hh with hp | hs
  · obtain ⟨lower, upper, he⟩ := htarget
    filter_upwards [he, hsource] with n hn hs
    simpa only [hp.2.1] using And.intro hs.2 hn.2.2.2.1
  · have he := hs.2
    cases hterm : h.terminal with
    | positiveScale => simp [hterm] at he
    | smallerScale coord phase y t start =>
      simp only [hterm] at he ⊢
      filter_upwards [hsource, he.2.1] with n hs htn
      exact ⟨hs.2, htn.2.2⟩

private theorem plane_deriv_ne_zero {U : Set ℂ} {F : ℂ → ℂ}
    (hf : UnivalentOn U F) {z : ℂ} (hz : z ∈ U) : deriv F z ≠ 0 := by
  have hh : Holomorphic (M := .plane) (N := .plane) U F := hf.1
  have hd := degree_one_of_injOn hh hf.2 hz
  have hn := componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hf.1.1 hf.2
  have he := (Germs.derivative_order () () hh hn hz (mem_univ _) (mem_univ _)).2
  intro hzero
  have hc : z ∈ criticalPoints (M := .plane) (N := .plane) U F := he.mpr hzero
  exact (lt_irrefl 1) (hd ▸ hc.2)

private theorem radial_domain_regular (data : RadialData h) :
    data.domain ⊆ regularSource h :=
  fun _ hz => ⟨data.subset_kernel hz, plane_deriv_ne_zero data.limit_univalent hz⟩

private theorem profile_omits_on_compact
    (hh : HasRescaledPatchConvergence h) (data : RadialData h)
    {M : HistoryCriticalPoint f → S → S} (hM : IsRadialCriticalCoordinates M)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ unitDisk) :
    ∀ᶠ n in freeFilter u, ∀ l < (h.levels.history n).length,
      ∀ c, K ⊆ radialCriticalPrefixDomain data M n l c := by
  classical
  have hmap : MapsTo data.parametrization unitDisk data.domain := by
    intro z hz
    rw [← data.parametrization_image]
    exact mem_image_of_mem _ hz
  have hreg : ∀ w ∈ data.parametrization '' K, w ∈ regularSource h := by
    rintro _ ⟨z, hz, rfl⟩
    exact radial_domain_regular data (hmap (hsub hz))
  -- Work with a finite subcover of the physical compact set.
  have hcpt : IsCompact (data.parametrization '' K) :=
    hK.image_of_continuousOn (fun z hz =>
      (data.parametrization_univalent.1.2 z (hsub hz)).continuousAt.continuousWithinAt)
  have hlocal (w : data.parametrization '' K) :
      ∃ R > 0, ∀ᶠ n in freeFilter u,
        PlaneSphereUnivalentOn (ball w.val R) ((HiRescaledSpec.RescaledHistory.sourceChart h) n) ∧
        PlaneSphereUnivalentOn (ball w.val R)
          (RatdefsSpec.ratIterate f (h.levels.history n).length ∘ (HiRescaledSpec.RescaledHistory.sourceChart h) n) := by
    obtain ⟨δ, hδ, hd⟩ := rescaledRegularDisk hh w (hreg w w.property)
    obtain ⟨_, R, hrR, _, he⟩ := hd (δ / 2) (by positivity) (by linarith)
    refine ⟨R, by linarith, ?_⟩
    filter_upwards [he] with n ⟨_, _, _, _, _, _, hp⟩
    let N := (h.levels.history n).length
    have hsource : PlaneSphereUnivalentOn (ball w.val R) ((HiRescaledSpec.RescaledHistory.sourceChart h) n) := by
      simpa [HiRescaledSpec.RescaledHistory.physicalPrefix, N, RatdefsSpec.ratIterate] using (hp N le_rfl).1
    exact ⟨hsource, by
      simpa only [HiRescaledSpec.RescaledHistory.physicalPrefix, Nat.sub_zero] using (hp 0 (Nat.zero_le N)).1⟩
  choose R hR he using hlocal
  obtain ⟨s, hs⟩ := hcpt.elim_finite_subcover (fun w => ball w.val (R w))
    (fun _ => isOpen_ball) (fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self (hR ⟨w, hw⟩)⟩)
  filter_upwards [s.eventually_all.mpr (fun w _ => he w)] with n hn
  intro l hl c z hz
  obtain ⟨w, hw⟩ := mem_iUnion.mp (hs (mem_image_of_mem _ hz))
  obtain ⟨hws, hwball⟩ := mem_iUnion.mp hw
  have homit := (strictPrefix_univalent_omits f ((HiRescaledSpec.RescaledHistory.sourceChart h) n) w.val (R w)
    (h.levels.history n).length (hn w hws).1 (hn w hws).2 l hl).2
      (data.parametrization z) hwball
  obtain ⟨p, _, hm, hc, hp⟩ := hM c
  have hi : Function.Injective (M c) := by
    obtain ⟨A, hA, heq⟩ := hm
    rw [heq]
    exact (mobiusMap_bijective A hA).injective
  exact ⟨hsub hz, fun heq => homit (hi (heq.trans hp.symm) ▸ p.property),
    fun heq => homit (hi (heq.trans hc.symm) ▸ c.property)⟩

theorem radialCriticalPrefix_halfDisk : radialCriticalPrefix_halfDisk_type := by
  classical
  intro d f u h data M hh hM
  let K := closedBall (0 : ℂ) (1 / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hsub : K ⊆ unitDisk :=
    closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)
  have hmap : MapsTo data.parametrization unitDisk data.domain := by
    intro z hz
    rw [← data.parametrization_image]
    exact mem_image_of_mem _ hz
  have hcpt : IsCompact (data.parametrization '' K) :=
    hK.image_of_continuousOn (fun z hz =>
      (data.parametrization_univalent.1.2 z (hsub hz)).continuousAt.continuousWithinAt)
  obtain ⟨γ, hγ, hclear⟩ := rescaledPastClearanceOnCompacts hh _ hcpt
    (by rintro _ ⟨z, hz, rfl⟩; exact radial_domain_regular data (hmap (hsub hz)))
  have hdata := hh.elim And.left And.left
  obtain ⟨B, hB, hB'⟩ := hdata.2.1
  have hcomparison (c : HistoryCriticalPoint f) := by
    exact criticalCoordinate_truncated_comparison (M c) (hM c).choose_spec.2.1
      c.val (hM c).choose_spec.2.2.1 B hB
  choose k hk using hcomparison
  obtain ⟨A, hA, _⟩ := rat_total_ramification (h.levels.history 0).admissible.1 f
  have hfin : (DegreeDefsSpec.criticalSet univ f.val).Finite :=
    A.finite_toSet.subset (fun c hc => (hA c).2 hc)
  let : Finite (HistoryCriticalPoint f) := hfin.to_subtype
  obtain ⟨L, hL⟩ := (Set.finite_range k).bddAbove
  let C := max 1 L
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let β := min 1 γ / (4 * C)
  have hβ : 0 < β := div_pos (lt_min zero_lt_one hγ) (by positivity)
  have hβ' : β < 1 / 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 4 * C)).mpr
    linarith [min_le_left 1 γ, le_max_left (1 : ℝ) L]
  refine ⟨β, hβ, hβ', ?_⟩
  filter_upwards [hclear, hB', profile_omits_on_compact (profile_patch_convergence hh)
    data hM hK hsub] with n hn hunit hdom
  intro l hlo hlt c z hz
  have hz' := hdom l hlt c hz
  refine ⟨hz', ?_⟩
  let s := (h.units n c).val
  have hsp : 0 < s := (h.units n c).property
  let p := RatdefsSpec.ratIterate f l ((HiRescaledSpec.RescaledHistory.sourceChart h) n (data.parametrization z))
  have hγ' : γ ≤ sphericalDist p c.val / s :=
    (le_div_iff₀ hsp).mpr (hn _ (mem_image_of_mem _ hz) l hlo hlt c)
  have hkC : k c ≤ C := (hL (mem_range_self c)).trans (le_max_right _ _)
  have hkn : 0 < k c := zero_lt_one.trans_le (hk c).1
  have hcmp := ((hk c).2 s hsp (hunit.1 c) p hz'.2.1).1
  have hnorm : ‖radialCriticalPrefix data M n l c z‖ = ‖finiteCoordinate (M c p)‖ / s := by
    change ‖finiteCoordinate (M c p) / (s : ℂ)‖ = _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsp]
  rw [hnorm]
  calc
    2 * β ≤ min 1 γ / C := by
      dsimp [β]
      have he : 2 * (min 1 γ / (4 * C)) = (min 1 γ / C) / 2 := by
        field_simp
        ring
      rw [he]
      linarith [div_nonneg (le_min zero_le_one hγ.le) hC.le]
    _ ≤ min 1 γ / k c :=
      div_le_div_of_nonneg_left (le_min zero_le_one hγ.le) hkn hkC
    _ ≤ min 1 (sphericalDist p c.val / s) / k c :=
      div_le_div_of_nonneg_right (min_le_min_left _ hγ') hkn.le
    _ ≤ min 1 (‖finiteCoordinate (M c p)‖ / s) := hcmp
    _ ≤ _ := min_le_right _ _

open private physical_prefix_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPatches
open private prefix_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPatches
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem moving_plane_limit {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    {V K : Set ℂ} (hc : TendstoLocallyUniformlyOn (freeFilter u) dist D F V G)
    (hK : IsCompact K) (hKV : K ⊆ V) {x : ℕ → ℂ} {a : ℂ}
    (hx : Tendsto x (freeFilter u) (𝓝 a)) (hxa : ∀ᶠ n in freeFilter u, x n ∈ K)
    (hG : ContinuousAt G a) :
    Tendsto (fun n => F n (x n)) (freeFilter u) (𝓝 (G a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hc.2 K hK hKV (ε / 2) (by positivity), hxa,
    Metric.tendsto_nhds.mp (hG.tendsto.comp hx) (ε / 2) (by positivity)] with n hn hk hg
  change dist (G (x n)) (G a) < ε / 2 at hg
  exact (dist_triangle (F n (x n)) (G (x n)) (G a)).trans_lt (by linarith [hn _ hk])

private theorem full_eventually_injOn_compact (hh : HasRescaledPatchConvergence h)
    (data : RadialData h) {K : Set ℂ} (hK : IsCompact K) (hKO : K ⊆ data.domain) :
    ∀ᶠ n in freeFilter u, InjOn ((HiRescaledSpec.RescaledHistory.prefix h) 0 n) K := by
  classical
  let : (freeFilter u).NeBot := u.val.neBot
  by_contra hn
  have hbad := u.val.eventually_not.mpr hn
  have hsel : ∀ n, ∃ p : ℂ × ℂ, (¬ InjOn ((HiRescaledSpec.RescaledHistory.prefix h) 0 n) K) →
      p ∈ K ×ˢ K ∧ p.1 ≠ p.2 ∧ (HiRescaledSpec.RescaledHistory.prefix h) 0 n p.1 = (HiRescaledSpec.RescaledHistory.prefix h) 0 n p.2 := by
    intro n
    by_cases hi : InjOn ((HiRescaledSpec.RescaledHistory.prefix h) 0 n) K
    · exact ⟨(0, 0), fun hne => (hne hi).elim⟩
    · have he : ∃ x ∈ K, ∃ y ∈ K, (HiRescaledSpec.RescaledHistory.prefix h) 0 n x = (HiRescaledSpec.RescaledHistory.prefix h) 0 n y ∧ x ≠ y := by
        simpa only [InjOn, not_forall, not_imp, exists_prop] using hi
      obtain ⟨x, hx, y, hy, heq, hne⟩ := he
      exact ⟨(x, y), fun _ => ⟨⟨hx, hy⟩, hne, heq⟩⟩
  choose p hp using hsel
  have hep := hbad.mono fun n hn => hp n hn
  obtain ⟨a, ha, hpa⟩ := (hK.prod hK).ultrafilter_le_nhds' (u.val.map p)
    (show ∀ᶠ n in freeFilter u, p n ∈ K ×ˢ K from hep.mono fun _ he => he.1)
  have ht : Tendsto p (freeFilter u) (𝓝 a) := hpa
  have hsub := hKO.trans data.subset_kernel
  have ha₁ := hKO ha.1
  have ha₂ := hKO ha.2
  have ht₁ : Tendsto (fun n => (p n).1) (freeFilter u) (𝓝 a.1) :=
    continuous_fst.continuousAt.tendsto.comp ht
  have ht₂ : Tendsto (fun n => (p n).2) (freeFilter u) (𝓝 a.2) :=
    continuous_snd.continuousAt.tendsto.comp ht
  have hl₁ := moving_plane_limit hh.2.2 hK hsub ht₁
    (hep.mono fun _ he => he.1.1) (data.limit_univalent.1.2 _ ha₁).continuousAt
  have hl₂ := moving_plane_limit hh.2.2 hK hsub ht₂
    (hep.mono fun _ he => he.1.2) (data.limit_univalent.1.2 _ ha₂).continuousAt
  have haeq : a.1 = a.2 := data.limit_univalent.2 ha₁ ha₂
    (tendsto_nhds_unique_of_eventuallyEq hl₁ hl₂ (hep.mono fun _ he => he.2.2))
  obtain ⟨δ, hδ, hD⟩ := rescaledRegularDisk hh a.1 (radial_domain_regular data ha₁)
  obtain ⟨_, R, hrR, _, hR⟩ := hD (δ / 2) (by positivity) (by linarith)
  have hpos : 0 < R := by linarith
  have h₁ := ht₁ (ball_mem_nhds _ hpos)
  have h₂ : ∀ᶠ n in freeFilter u, (p n).2 ∈ ball a.1 R :=
    ht₂ (show ball a.1 R ∈ 𝓝 a.2 by rw [← haeq]; exact ball_mem_nhds a.1 hpos)
  have he : ∀ᶠ n in freeFilter u, False := by
    filter_upwards [hep, hR, h₁, h₂] with n hn hreg h₁ h₂
    exact hn.2.1 (hreg.2.1.2 h₁ h₂ hn.2.2)
  exact he.exists.elim fun _ hn => hn

private theorem profile_eventually_univalent
    (hh : HasRescaledPatchConvergence h) (data : RadialData h)
    {M : HistoryCriticalPoint f → S → S} (hM : IsRadialCriticalCoordinates M)
    {R : ℝ} (hR : R < 1) :
    ∀ᶠ n in freeFilter u, ∀ l < (h.levels.history n).length, ∀ c,
      UnivalentOn (ball 0 R) (radialCriticalPrefix data M n l c) ∧
      ball 0 R ⊆ radialCriticalPrefixDomain data M n l c := by
  let K := closedBall (0 : ℂ) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hsub : K ⊆ unitDisk := closedBall_subset_ball hR
  have hcpt : IsCompact (data.parametrization '' K) :=
    hK.image_of_continuousOn (fun z hz =>
      (data.parametrization_univalent.1.2 z (hsub hz)).continuousAt.continuousWithinAt)
  have hKO : data.parametrization '' K ⊆ data.domain := by
    rw [← data.parametrization_image]
    exact image_mono hsub
  filter_upwards [full_eventually_injOn_compact hh data hcpt hKO, hh.2.1,
    profile_omits_on_compact hh data hM hK hsub] with n hi hs hdom
  intro l hl c
  let N := (h.levels.history n).length
  let j := N - l
  have hj : j ≤ N := Nat.sub_le _ _
  have hP : PlaneSphereHolomorphicOn univ
      (RatdefsSpec.ratIterate f l ∘ (HiRescaledSpec.RescaledHistory.sourceChart h) n) := by
    simpa [HiRescaledSpec.RescaledHistory.physicalPrefix, j, N, Nat.sub_sub_self hl.le] using
      (physical_prefix_holomorphic (h := h) n j hs.1)
  have hI : InjOn (RatdefsSpec.ratIterate f l ∘ (HiRescaledSpec.RescaledHistory.sourceChart h) n) (data.parametrization '' K) := by
    simpa [HiRescaledSpec.RescaledHistory.physicalPrefix, j, N, Nat.sub_sub_self hl.le] using
      prefix_injective hi j hj
  obtain ⟨p, _, ⟨A, hA, heA⟩, _, _⟩ := hM c
  let G := M c ∘ RatdefsSpec.ratIterate f l ∘ (HiRescaledSpec.RescaledHistory.sourceChart h) n ∘ data.parametrization
  have hG : Holomorphic (M := .plane) (N := .sphere) unitDisk G :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      (Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
        data.parametrization_univalent.1 hP (mapsTo_univ _ _))
      (heA.symm ▸ mobiusMap_holomorphic A hA) (mapsTo_univ _ _)
  have hD := ball_subset_closedBall.trans (hdom l hl c)
  refine ⟨⟨⟨isOpen_ball, fun z hz => ?_⟩, ?_⟩, hD⟩
  · have hfinite : G z ≠ sphereInfty := (hD hz).2.1
    have hh := ((Germs.holomorphic_iff _ _).mp hG).2 z (hD hz).1
    exact (hh.2 () .finite (mem_univ _) hfinite).differentiableAt.div_const _
  · intro x hx y hy hxy
    have hxy' := (div_left_inj'
      (Complex.ofReal_ne_zero.mpr (h.units n c).property.ne')).mp hxy
    have he : G x = G y := by
      calc
        G x = sphereFinite (finiteCoordinate (G x)) :=
          (D12Complex.finiteChart.left_inv (hD hx).2.1).symm
        _ = sphereFinite (finiteCoordinate (G y)) := congrArg sphereFinite hxy'
        _ = G y := D12Complex.finiteChart.left_inv (hD hy).2.1
    apply data.parametrization_univalent.2 (hD hx).1 (hD hy).1
    apply hI (mem_image_of_mem _ (ball_subset_closedBall hx))
      (mem_image_of_mem _ (ball_subset_closedBall hy))
    apply (mobiusMap_bijective A hA).injective
    simpa only [G, Function.comp_apply, heA] using he

open private finite_embedding_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPatches
open private coordinate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem profile_holomorphic_on_domain (data : RadialData h)
    {M : HistoryCriticalPoint f → S → S} (hM : IsRadialCriticalCoordinates M)
    (n l : ℕ) (hl : l ≤ (h.levels.history n).length) (hs : 0 < (HiRescaledSpec.RescaledHistory.sourceScale h) n)
    (c : HistoryCriticalPoint f) :
    HolomorphicOn (radialCriticalPrefixDomain data M n l c) (radialCriticalPrefix data M n l c) := by
  let N := (h.levels.history n).length
  let j := N - l
  have hP : PlaneSphereHolomorphicOn univ (RatdefsSpec.ratIterate f l ∘ (HiRescaledSpec.RescaledHistory.sourceChart h) n) := by
    simpa [HiRescaledSpec.RescaledHistory.physicalPrefix, j, N, Nat.sub_sub_self hl] using
      (physical_prefix_holomorphic (h := h) n j hs)
  obtain ⟨p, _, ⟨A, hA, heA⟩, _, _⟩ := hM c
  let G := M c ∘ RatdefsSpec.ratIterate f l ∘ (HiRescaledSpec.RescaledHistory.sourceChart h) n ∘ data.parametrization
  have hG : Holomorphic (M := .plane) (N := .sphere) unitDisk G :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      (Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
        data.parametrization_univalent.1 hP (mapsTo_univ _ _))
      (heA.symm ▸ mobiusMap_holomorphic A hA) (mapsTo_univ _ _)
  have ho : IsOpen (radialCriticalPrefixDomain data M n l c) := by
    have hcont : ContinuousOn G unitDisk := fun z hz => (hG.2 z hz).1.continuousWithinAt
    exact hcont.isOpen_inter_preimage isOpen_ball
      (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)
  exact ⟨ho, fun z hz =>
    let ha := (((Germs.holomorphic_iff _ _).mp hG).2 z hz.1).2 () .finite (mem_univ _) hz.2.1
    ha.differentiableAt.div_const _⟩

private theorem profile_nonzero (data : RadialData h)
    {M : HistoryCriticalPoint f → S → S} {n l : ℕ} {c : HistoryCriticalPoint f} {z : ℂ}
    (hz : z ∈ radialCriticalPrefixDomain data M n l c) :
    radialCriticalPrefix data M n l c z ≠ 0 := by
  intro he
  let p := M c (RatdefsSpec.ratIterate f l ((HiRescaledSpec.RescaledHistory.sourceChart h) n (data.parametrization z)))
  have hfin : sphereFinite (finiteCoordinate p) = p := D12Complex.finiteChart.left_inv hz.2.1
  have he' : finiteCoordinate p = 0 :=
    (div_eq_zero_iff.mp he).resolve_right (Complex.ofReal_ne_zero.mpr (h.units n c).property.ne')
  exact hz.2.2 (hfin.symm.trans (congrArg sphereFinite he'))

private theorem compact_inside_smaller_disk {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ unitDisk) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ K ⊆ ball (0 : ℂ) R := by
  by_cases he : K.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn he
      (continuous_norm.continuousOn : ContinuousOn (fun z : ℂ => ‖z‖) K)
    have hz1 : ‖z‖ < 1 := by
      have he : dist z 0 < 1 := hKU hz
      simpa [dist_zero_right] using he
    refine ⟨(1 + ‖z‖) / 2, by positivity, by linarith, fun w hw => ?_⟩
    have hwz : ‖w‖ ≤ ‖z‖ := hmax hw
    simpa [mem_ball, dist_eq_norm] using (show ‖w‖ < (1 + ‖z‖) / 2 by linarith)
  · rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨1 / 2, by norm_num, by norm_num, empty_subset _⟩

private theorem finite_embedding_comp {V : Set ℂ} {b : ℂ → ℂ}
    (hb : HolomorphicOn V b) : PlaneSphereHolomorphicOn V (sphereFinite ∘ b) :=
  Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
    hb finite_embedding_holomorphic (mapsTo_univ _ _)

private theorem profile_spherical_derivative_bound {R r : ℝ} {b : ℂ → ℂ}
    (hrR : r < R) (hb : UnivalentOn (ball (0 : ℂ) R) b)
    (hn : ∀ z ∈ ball (0 : ℂ) R, b z ≠ 0)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
    derivativeNorm (M := .plane) (N := .sphere) (sphereFinite ∘ b) z ≤ 4 / (R - r) := by
  have hr : 0 < R - r := sub_pos.mpr hrR
  have hzR := ball_subset_ball hrR.le hz
  have hs : ball z (R - r) ⊆ ball (0 : ℂ) R := by
    intro w hw
    exact mem_ball.mpr ((dist_triangle w z 0).trans_lt (by linarith [mem_ball.mp hw, mem_ball.mp hz]))
  have hbu : UnivalentOn (disk z (R - r)) b :=
    ⟨⟨isOpen_ball, fun w hw => hb.1.2 w (hs hw)⟩, hb.2.mono hs⟩
  have hout : (0 : ℂ) ∉ disk (b z) ((R - r) * ‖deriv b z‖ / 4) := by
    intro hw
    obtain ⟨w, hwb, hw0⟩ := quarter b z (R - r) hr hbu hw
    exact hn w (hs hwb) hw0
  have hle : (R - r) * ‖deriv b z‖ / 4 ≤ ‖b z‖ := by
    have hh : ¬ dist (0 : ℂ) (b z) < (R - r) * ‖deriv b z‖ / 4 := hout
    simpa only [dist_zero_left, not_lt] using hh
  have he := Germs.derivative_norm_in_charts (M := .plane) (N := .sphere) () .finite
    (finite_embedding_comp hb.1) hzR (mem_univ z)
    (show sphereFinite (b z) ≠ sphereInfty from OnePoint.coe_ne_infty _)
  have hm : coordinateMap (M := .plane) (N := .sphere) () .finite (sphereFinite ∘ b) = b := by
    funext w
    exact D12Complex.finiteCoordinate_sphereFinite (b w)
  rw [he, hm]
  change ‖deriv b z‖ * (1 + ‖b z‖ ^ 2)⁻¹ / 1 ≤ 4 / (R - r)
  rw [div_one, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hr]
  nlinarith [sq_nonneg (‖b z‖ - 1)]

private theorem radial_spherical_limit
    (data : RadialData h) {M : HistoryCriticalPoint f → S → S}
    (hM : IsRadialCriticalCoordinates M) (hh : HasRescaledPatchConvergence h)
    (c : HistoryCriticalPoint f) (l : ℕ → ℕ) (hl : IsRadialPastTime h l) :
    ∃ G : ℂ → S, PlaneSphereHolomorphicOn unitDisk G ∧
      HolomorphicConvergence (M := .plane) (N := .sphere) (freeFilter u)
        (fun n => radialCriticalPrefixDomain data M n (l n) c)
        (fun n z => sphereFinite (radialCriticalPrefix data M n (l n) c z)) unitDisk G := by
  let D := fun n => radialCriticalPrefixDomain data M n (l n) c
  let b := fun n => radialCriticalPrefix data M n (l n) c
  let G := fun n => sphereFinite ∘ b n
  have hol : ∀ᶠ n in freeFilter u, PlaneSphereHolomorphicOn (D n) (G n) := by
    filter_upwards [hh.2.1, hl] with n hs ht
    exact finite_embedding_comp (profile_holomorphic_on_domain data hM n (l n) ht.2.le hs.1 c)
  have hdom : EventuallyContainsCompacts (freeFilter u) D unitDisk := by
    intro K hK hKU
    filter_upwards [hl, profile_omits_on_compact hh data hM hK hKU] with n ht hD
    exact hD (l n) ht.2 c
  obtain ⟨g, hg, hlim, _⟩ := normalOn_varyingDomains_ultralimit (M := .plane) u
    (show IsOpen unitDisk from isOpen_ball) hol hdom (by
      intro V hV hcl hsub
      obtain ⟨r, hr, hr1, hcl'⟩ := compact_inside_smaller_disk hcl hsub
      let R := (r + 1) / 2
      have hrR : r < R := by dsimp [R]; linarith
      have hR : R < 1 := by dsimp [R]; linarith
      let family : Set (ℂ → S) := {g | PlaneSphereHolomorphicOn V g ∧
        ∀ z ∈ V, derivativeNorm (M := .plane) (N := .sphere) g z ≤ 4 / (R - r)}
      have hf : ∀ g ∈ family, Holomorphic (M := .plane) (N := .sphere) V g :=
        fun g hg => hg.1
      refine ⟨family, (normalOn_iff_locallyBoundedSphericalDerivatives hV hf).mpr
        (fun K _ hKV => ⟨4 / (R - r), fun g hg z hz => hg.2 z (hKV hz)⟩), hf, ?_⟩
      filter_upwards [hl, profile_eventually_univalent hh data hM hR] with n hn he
      obtain ⟨hb, hd⟩ := he (l n) hn.2 c
      have hVr := subset_closure.trans hcl'
      refine ⟨holomorphic_restrict (M := .plane) (N := .sphere) (finite_embedding_comp hb.1) hV
        (hVr.trans (ball_subset_ball hrR.le)), ?_⟩
      exact fun z hz => profile_spherical_derivative_bound hrR hb
        (fun w hw => profile_nonzero data (hd hw)) z (hVr hz))
  exact ⟨g, hg, hlim⟩

open private pointwise_tendsto from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem radial_finite_convergence
    (data : RadialData h) {M : HistoryCriticalPoint f → S → S}
    (hM : IsRadialCriticalCoordinates M) (hh : HasRescaledPatchConvergence h)
    {c : HistoryCriticalPoint f} {l : ℕ → ℕ} (hl : IsRadialPastTime h l) {P : ℂ → ℂ}
    (hP : HasRadialFiniteLimit data M c l P) :
    HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun n => radialCriticalPrefixDomain data M n (l n) c)
      (fun n => radialCriticalPrefix data M n (l n) c) unitDisk P := by
  refine ⟨isOpen_ball, ?_, hP⟩
  filter_upwards [hh.2.1, hl] with n hs ht
  exact profile_holomorphic_on_domain data hM n (l n) ht.2.le hs.1 c

private theorem radial_finite_injective (data : RadialData h)
    {M : HistoryCriticalPoint f → S → S}
    (hM : IsRadialCriticalCoordinates M) (hh : HasRescaledPatchConvergence h)
    {c : HistoryCriticalPoint f} {l : ℕ → ℕ} (hl : IsRadialPastTime h l)
    {P : ℂ → ℂ} (hP : HasRadialFiniteLimit data M c l P)
    (hnc : ∃ x ∈ unitDisk, ∃ y ∈ unitDisk, P x ≠ P y) :
    InjOn P unitDisk := by
  let : (freeFilter u).NeBot := u.val.neBot
  intro x hx y hy hxy
  obtain ⟨v, hv, w, hw, hne⟩ := hnc
  let K : Set ℂ := {x, y, v, w}
  have hK : IsCompact K :=
    (((isCompact_singleton (x := w)).insert v).insert y).insert x
  have hKU : K ⊆ unitDisk := by simpa [K, insert_subset_iff] using And.intro hx (And.intro hy (And.intro hv hw))
  obtain ⟨R, _, hR, hKR⟩ := compact_inside_smaller_disk hK hKU
  have hlim : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun _ => ball 0 R) (fun n => radialCriticalPrefix data M n (l n) c) (ball 0 R) P := by
    refine ⟨isOpen_ball, ?_, fun L _ hL => Eventually.of_forall fun _ => hL, ?_⟩
    · filter_upwards [hl, profile_eventually_univalent hh data hM hR] with n hn he
      exact (he (l n) hn.2 c).1.1
    · intro L hLc hL ε hε
      exact hP.2 L hLc (hL.trans (ball_subset_ball hR.le)) ε hε
  rcases injectiveOrConstantLimit hlim isPreconnected_ball
      (by
        filter_upwards [hl, profile_eventually_univalent hh data hM hR] with n hn he
        exact (he (l n) hn.2 c).1.2) with hi | ⟨a, ha⟩
  · exact hi (hKR (by simp [K])) (hKR (by simp [K])) hxy
  · exact (hne ((ha (hKR (by simp [K] : v ∈ K))).trans
      (ha (hKR (by simp [K] : w ∈ K))).symm)).elim

theorem radialCriticalPrefix_limit : radialCriticalPrefix_limit_type := by
  classical
  intro d f u h data M hh hM c l hl
  let : (freeFilter u).NeBot := u.val.neBot
  have hpatch := profile_patch_convergence hh
  obtain ⟨G, hG, hlim⟩ := radial_spherical_limit data hM hpatch c l hl
  have hU : IsPreconnected unitDisk := isPreconnected_ball
  have hzU : (0 : ℂ) ∈ unitDisk := mem_ball_self (by norm_num)
  by_cases hinf : EqOn G (fun _ => sphereInfty) unitDisk
  · exact Or.inl ⟨hlim.2.2.1, fun K hK hKU ε hε =>
      (hlim.2.2.2 K hK hKU ε hε).mono fun n hn z hz => hinf (hKU hz) ▸ hn z hz⟩
  right
  have hfinite : ∀ z ∈ unitDisk, G z ≠ sphereInfty := by
    by_cases hc : ∃ v, EqOn G (fun _ => v) unitDisk
    · obtain ⟨v, hv⟩ := hc
      intro z hz he
      have hv' : v = sphereInfty := (hv hz).symm.trans he
      exact hinf (hv' ▸ hv)
    · apply omittedValuePersistence sphereInfty hlim
      · exact fun z hz hn => hc ⟨G z, hU.connectedComponentIn hz ▸ hn⟩
      · exact Eventually.of_forall fun _ z _ => OnePoint.coe_ne_infty _
  let P := fun z => finiteCoordinate (G z)
  have hpchart := holomorphicConvergence_in_charts hlim () .finite
  have hP : HasRadialFiniteLimit data M c l P := by
    refine ⟨hlim.2.2.1, ?_⟩
    intro K hK hKU ε hε
    have hK' : K ⊆ coordinateDomain (M := .plane) (N := .sphere) () .finite unitDisk G :=
      fun z hz => ⟨mem_univ z, hKU hz, hfinite z (hKU hz)⟩
    exact (hpchart.2.2.2 K hK hK' ε hε).mono fun n hn z hz => by
      have hv := hn z hz
      change dist (finiteCoordinate (sphereFinite (radialCriticalPrefix data M n (l n) c z)))
        (finiteCoordinate (G z)) < ε at hv
      simpa only [D12Complex.finiteCoordinate_sphereFinite] using hv
  have hconv := radial_finite_convergence data hM hpatch hl hP
  have hhol := holomorphicLimit hconv
  by_cases hc : ∃ v, EqOn P (fun _ => v) unitDisk
  · obtain ⟨v, hv⟩ := hc
    obtain ⟨β, hβ, _, hbound⟩ := radialCriticalPrefix_halfDisk data M hh hM
    have hlow : 2 * β ≤ ‖P 0‖ := by
      apply ge_of_tendsto (pointwise_tendsto hconv.2.2 hzU).norm
      filter_upwards [hl, hbound] with n hn hb
      exact (hb (l n) hn.1 hn.2 c 0 (mem_closedBall_self (by norm_num))).2
    refine ⟨P, hP, hhol, fun z hz he => ?_, Or.inr ⟨v, hv⟩⟩
    rw [(hv hzU).trans ((hv hz).symm.trans he), norm_zero] at hlow
    linarith
  · have hnc : ∃ x ∈ unitDisk, ∃ y ∈ unitDisk, P x ≠ P y := by
      by_contra! h
      exact hc ⟨P 0, fun z hz => h z hz 0 hzU⟩
    refine ⟨P, hP, hhol, ?_, Or.inl (radial_finite_injective data hM hpatch hl hP hnc)⟩
    exact omittedValuePersistence (0 : ℂ) hconv
      (fun z hz hn => hc ⟨P z, hU.connectedComponentIn hz ▸ hn⟩)
      (Eventually.of_forall fun _ _ hz => profile_nonzero data hz)

open private inverse_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private uniform_comp_on_compact_range from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport

/-- A composition on a patch where the limit of the inner maps takes values
in the open domain of the outer limit. -/
private theorem profile_comp_convergence
    {V W : Set ℂ} {F T : ℂ → ℂ} {Fn Tn : ℕ → ℂ → ℂ} {Df Dt : ℕ → Set ℂ}
    (hW : IsOpen W) (hF : ContinuousOn F W) (hT : ContinuousOn T V) (hm : MapsTo T V W)
    (hf : TendstoLocallyUniformlyOn (freeFilter u) dist Df Fn W F)
    (ht : TendstoLocallyUniformlyOn (freeFilter u) dist Dt Tn V T) :
    TendstoLocallyUniformlyOn (freeFilter u) dist
      (fun n => compDomain (Dt n) (Tn n) (Df n)) (fun n => Fn n ∘ Tn n) V (F ∘ T) := by
  have haux (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) :
      ∃ L : Set ℂ, IsCompact L ∧ L ⊆ W ∧ ∀ᶠ n in freeFilter u, MapsTo (Tn n) K L := by
    have hTK := hK.image_of_continuousOn (hT.mono hKV)
    obtain ⟨L, hL, hTKL, hLW⟩ := exists_compact_between hTK hW
      (image_subset_iff.mpr (hm.mono hKV Subset.rfl))
    obtain ⟨δ, hδ, hδL⟩ := hTK.exists_thickening_subset_open isOpen_interior hTKL
    refine ⟨L, hL, hLW, ?_⟩
    filter_upwards [ht.2 K hK hKV δ hδ] with n hn z hz
    exact interior_subset (hδL (Metric.mem_thickening_iff.mpr
      ⟨T z, mem_image_of_mem T hz, hn z hz⟩))
  constructor
  · intro K hK hKV
    obtain ⟨L, hL, hLW, hmap⟩ := haux K hK hKV
    filter_upwards [ht.1 K hK hKV, hf.1 L hL hLW, hmap] with n hDt hDf hmap
    exact fun z hz => ⟨hDt hz, hDf (hmap hz)⟩
  · intro K hK hKV ε hε
    obtain ⟨L, hL, hLW, hmap⟩ := haux K hK hKV
    have hTU : TendstoUniformlyOn Tn T (freeFilter u) K :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        (ht.2 K hK hKV ε hε).mono fun n hn z hz => by rw [dist_comm]; exact hn z hz
    have hcomp := uniform_comp_on_compact_range hK (hT.mono hKV) hTU
      (by rintro _ ⟨x, hx, rfl⟩; exact hF.continuousAt (hW.mem_nhds (hm (hKV hx))))
    filter_upwards [hf.2 L hL hLW (ε / 2) (by positivity), hmap,
      Metric.tendstoUniformlyOn_iff.mp hcomp (ε / 2) (by positivity)] with n hn hmap hu z hz
    have hd := hu z hz
    change dist (F (T z)) (F (Tn n z)) < ε / 2 at hd
    rw [dist_comm] at hd
    change dist (Fn n (Tn n z)) (F (T z)) < ε
    exact (dist_triangle _ (F (Tn n z)) _).trans_lt (by linarith [hn _ (hmap hz)])

private theorem chartInverse_mapsTo {V : Set ℂ} {F : ℂ → ℂ} :
    MapsTo (chartInverse V F) (F '' V) V := by
  rintro _ ⟨z, hz, rfl⟩
  exact Function.invFunOn_apply_mem hz

private theorem chartInverse_rightInvOn {V : Set ℂ} {F : ℂ → ℂ} :
    RightInvOn (chartInverse V F) F (F '' V) := by
  rintro _ ⟨z, hz, rfl⟩
  exact Function.invFunOn_apply_eq hz

private theorem radial_change_source (data : RadialData h)
    {M : HistoryCriticalPoint f → S → S} (hM : IsRadialCriticalCoordinates M)
    (hh : HasRescaledPatchConvergence h) {c : HistoryCriticalPoint f} {l : ℕ → ℕ}
    (hl : IsRadialPastTime h l) {P : ℂ → ℂ} (hP : HasRadialFiniteLimit data M c l P) :
    let I := chartInverse unitDisk data.parametrization
    HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (fun n => compDomain data.domain I (radialCriticalPrefixDomain data M n (l n) c))
      (fun n => radialCriticalPrefix data M n (l n) c ∘ I) data.domain (P ∘ I) := by
  let I := chartInverse unitDisk data.parametrization
  have hi : HolomorphicOn data.domain I := data.parametrization_image ▸
    (inverse_holomorphic (M := .plane) (N := .plane)
      data.parametrization_univalent.1 data.parametrization_univalent.2)
  have him : MapsTo I data.domain unitDisk := data.parametrization_image ▸ chartInverse_mapsTo
  have hic : ContinuousOn I data.domain := fun z hz =>
    (hi.2 z hz).continuousAt.continuousWithinAt
  have hb := radial_finite_convergence data hM hh hl hP
  refine ⟨hi.1, ?_, ?_⟩
  · filter_upwards [hb.2.1] with n hn
    let D := radialCriticalPrefixDomain data M n (l n) c
    have ho : IsOpen (compDomain data.domain I D) := hic.isOpen_inter_preimage hi.1 hn.1
    exact Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane)
      (holomorphic_restrict (M := .plane) (N := .plane) hi ho inter_subset_left) hn
        (fun z hz => hz.2)
  · refine ⟨?_, ?_⟩
    · intro K hK hKV
      exact (hP.1 (I '' K) (hK.image_of_continuousOn (hic.mono hKV))
        (image_subset_iff.mpr (him.mono hKV Subset.rfl))).mono
        fun n hn z hz => ⟨hKV hz, hn (mem_image_of_mem _ hz)⟩
    · intro K hK hKV ε hε
      exact (hP.2 (I '' K) (hK.image_of_continuousOn (hic.mono hKV))
        (image_subset_iff.mpr (him.mono hKV Subset.rfl)) ε hε).mono
        fun n hn z hz => hn _ (mem_image_of_mem _ hz)

/-- A collision of the scaled critical coordinates is a collision of the
physical prefixes, and the remaining times differ by the positive lag. -/
private theorem radial_actual_prefix_eq (data : RadialData h)
    {M : HistoryCriticalPoint f → S → S} (hM : IsRadialCriticalCoordinates M)
    {n l l' : ℕ} (hlt : l ≤ l') (hN : l' ≤ (h.levels.history n).length)
    (c : HistoryCriticalPoint f) {x y : ℂ}
    (hx : x ∈ radialCriticalPrefixDomain data M n l c)
    (hy : y ∈ radialCriticalPrefixDomain data M n l' c)
    (he : radialCriticalPrefix data M n l c x = radialCriticalPrefix data M n l' c y) :
    (HiRescaledSpec.RescaledHistory.physicalPrefix h (l' - l) n) (data.parametrization x) =
      (HiRescaledSpec.RescaledHistory.physicalPrefix h 0 n) (data.parametrization y) := by
  let p := RatdefsSpec.ratIterate f l (HiRescaledSpec.RescaledHistory.sourceChart h n (data.parametrization x))
  let q := RatdefsSpec.ratIterate f l' (HiRescaledSpec.RescaledHistory.sourceChart h n (data.parametrization y))
  have he' : finiteCoordinate (M c p) = finiteCoordinate (M c q) :=
    (div_left_inj' (Complex.ofReal_ne_zero.mpr (h.units n c).property.ne')).mp he
  obtain ⟨_, _, ⟨A, hA, ht⟩, _, _⟩ := hM c
  have hinj : Function.Injective (M c) := ht.symm ▸ (mobiusMap_bijective A hA).injective
  have hpq : p = q := hinj ((D12Complex.finiteChart.left_inv hx.2.1).symm.trans
    ((congrArg sphereFinite he').trans (D12Complex.finiteChart.left_inv hy.2.1)))
  have htime : (h.levels.history n).length - (l' - l) = (h.levels.history n).length - l' + l := by omega
  have htime' : (h.levels.history n).length = (h.levels.history n).length - l' + l' := by omega
  unfold HiRescaledSpec.RescaledHistory.physicalPrefix
  simp only [Function.comp_apply, Nat.sub_zero]
  change f.val^[(h.levels.history n).length - (l' - l)] _ =
    f.val^[(h.levels.history n).length] _
  rw [htime, Function.iterate_add_apply]
  conv_rhs => rw [htime', Function.iterate_add_apply]
  exact congrArg (f.val^[(h.levels.history n).length - l']) hpq

theorem radialProfile_times_order : radialProfile_times_order_type := by
  intro d f u h data M c l l' P Q hP hQ hne
  let : (freeFilter u).NeBot := u.val.neBot
  have ht : ∀ᶠ n in freeFilter u, l n < l' n ∨ l' n < l n ∨ l n = l' n :=
    Eventually.of_forall fun n => by omega
  rcases u.val.eventually_or.mp ht with hlt | ht
  · exact Or.inl hlt
  rcases u.val.eventually_or.mp ht with hgt | he
  · exact Or.inr hgt
  exfalso
  apply hne
  intro z hz
  have hP' := pointwise_tendsto (M := .plane) (N := .plane) hP hz
  have hQ' := pointwise_tendsto (M := .plane) (N := .plane) hQ hz
  exact tendsto_nhds_unique_of_eventuallyEq hP' hQ'
    (he.mono fun n hn => congrArg (fun t => radialCriticalPrefix data M n t c z) hn)

theorem radialProfile_overlap : radialProfile_overlap_type := by
  classical
  intro d f u h data M hh hM c l l' P Q hl hl' hP hQ hnP hnQ _ hlt z hz w hw he
  let : (freeFilter u).NeBot := u.val.neBot
  let U := data.parametrization
  let O := data.domain
  let J := chartInverse unitDisk U
  let x := U z
  let y := U w
  let Da := fun n => compDomain O J (radialCriticalPrefixDomain data M n (l n) c)
  let Db := fun n => compDomain O J (radialCriticalPrefixDomain data M n (l' n) c)
  let An := fun n => radialCriticalPrefix data M n (l n) c ∘ J
  let Bn := fun n => radialCriticalPrefix data M n (l' n) c ∘ J
  let A := P ∘ J
  let B := Q ∘ J
  have hh' := hh.elim And.left And.left
  have hpatch := profile_patch_convergence hh
  have hcA : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) Da An O A :=
    radial_change_source data hM hpatch hl hP
  have hcB : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u) Db Bn O B :=
    radial_change_source data hM hpatch hl' hQ
  have hA := holomorphicLimit hcA
  have hB := holomorphicLimit hcB
  have huimage : Set.image U unitDisk = O := data.parametrization_image
  have hJO : MapsTo J O unitDisk := huimage ▸ chartInverse_mapsTo
  have hUJ : RightInvOn J U O := huimage ▸ chartInverse_rightInvOn
  have hJU : LeftInvOn J U unitDisk := data.parametrization_univalent.2.leftInvOn_invFunOn
  have hUO : MapsTo U unitDisk O := by
    intro v hv
    rw [← huimage]
    exact mem_image_of_mem _ hv
  have hJOinj := hUJ.injOn
  have hiA : InjOn A O := (radial_finite_injective data hM hpatch hl hP hnP).comp hJOinj hJO
  have hiB : InjOn B O := (radial_finite_injective data hM hpatch hl' hQ hnQ).comp hJOinj hJO
  have hx : x ∈ O := hUO hz
  have hy : y ∈ O := hUO hw
  have hxy : A x = B y := by
    change P (J (U z)) = Q (J (U w))
    rw [hJU hz, hJU hw]
    exact he
  have hdegree := degree_one_of_injOn hB hiB hy
  obtain ⟨r, s, hr, hs, hinv⟩ := regularInverseGermConvergence () () hcB hy
    (mem_univ y) (mem_univ (B y)) hdegree
  let D := ball y r
  let W := ball (B y) s
  let In := fun n => chartInverse D (Bn n)
  let I := chartInverse D B
  have hinv' : closedBall y r ⊆ O ∧ InjOn B D ∧ W ⊆ B '' D ∧
      (∀ᶠ n in freeFilter u, closedBall y r ⊆ Db n ∧ InjOn (Bn n) D ∧ W ⊆ Bn n '' D) ∧
      HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
        (fun _ => W) In W I := by
    have hcoord (g : ℂ → ℂ) : coordinateMap (M := .plane) (N := .plane) () () g = g := rfl
    simpa [coordinateDomain, chart, hcoord, D, W, In, I] using hinv
  obtain ⟨hDO, _, hWI, hin, hcI⟩ := hinv'
  have hi := holomorphicLimit hcI
  have hAx : A x ∈ W := hxy ▸ mem_ball_self hs
  have hsmall : O ∩ A ⁻¹' W ∈ 𝓝 x :=
    inter_mem (hA.1.mem_nhds hx) ((hA.2 x hx).continuousAt (ball_mem_nhds _ hs |> fun hW =>
      show W ∈ 𝓝 (A x) from hxy.symm ▸ hW))
  obtain ⟨δ, hδ, hV⟩ := Metric.mem_nhds_iff.mp hsmall
  let V := ball x δ
  let T := I ∘ A
  let Tn := fun n => In n ∘ An n
  let DT := fun n => compDomain (Da n) (An n) W
  have hVO : V ⊆ O := hV.trans inter_subset_left
  have hAW : MapsTo A V W := fun v hv => (hV hv).2
  have hIO : MapsTo I W O := fun v hv => hDO (ball_subset_closedBall (chartInverse_mapsTo (hWI hv)))
  have hTO := hIO.comp hAW
  have hTA : UnivalentOn V T := by
    refine ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane)
      (holomorphic_restrict (M := .plane) (N := .plane) hA isOpen_ball hVO) hi hAW, ?_⟩
    exact ((chartInverse_rightInvOn (V := D) (F := B)).injOn.mono hWI).comp
      (hiA.mono hVO) hAW
  have hTx : T x = y := by
    change I (A x) = y
    rw [hxy]
    exact hiB.mono (ball_subset_closedBall.trans hDO) |>.leftInvOn_invFunOn (mem_ball_self hr)
  have hBA : EqOn (B ∘ T) A V :=
    fun v hv => chartInverse_rightInvOn (hWI (hAW hv))
  have hconvT : TendstoLocallyUniformlyOn (freeFilter u) dist DT Tn V T := by
    apply profile_comp_convergence (show IsOpen W from isOpen_ball)
      (fun v hv => (hi.2 v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hA.2 v (hVO hv)).continuousAt.continuousWithinAt) hAW hcI.2.2
    exact ⟨fun K hK hKV => hcA.2.2.1 K hK (hKV.trans hVO),
      fun K hK hKV => hcA.2.2.2 K hK (hKV.trans hVO)⟩
  let k : RescaledLagSequence h := ⟨fun n => l' n - l n, by
    filter_upwards [hl'] with n hn
    exact (Nat.sub_le _ _).trans hn.2.le⟩
  let j : RescaledLag h := Quotient.mk _ k
  have hj : IsPositiveRescaledLag j :=
    ⟨k, rfl, hlt.mono fun n hn => Nat.sub_pos_of_lt hn⟩
  have hF := rescaledFullHolomorphicConvergence hpatch
  have hFhol := holomorphicLimit hF
  have hconv := profile_comp_convergence (u := u) hF.1
    (fun v hv => (hFhol.2 v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hTA.1.2 v hv).continuousAt.continuousWithinAt)
    (hTO.mono Subset.rfl data.subset_kernel) hF.2.2 hconvT
  have hactual : ∀ᶠ n in freeFilter u, ∀ v ∈ compDomain (DT n) (Tn n)
      (HiRescaledSpec.RescaledHistory.prefixDomain h 0 n),
      v ∈ HiRescaledSpec.RescaledHistory.prefixDomain h (k.val n) n ∧
      HiRescaledSpec.RescaledHistory.prefix h (k.val n) n v =
        HiRescaledSpec.RescaledHistory.prefix h 0 n (Tn n v) := by
    filter_upwards [hin, hlt, hl'] with n hn hln hn'
    intro v hv
    have hW : An n v ∈ W := hv.1.2
    have hTnD : Tn n v ∈ D := chartInverse_mapsTo (hn.2.2 hW)
    have hBAn : Bn n (Tn n v) = An n v :=
      chartInverse_rightInvOn (hn.2.2 hW)
    have hDb : Tn n v ∈ Db n := hn.1 (ball_subset_closedBall hTnD)
    have hphys := radial_actual_prefix_eq data hM hln.le hn'.2.le c
      (x := J v) (y := J (Tn n v)) hv.1.1.2 hDb.2 hBAn.symm
    have hveq : U (J v) = v := hUJ hv.1.1.1
    have hteq : U (J (Tn n v)) = Tn n v := hUJ hDb.1
    change HiRescaledSpec.RescaledHistory.physicalPrefix h (l' n - l n) n (U (J v)) =
      HiRescaledSpec.RescaledHistory.physicalPrefix h 0 n (U (J (Tn n v))) at hphys
    rw [hveq, hteq] at hphys
    refine ⟨?_, congrArg (chartInverse univ (HiRescaledSpec.RescaledHistory.terminalChart h n)) hphys⟩
    change HiRescaledSpec.RescaledHistory.physicalPrefix h (l' n - l n) n v ∈
      range (HiRescaledSpec.RescaledHistory.terminalChart h n)
    rw [hphys]
    exact hv.2
  have hVker := hVO.trans data.subset_kernel
  have hlocal : HasRescaledPrefixLimitOn j V (h.F ∘ T) := by
    refine ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane)
      hTA.1 hFhol (hTO.mono Subset.rfl data.subset_kernel), k, rfl, ?_, ?_⟩
    · intro K hK hKV
      filter_upwards [hconv.1 K hK hKV, hactual] with n hn ha v hv
      exact (ha v (hn hv)).1
    · intro K hK hKV ε hε
      filter_upwards [hconv.1 K hK hKV, hconv.2 K hK hKV ε hε, hactual] with n hn he ha v hv
      rw [(ha v (hn hv)).2]
      exact he v hv
  have hsour : ∀ᶠ n in freeFilter u,
      (h.levels.history n).source ∈ (D12Complex.sphereCoordinate h.sourceCoord).source :=
    hh'.2.2.1.choose_spec.2.2.mono fun n hn => hn.1
  have hscale : match h.terminal with
      | .positiveScale => True
      | .smallerScale _ _ _ s _ => ScaleIsLittleO (freeFilter u) s h.r := by
    rcases hh with hp | hsm
    · simp [hp.2.1]
    · have hs := hsm.2
      cases ht : h.terminal <;> simp only [ht] at hs ⊢
      exact hs.2.2.1
  obtain ⟨H, hH, hHT⟩ := rescaledPrefixLimitExtension hpatch hsour hh'.2.2.2.2.2.1
    hscale hh'.2.2.2.2.2.2.2.1 j V (h.F ∘ T) isOpen_ball
    ⟨x, mem_ball_self hδ⟩ hVker hlocal
  have hrel : IsRescaledLocalRelation j V T :=
    ⟨⟨x, δ, hδ, rfl⟩, hVker, hTA, hTO.mono Subset.rfl (radial_domain_regular data),
      H, hH, hHT⟩
  obtain ⟨a, b, ha, hab⟩ := rescaledLocalRelation_affine hh' hrel
  let L := fun v : ℂ => (a : ℂ) * v + b
  have hL : UnivalentOn V L := by
    have hd (v : ℂ) : HasDerivAt L (a : ℂ) v := by
      simpa [L] using ((hasDerivAt_id v).const_mul (a : ℂ)).add_const b
    refine ⟨⟨isOpen_ball, fun v _ => (hd v).differentiableAt⟩, ?_⟩
    intro v hv v' hv' heq
    exact hTA.2 hv hv' ((hab hv).trans (heq.trans (hab hv').symm))
  have hLrel : IsRescaledLocalRelation j V L := by
    refine ⟨hrel.1, hVker, hL, ?_, H, hH, ?_⟩
    · intro v hv
      exact (show T v = L v from hab hv) ▸ hrel.2.2.2.1 hv
    · intro v hv
      exact (hHT hv).trans (congrArg h.F (hab hv))
  have hxV : x ∈ V := mem_ball_self hδ
  have hLx : L x = y := (hab hxV).symm.trans hTx
  refine ⟨k, V, a, b, Eventually.of_forall fun _ => rfl,
    hj, hxV, hVO, fun v hv => hab hv ▸ hTO hv, hLrel, hLx, ha, ?_⟩
  have hVevent : ∀ᶠ v in 𝓝 x, v ∈ V := isOpen_ball.mem_nhds hxV
  have hzevent : ∀ᶠ v in 𝓝 z, v ∈ unitDisk := isOpen_ball.mem_nhds hz
  have hwevent : ∀ᶠ v in 𝓝 w, v ∈ unitDisk := isOpen_ball.mem_nhds hw
  have hdT : deriv T x = (a : ℂ) := by
    have hdL : HasDerivAt L (a : ℂ) x := by
      simpa [L] using ((hasDerivAt_id x).const_mul (a : ℂ)).add_const b
    exact (hdL.congr_of_eventuallyEq
      (hVevent.mono fun v hv => hab hv)).deriv
  have hdAB : deriv A x = deriv B y * (a : ℂ) := by
    have hd' : HasDerivAt (B ∘ T) (deriv B y * deriv T x) x := by
      simpa only [hTx] using
        ((hB.2 (T x) (hTO hxV)).hasDerivAt.comp x (hTA.1.2 x hxV).hasDerivAt)
    calc
      deriv A x = deriv B y * deriv T x :=
        (hd'.congr_of_eventuallyEq (hVevent.mono fun v hv => (hBA hv).symm)).deriv
      _ = deriv B y * (a : ℂ) := by rw [hdT]
  have hdP : deriv P z = deriv A x * deriv U z := by
    have hd := (hA.2 x hx).hasDerivAt.comp z (data.parametrization_univalent.1.2 z hz).hasDerivAt
    exact (hd.congr_of_eventuallyEq
      (hzevent.mono fun v hv =>
        by change P v = P (J (U v)); rw [hJU hv])).deriv
  have hdQ : deriv Q w = deriv B y * deriv U w := by
    have hd := (hB.2 y hy).hasDerivAt.comp w (data.parametrization_univalent.1.2 w hw).hasDerivAt
    exact (hd.congr_of_eventuallyEq
      (hwevent.mono fun v hv =>
        by change Q v = Q (J (U v)); rw [hJU hv])).deriv
  have hz' : deriv U z ≠ 0 := plane_deriv_ne_zero data.parametrization_univalent hz
  have hw' : deriv U w ≠ 0 := plane_deriv_ne_zero data.parametrization_univalent hw
  have hb' := plane_deriv_ne_zero ⟨hB, hiB⟩ hy
  have hq0 : Q w ≠ 0 := by
    have hc := radial_finite_convergence data hM hpatch hl' hQ
    exact omittedValuePersistence (0 : ℂ) hc
      (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) isOpen_ball
        (radial_finite_injective data hM hpatch hl' hQ hnQ))
      (Eventually.of_forall fun _ _ hz => profile_nonzero data hz) w hw
  change (a : ℂ) = (deriv P z / (P z * deriv U z)) / (deriv Q w / (Q w * deriv U w))
  rw [hdP, hdQ, hdAB, he]
  field_simp [hz', hw', hb', hq0]

end YeChenII
