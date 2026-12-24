import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiContinuation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiExit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiExitShift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiNonreturn
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrRadial
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrRadialEst
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

open Set Filter Metric MeasureTheory Function
open scoped Topology Real

noncomputable section

namespace YeChenII

open DiskSpec CoverdefsSpec HiRescaledSpec RatdefsSpec LimitSpec HiRadialDataSpec
open HiContinuationSpec HiExitSpec HiNonreturnSpec TrRadialSpec TrRadialEstSpec
open private rescaledKernel_domain plane_holomorphic_analytic eventual_tendsto_apply
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
open private kernel_radius_bound from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiExitShift
open private radial_mem_unit radial_sub_norm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrRadialEst
open private level_antitone from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiLevelSequence

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}

private abbrev sourceComponent (h : HiRescaledSpec.RescaledHistory f u) (α : ℝ) : Set ℂ :=
  match h.terminal with
  | .positiveScale => h.positiveComponent α
  | .smallerScale .. => h.kernel

private theorem component_data (hh : HasRescaledHistory h) {α : ℝ}
    (hα : h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀) :
    IsOpen (sourceComponent h α) ∧ IsConnected (sourceComponent h α) ∧
      sourceComponent h α ⊆ h.kernel := by
  have hB := rescaledKernel_domain hh
  have hF := plane_holomorphic_analytic hh.2.2.2.2.2.2.1.1
  cases ht : h.terminal with
  | positiveScale =>
    have ho : IsOpen (h.kernel ∩ h.F ⁻¹' disk 0 α) :=
      hF.continuousOn.isOpen_inter_preimage hB.1 isOpen_ball
    have h0 : (0 : ℂ) ∈ h.kernel ∩ h.F ⁻¹' disk 0 α :=
      ⟨mem_connectedComponentIn hh.2.2.2.1.2.1, mem_ball_zero_iff.mpr (hα ht).1⟩
    simpa only [sourceComponent, ht] using
      (show IsOpen (h.positiveComponent α) ∧ IsConnected (h.positiveComponent α) ∧
        h.positiveComponent α ⊆ h.kernel from
        ⟨ho.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr h0,
          (connectedComponentIn_subset _ _).trans inter_subset_left⟩)
  | smallerScale => simpa only [sourceComponent, ht] using ⟨hB.1, hB.2, Subset.rfl⟩

private theorem prefix_limit_unique {j : RescaledLag h} {F G : ℂ → ℂ}
    (hF : HasRescaledPrefixLimit j F) (hG : HasRescaledPrefixLimit j G) :
    EqOn F G h.kernel := by
  let : NeBot (freeFilter u) := u.val.neBot
  obtain ⟨_, k, hk, hc⟩ := hF
  obtain ⟨_, l, hl, hc'⟩ := hG
  have he : k.val =ᶠ[freeFilter u] l.val := Quotient.exact (hk.trans hl.symm)
  intro z hz
  exact tendsto_nhds_unique (eventual_tendsto_apply hc hz)
    ((eventual_tendsto_apply hc' hz).congr' (he.symm.mono fun n hn => by rw [hn]))

private theorem radial_approach (θ : ℝ) :
    Tendsto (fun t => HiRadialWeightSpec.radialPoint t θ) (𝓝[<] (1 : ℝ))
      (𝓝[approachRegion θ 2] (HiRadialWeightSpec.radialPoint 1 θ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun t : ℝ => HiRadialWeightSpec.radialPoint t θ) := by
      unfold HiRadialWeightSpec.radialPoint
      fun_prop
    exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    refine ⟨radial_mem_unit ht.1.le ht.2 θ, ?_⟩
    rw [radial_sub_norm, abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
    have hn : ‖HiRadialWeightSpec.radialPoint t θ‖ = t := by
      simp [HiRadialWeightSpec.radialPoint, Complex.norm_exp, abs_of_pos ht.1]
    rw [hn]
    linarith [ht.2]

private theorem radius_tendsto_boundary (hh : HasRescaledHistory h) {z : ℝ → ℂ} {w : ℂ}
    (hw : w ∈ frontier h.kernel) (hz : Tendsto z (𝓝[<] (1 : ℝ)) (𝓝 w))
    (hzB : ∀ᶠ t in 𝓝[<] (1 : ℝ), z t ∈ h.kernel) :
    Tendsto (fun t => planeCoveringRadius h.kernel (z t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨_, _, _, hc⟩ := hh.2.2.1
  obtain ⟨_, l, hl, hle⟩ := kernel_radius_bound hh.2.2.2.1 (hc.mono fun _ hn => hn.1)
  have hu : Tendsto (fun t => dist (z t) w / l) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (hz.dist (tendsto_const_nhds (x := w))).div_const l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun t => by
      change 0 ≤ CoverdefsSpec.planeCoveringRadius h.kernel (z t)
      unfold CoverdefsSpec.planeCoveringRadius
      split
      · exact norm_nonneg _
      · exact le_rfl
  · filter_upwards [hzB] with t ht
    exact (le_div_iff₀ hl).2 (by
      rw [mul_comm]
      exact (hle _ ht).trans (infDist_le_dist_of_mem hw))

private theorem boundary_log_lower_bound {g : ℂ → ℂ} {gstar : ℝ → ℂ}
    {y : ℂ} {s : ℝ} (hs : 0 < s)
    (hn : ∀ᵐ θ : ℝ ∂volume, s ≤ ‖gstar θ - y‖)
    (hi : IntegrableOn (fun θ => Real.log ‖gstar θ - y‖) (Ioc 0 (2 * π)))
    (he : (2 * π)⁻¹ * (∫ θ in Ioc 0 (2 * π), Real.log ‖gstar θ - y‖) =
      Real.log ‖g 0 - y‖) : Real.log s ≤ Real.log ‖g 0 - y‖ := by
  have hp : 0 < 2 * π := by positivity
  have hm : (volume.restrict (Ioc 0 (2 * π))).real univ = 2 * π := by
    simp [Measure.real, Real.volume_Ioc, Real.pi_pos.le]
  have hi' := integral_mono_ae (integrable_const (Real.log s)) hi
    ((ae_restrict_of_ae hn).mono fun θ hθ => Real.log_le_log hs hθ)
  rw [integral_const, hm, smul_eq_mul] at hi'
  rw [← he]
  calc
    Real.log s = (2 * π)⁻¹ * ((2 * π) * Real.log s) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hi' (inv_nonneg.mpr hp.le)

private theorem exit_radial_contradiction
    (radialTest : radialBoundaryTest_type)
    (hs : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    {α : ℝ} (hα : h.terminal = .positiveScale → α < h.α₀)
    {O : Set ℂ} {H : ℂ → ℂ} {y : ℂ} {r R s : ℝ}
    (hr : 0 < r) (hrR : r < R) (hy : y ∈ frontier h.kernel)
    (hO : IsDomain O) (hsc : IsSimplyConnected O)
    (hOB : O ⊆ h.kernel) (hyO : y ∈ closure O)
    (hfront : frontier O ∩ disk y r ⊆ frontier h.kernel)
    (hF : UnivalentOn O h.F) (hH : HolomorphicOn (disk y R) H)
    (he : EqOn h.F H O) (hgap : HasRescaledRelationGap h O)
    (hcompact : h.terminal = .positiveScale → H '' closedBall y r ⊆ disk (H y) s)
    (hshifts : h.terminal = .positiveScale → ∃ j₀ : ℕ → ℕ, ∀ᶠ n in freeFilter u,
      h.terminalChart n '' disk (H y) s ⊆ (h.levels.history n).level (j₀ n) ∧
      MapsTo (ratIterate f (j₀ n)) (h.terminalChart n '' disk (H y) s)
        (h.terminalChart n '' disk 0 α)) : False := by
  have hh := hs.elim And.left And.left
  have hyB : y ∉ h.kernel := by
    have hy' := hy
    rw [(rescaledKernel_domain hh).1.frontier_eq] at hy'
    exact hy'.2
  have hyO' : y ∉ O := fun hm => hyB (hOB hm)
  have hproper : O ≠ univ := fun e => hyO' (e ▸ mem_univ y)
  obtain ⟨p, hp, hpy⟩ := Metric.mem_closure_iff.mp hyO (r / 8) (by positivity)
  obtain ⟨g', g, hg, _, hg₀, _, _⟩ := normalized_riemann_pair O hO hsc hproper p hp
  have hinv : LeftInvOn g' g unitDisk := hg.2.2.2.2.2
  have hgu : UnivalentOn unitDisk g := ⟨hg.2.1, hinv.injOn⟩
  have hgi : g '' unitDisk = O := by
    refine Subset.antisymm hg.2.2.2.1.image_subset ?_
    intro w hw
    exact ⟨g' w, hg.2.2.1 hw, hg.2.2.2.2.1 hw⟩
  let data : RadialData h := ⟨O, hOB, hsc, hF, g, hgu, hgi⟩
  obtain ⟨_, _, _, _, hest⟩ := radialEstimates
  obtain ⟨gstar, hconv, hmean, _⟩ := hest g hgu
  obtain ⟨_, hi, hm⟩ := hmean y (hgi.symm ▸ hyO')
  have hbound : ∀ᵐ θ : ℝ ∂volume, r / 2 ≤ ‖gstar θ - y‖ := by
    filter_upwards [hconv, radialTest data α hs hα hgap] with θ hθ hgood
    by_contra! hclose
    have hwn : gstar θ ∈ disk y r :=
      mem_ball.mpr (by rw [dist_eq_norm]; linarith)
    have hwB : gstar θ ∈ frontier h.kernel :=
      hfront ⟨hgi ▸ hθ.1, hwn⟩
    let z := HiRadialDataSpec.RadialData.sourcePoint data θ
    have hlim : Tendsto z (𝓝[<] (1 : ℝ)) (𝓝 (gstar θ)) :=
      (hθ.2 2 (by norm_num)).comp (radial_approach θ)
    have hzO : ∀ᶠ t in 𝓝[<] (1 : ℝ), z t ∈ O := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact hg.2.2.2.1 (radial_mem_unit ht.1.le ht.2 θ)
    have hder : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        deriv h.F (z t) = deriv H (z t) := by
      filter_upwards [hzO] with t ht
      have he' : h.F =ᶠ[𝓝 (z t)] H :=
        Filter.eventually_of_mem (hO.2.1.mem_nhds ht) he
      exact he'.deriv_eq
    have hwR : gstar θ ∈ disk y R := ball_subset_ball hrR.le hwn
    have hHa := plane_holomorphic_analytic hH _ hwR
    have hvl : Tendsto (fun t => h.F (z t))
        (𝓝[<] (1 : ℝ)) (𝓝 (H (gstar θ))) :=
      (hHa.continuousAt.tendsto.comp hlim).congr' (hzO.mono fun _ ht => (he ht).symm)
    have hdlim : Tendsto (fun t => ‖deriv h.F (z t)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖deriv H (gstar θ)‖) :=
      (hHa.deriv.continuousAt.norm.tendsto.comp hlim).congr'
        (hder.mono fun _ ht => congrArg norm ht.symm)
    have hRlim := radius_tendsto_boundary hh hwB hlim (hzO.mono fun _ ht => hOB ht)
    have hprod : Tendsto (fun t =>
        (↑(planeCoveringRadius h.kernel (z t) *
          ‖deriv h.F (z t)‖) : EReal)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul, EReal.coe_zero] using
        continuous_coe_real_ereal.continuousAt.tendsto.comp (hRlim.mul hdlim)
    apply hgood
    refine ⟨gstar θ, hwB, H (gstar θ), hlim, hvl, hprod.liminf_eq, ?_⟩
    cases ht : h.terminal with
    | smallerScale => trivial
    | positiveScale =>
      have hval : H (gstar θ) ∈ disk (H y) s :=
        hcompact ht (mem_image_of_mem H (ball_subset_closedBall hwn))
      obtain ⟨e, he₀, hes⟩ := Metric.isOpen_iff.mp isOpen_ball _ hval
      obtain ⟨j₀, hj₀⟩ := hshifts ht
      refine ⟨e, he₀, j₀, hj₀.mono fun n hn => ?_⟩
      exact ⟨(image_mono hes).trans hn.1, hn.2.mono_left (image_mono hes)⟩
  have hlow := boundary_log_lower_bound (by positivity : 0 < r / 2) hbound hi hm
  rw [hg₀] at hlow
  have hp0 : 0 < ‖p - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hp hyO'))
  rw [dist_comm y p, dist_eq_norm] at hpy
  exact (not_lt_of_ge hlow) (Real.log_lt_log hp0 (by linarith))

private theorem component_frontier {U : Set ℂ} {a w : ℂ}
    (ho : IsOpen U) (ha : a ∈ U) (hw : w ∈ frontier (connectedComponentIn U a)) :
    w ∉ U := by
  intro hwu
  let a' : U := ⟨a, ha⟩
  let w' : U := ⟨w, hwu⟩
  have he : connectedComponentIn U a =
      Subtype.val '' connectedComponent a' := connectedComponentIn_eq_image ha
  have hw' : w' ∈ closure (connectedComponent a') := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← he]
    exact hw.1
  have hm : w ∈ connectedComponentIn U a :=
    he.symm ▸ mem_image_of_mem Subtype.val (isClosed_connectedComponent.closure_subset hw')
  exact hw.2 ((ho.connectedComponentIn).interior_eq.symm ▸ hm)

private theorem continue_affine_relation
    (exitNeighborhood : rescaledExitNeighborhood_type)
    (exitGap : rescaledExitRelationGap_type)
    (radialTest : radialBoundaryTest_type)
    (α : ℝ) (hs : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    (hα : h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀)
    {j : RescaledLag h} {V : Set ℂ} {T G : ℂ → ℂ}
    (hrel : IsRescaledLocalRelation j V T)
    (hVC : V ⊆ sourceComponent h α) (hTC : MapsTo T V (sourceComponent h α))
    (hG : HasRescaledPrefixLimit j G) (he : EqOn G (h.F ∘ T) V)
    (a : ℝ) (b : ℂ) (ha : a ≠ 0) (hT : EqOn T (fun z => (a : ℂ) * z + b) V) :
    let L := fun z : ℂ => (a : ℂ) * z + b
    MapsTo L (sourceComponent h α) h.kernel ∧ EqOn G (h.F ∘ L) (sourceComponent h α) := by
  let C := sourceComponent h α
  intro L
  have hh := hs.elim And.left And.left
  have hB := rescaledKernel_domain hh
  have hC := component_data hh hα
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  let Li := fun z : ℂ => (z - b) / (a : ℂ)
  have hLiL (z : ℂ) : Li (L z) = z := by simp [Li, L, haC]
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
  have hLa : ∀ z, AnalyticAt ℂ L z := fun _ => (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hLiA : ∀ z, AnalyticAt ℂ Li z := fun _ => (analyticAt_id.sub analyticAt_const).div_const
  have hmap : MapsTo L C h.kernel := by
    by_contra hn
    have hx : (L '' C \ h.kernel).Nonempty := by
      change ¬ ∀ z ∈ C, L z ∈ h.kernel at hn
      push Not at hn
      obtain ⟨z, hz, hz'⟩ := hn
      exact ⟨L z, mem_image_of_mem L hz, hz'⟩
    obtain ⟨G₁, hG₁, _, x, hxV, y, hy, p, hp, hpB, he₁, hshift⟩ :=
      rescaledLocalRelation_exitShift α hh hα hrel a b ha hT hVC hTC hx
    let U := L '' C
    let H := G₁ ∘ Li
    have hUo : IsOpen U := by rw [show U = Li ⁻¹' C from hLimg C]; exact hC.1.preimage hLic
    have hHol : HolomorphicOn U H := by
      refine ⟨hUo, fun w hw => ?_⟩
      have hwC : Li w ∈ C := by rwa [show U = Li ⁻¹' C from hLimg C] at hw
      exact ((plane_holomorphic_analytic hG₁.1 _ (hC.2.2 hwC)).comp (hLiA w)).differentiableAt
    have hyreg : deriv H y ≠ 0 := by simpa using (hp 1).2
    have hshift' : ∃ s : ℝ, (h.terminal = .positiveScale → 0 < s) ∧
        (h.terminal = .positiveScale → ∃ j₀ : ℕ → ℕ, ∀ᶠ n in freeFilter u,
          h.terminalChart n '' disk (H y) s ⊆ (h.levels.history n).level (j₀ n) ∧
          MapsTo (ratIterate f (j₀ n)) (h.terminalChart n '' disk (H y) s)
            (h.terminalChart n '' disk 0 α)) := by
      by_cases ht : h.terminal = .positiveScale
      · obtain ⟨s, hs₀, k, _, hk⟩ := hshift ht
        exact ⟨s, fun _ => hs₀, fun _ => ⟨k.val, hk⟩⟩
      · exact ⟨1, fun _ => one_pos, fun e => (ht e).elim⟩
    obtain ⟨s, hs₀, hshifts⟩ := hshift'
    have hW₀ (ht : h.terminal = .positiveScale) :
        ∀ᶠ n in freeFilter u, h.terminalChart n '' disk (H y) s ⊆
          (h.levels.history n).level 0 := by
      obtain ⟨k, hk⟩ := hshifts ht
      exact hk.mono fun n hn => hn.1.trans (level_antitone _ (Nat.zero_le (k n)))
    obtain ⟨r, R, hr, hrR, hRU, hHu, hcompact, t₀, ht₀, htail, hyO, hsc, hFu, heO⟩ :=
      exitNeighborhood hs p hUo hHol hy hyreg (fun t => (hp t).1) hpB he₁ s hs₀ hW₀
    let D := disk y r ∩ h.kernel
    let O := connectedComponentIn D (p t₀)
    have hDo : IsOpen D := isOpen_ball.inter hB.1
    have hOD : O ⊆ D := connectedComponentIn_subset _ _
    have hpO : p t₀ ∈ O := htail t₀ le_rfl ht₀
    have hO : IsDomain O := ⟨⟨_, hpO⟩, hDo.connectedComponentIn,
      isPreconnected_connectedComponentIn⟩
    have hfront : frontier O ∩ disk y r ⊆ frontier h.kernel := by
      rintro w ⟨hw, hwr⟩
      rw [hB.1.frontier_eq]
      exact ⟨closure_mono (hOD.trans inter_subset_right) hw.1,
        fun hwB => component_frontier hDo (hOD hpO) hw ⟨hwr, hwB⟩⟩
    have hOB := hOD.trans inter_subset_right
    have hOr := hOD.trans inter_subset_left
    exact exit_radial_contradiction radialTest hs (fun e => (hα e).2)
      hr hrR hy hO hsc hOB hyO hfront hFu hHu.1 heO
      (exitGap hs hr hrR hO hOr hOB hHu heO) (fun e => (hcompact e).2) hshifts
  refine ⟨hmap, ?_⟩
  have hFA := plane_holomorphic_analytic hh.2.2.2.2.2.2.1.1
  have hGL : AnalyticOnNhd ℂ (h.F ∘ L) C :=
    fun z hz => (hFA _ (hmap hz)).comp (hLa z)
  obtain ⟨v, r, hr, rfl⟩ := hrel.1
  have hv : v ∈ disk v r := mem_ball_self hr
  refine ((plane_holomorphic_analytic hG.1).mono hC.2.2).eqOn_of_preconnected_of_eventuallyEq
    hGL hC.2.1.isPreconnected (hVC hv) ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hv] with z hz
  exact (he hz).trans (congrArg h.F (hT hz))

private theorem affine_maps_component {α : ℝ}
    {L : ℂ → ℂ} (hc : Continuous L) (hpre : IsPreconnected (sourceComponent h α))
    (hmap : MapsTo L (sourceComponent h α) h.kernel)
    (he : EqOn h.F (h.F ∘ L) (sourceComponent h α))
    {z : ℂ} (hz : z ∈ sourceComponent h α) (hzL : L z ∈ sourceComponent h α) :
    MapsTo L (sourceComponent h α) (sourceComponent h α) := by
  cases ht : h.terminal with
  | smallerScale => simpa only [sourceComponent, ht] using hmap
  | positiveScale =>
    let Q := h.kernel ∩ h.F ⁻¹' disk 0 α
    have hz' : z ∈ connectedComponentIn Q 0 := by simpa [sourceComponent, ht, Q, HiRescaledSpec.RescaledHistory.positiveComponent] using hz
    have hzL' : L z ∈ connectedComponentIn Q 0 := by simpa [sourceComponent, ht, Q, HiRescaledSpec.RescaledHistory.positiveComponent] using hzL
    have hsub : L '' sourceComponent h α ⊆ Q := by
      rintro _ ⟨w, hw, rfl⟩
      have hw' : w ∈ connectedComponentIn Q 0 := by simpa [sourceComponent, ht, Q, HiRescaledSpec.RescaledHistory.positiveComponent] using hw
      have hq := (connectedComponentIn_subset _ _ hw').2
      exact ⟨hmap hw, by simpa only [mem_preimage, he hw, Function.comp_apply] using hq⟩
    have hinc := (hpre.image L hc.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem L hz) hsub
    rw [← connectedComponentIn_eq hzL'] at hinc
    intro w hw
    simpa [sourceComponent, ht, Q, HiRescaledSpec.RescaledHistory.positiveComponent] using hinc (mem_image_of_mem L hw)

private theorem affine_zero_lag_automorphism
    (exitNeighborhood : rescaledExitNeighborhood_type)
    (exitGap : rescaledExitRelationGap_type)
    (radialTest : radialBoundaryTest_type)
    (α : ℝ) (hs : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    (hα : h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀)
    {V : Set ℂ} {T : ℂ → ℂ} (hrel : IsRescaledLocalRelation (RescaledLag.zero h) V T)
    (hVC : V ⊆ sourceComponent h α) (hTC : MapsTo T V (sourceComponent h α))
    (a : ℝ) (b : ℂ) (ha : a ≠ 0) (hT : EqOn T (fun z => (a : ℂ) * z + b) V) :
    let L := fun z : ℂ => (a : ℂ) * z + b
    L '' sourceComponent h α = sourceComponent h α ∧
      EqOn h.F (h.F ∘ L) (sourceComponent h α) := by
  let C := sourceComponent h α
  intro L
  have hh := hs.elim And.left And.left
  have hC := component_data hh hα
  have hlim := hh.2.2.2.2.2.2.1
  have hFA := plane_holomorphic_analytic hlim.1
  have hG : EqOn h.F (h.F ∘ T) V := by
    obtain ⟨G, hG, hGe⟩ := hrel.2.2.2.2
    exact ((prefix_limit_unique hlim hG).mono hrel.2.1).trans hGe
  have hcont := continue_affine_relation exitNeighborhood exitGap radialTest (h := h)
  have ⟨hmap, he⟩ := hcont α hs hα (G := h.F) hrel hVC hTC hlim hG a b ha hT
  obtain ⟨⟨v, r, hr, rfl⟩, hVB, _, hreg, _⟩ := hrel
  have hTL : EqOn T L (disk v r) := hT
  have hv : v ∈ disk v r := mem_ball_self hr
  have hLv : L v ∈ C := by rw [← hTL hv]; exact hTC hv
  have hLc : Continuous L := by dsimp [L]; fun_prop
  have hLL := affine_maps_component hLc hC.2.1.isPreconnected hmap he (hVC hv) hLv
  let a' : ℝ := a⁻¹
  let b' : ℂ := -(a' : ℂ) * b
  let Li := fun z : ℂ => (a' : ℂ) * z + b'
  have ha' : a' ≠ 0 := inv_ne_zero ha
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hinv : (a' : ℂ) = (a : ℂ)⁻¹ := by simp [a']
  have hLiL (z : ℂ) : Li (L z) = z := by
    dsimp [Li, b', L]
    rw [hinv]
    field_simp
    ring
  have hLLi (z : ℂ) : L (Li z) = z := by
    dsimp [Li, b', L]
    rw [hinv]
    field_simp
    ring
  have hLic : Continuous Li := by dsimp [Li]; fun_prop
  have hLiDeriv (w : ℂ) : HasDerivAt Li (a' : ℂ) w := by
    simpa [Li] using ((hasDerivAt_id w).const_mul (a' : ℂ)).add_const b'
  have hLDeriv (w : ℂ) : HasDerivAt L (a : ℂ) w := by
    simpa [L] using ((hasDerivAt_id w).const_mul (a : ℂ)).add_const b
  have hpatch : EqOn h.F (h.F ∘ L) (disk v r) :=
    fun w hw => (hG hw).trans (congrArg h.F (hT hw))
  have hreg' (w : ℂ) (hw : w ∈ disk v r) : deriv h.F w ≠ 0 := by
    have hFw : h.F =ᶠ[𝓝 w] h.F ∘ L :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hpatch
    have hwL : L w ∈ h.kernel := by rw [← hTL hw]; exact (hreg hw).1
    have hder := ((hFA _ hwL).differentiableAt.hasDerivAt.comp w (hLDeriv w)).deriv
    rw [hFw.deriv_eq, hder]
    exact mul_ne_zero (by rw [← hTL hw]; exact (hreg hw).2) haC
  obtain ⟨s, hs₀, hsV⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hLic)
    (L v) (show Li (L v) ∈ disk v r by rw [hLiL]; exact hv)
  let W := disk (L v) s
  have hWV : MapsTo Li W (disk v r) := hsV
  have hWC : W ⊆ C := by
    intro w hw
    rw [← hLLi w, ← hTL (hWV hw)]
    exact hTC (hWV hw)
  have hWiC : MapsTo Li W C := fun _ hw => hVC (hWV hw)
  have hWiG : EqOn h.F (h.F ∘ Li) W := by
    intro w hw
    have eh := hpatch (hWV hw)
    simpa only [Function.comp_apply, hLLi] using eh.symm
  have hiRel : IsRescaledLocalRelation (RescaledLag.zero h) W Li := by
    refine ⟨⟨L v, s, hs₀, rfl⟩, hWC.trans hC.2.2, ⟨⟨isOpen_ball, fun w _ =>
      (hLiDeriv w).differentiableAt⟩, fun x _ y _ e =>
        (hLLi x).symm.trans ((congrArg L e).trans (hLLi y))⟩,
      fun w hw => ⟨hVB (hWV hw), hreg' _ (hWV hw)⟩, h.F, hlim, hWiG⟩
  obtain ⟨hmap', he'⟩ := hcont α hs hα hiRel hWC hWiC hlim hWiG a' b' ha'
    (fun _ _ => rfl)
  have hLiC := affine_maps_component hLic hC.2.1.isPreconnected hmap' he' hLv
    (show Li (L v) ∈ C by rw [hLiL]; exact hVC hv)
  refine ⟨Subset.antisymm hLL.image_subset ?_, he⟩
  intro w hw
  exact ⟨Li w, hLiC hw, hLLi w⟩

private theorem finite_chordal_le (z w : ℂ) :
    D12Complex.Chordal.chordal (sphereFinite z) (sphereFinite w) ≤ ‖z - w‖ := by
  rw [D12Complex.Chordal.chordal_finite, div_le_iff₀ (by positivity)]
  have hz : 1 ≤ Real.sqrt (1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hw : 1 ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hz hw)

private theorem component_relation_gap
    (exitNeighborhood : rescaledExitNeighborhood_type)
    (exitGap : rescaledExitRelationGap_type)
    (radialTest : radialBoundaryTest_type)
    (nonreturn : rescaledPrefixNonreturn_type) : rescaledComponentRelationGap_type := by
  intro d f u h α hs hα C
  have hh := hs.elim And.left And.left
  have hC := component_data hh hα
  obtain ⟨z, hz⟩ := hC.2.1.nonempty
  obtain ⟨R, hR, hRC⟩ := Metric.isOpen_iff.mp hC.1 z hz
  let r := R / 3
  have hr : 0 < r := by positivity
  have hrR : 2 * r < R := by dsimp [r]; linarith
  have hlarge : closedBall z (2 * r) ⊆ C :=
    (closedBall_subset_ball hrR).trans hRC
  have hsmall : closedBall z r ⊆ closedBall z (2 * r) :=
    closedBall_subset_closedBall (by linarith)
  obtain ⟨δ, hδ, _, hsep⟩ := nonreturn hs z r hr (hsmall.trans (hlarge.trans hC.2.2))
  have hFA := plane_holomorphic_analytic hh.2.2.2.2.2.2.1.1
  have huc := (isCompact_closedBall z (2 * r)).uniformContinuousOn_of_continuous
    (hFA.continuousOn.mono (hlarge.trans hC.2.2))
  obtain ⟨ε, hε, hεdist⟩ := Metric.uniformContinuousOn_iff.mp huc (δ / 2) (by positivity)
  let M := ‖z‖ + r + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let σ := min r ε / M
  have hσ : 0 < σ := div_pos (lt_min hr hε) hM
  refine ⟨hC.2.2, σ, hσ, ?_⟩
  intro j V a b hj ha hV hT hrel
  by_contra! hnear
  let L := fun w : ℂ => (a : ℂ) * w + b
  obtain ⟨G, hG, he⟩ := hrel.2.2.2.2
  have hcont := continue_affine_relation exitNeighborhood exitGap radialTest (h := h)
  have heC := (hcont α hs hα hrel hV hT hG he a b ha (fun _ _ => rfl)).2
  have hbnd (w : ℂ) (hw : w ∈ closedBall z r) :
      dist (L w) w < min r ε := by
    have hnorm : ‖w‖ ≤ ‖z‖ + r := by
      have hw' : ‖w - z‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hw
      calc
        ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hdelta : (|a - 1| + ‖b‖) * M < min r ε := (lt_div_iff₀ hM).mp hnear
    calc
      dist (L w) w = ‖((a : ℂ) - 1) * w + b‖ := by
        rw [dist_eq_norm]
        congr 1
        dsimp [L]
        ring
      _ ≤ ‖((a : ℂ) - 1) * w‖ + ‖b‖ := norm_add_le _ _
      _ = |a - 1| * ‖w‖ + ‖b‖ := by
        rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (|a - 1| + ‖b‖) * M := by
        have hM' : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg z]
        have hwM : ‖w‖ ≤ M := by dsimp [M]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hwM (abs_nonneg (a - 1)),
          mul_le_mul_of_nonneg_left hM' (norm_nonneg b)]
      _ < _ := hdelta
  have hsSup : sSup ((fun w => D12Complex.Chordal.chordal
      (sphereFinite (G w)) (sphereFinite (h.F w))) '' closedBall z r) ≤ δ / 2 := by
    apply csSup_le ⟨_, mem_image_of_mem _ (mem_closedBall_self hr.le)⟩
    rintro _ ⟨w, hw, rfl⟩
    have hwC := hlarge (hsmall hw)
    have hLw : L w ∈ closedBall z (2 * r) := by
      apply mem_closedBall.mpr
      have htri := dist_triangle (L w) w z
      have hwr := mem_closedBall.mp hw
      have hd := (hbnd w hw).trans_le (min_le_left r ε)
      linarith
    have hdist := hεdist (L w) hLw w (hsmall hw) ((hbnd w hw).trans_le (min_le_right r ε))
    change D12Complex.Chordal.chordal (sphereFinite (G w)) (sphereFinite (h.F w)) ≤ δ / 2
    rw [heC hwC]
    exact (finite_chordal_le _ _).trans (by simpa [dist_eq_norm] using hdist.le)
  linarith [(hsep j G hj hG).trans hsSup]

theorem rescaledLocalRelation_continuation : rescaledLocalRelation_continuation_type := by
  intro d f u h α hs hα C j V T G hrel hVC hTC hG he
  obtain ⟨a, b, ha, hT⟩ := rescaledLocalRelation_affine (hs.elim And.left And.left) hrel
  exact ⟨a, b, ha, hT, continue_affine_relation rescaledExitNeighborhood
    rescaledExitRelationGap radialBoundaryTest α hs hα hrel hVC hTC hG he a b ha hT⟩

theorem rescaledZeroLagRelation_automorphism : rescaledZeroLagRelation_automorphism_type := by
  intro d f u h α hs hα C V T hrel hVC hTC
  obtain ⟨a, b, ha, hT⟩ := rescaledLocalRelation_affine (hs.elim And.left And.left) hrel
  exact ⟨a, b, ha, hT, affine_zero_lag_automorphism rescaledExitNeighborhood
    rescaledExitRelationGap radialBoundaryTest α hs hα hrel hVC hTC a b ha hT⟩

theorem rescaledComponentRelationGap : rescaledComponentRelationGap_type :=
  component_relation_gap rescaledExitNeighborhood rescaledExitRelationGap
    radialBoundaryTest rescaledPrefixNonreturn

end YeChenII
