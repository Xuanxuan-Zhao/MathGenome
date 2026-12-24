import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImageField
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M163
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegularBoundary
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageLimits
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M163
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularBoundary
noncomputable section

open D12Complex Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

set_option maxHeartbeats 1000000

namespace YeChenExp

open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter HolomorphicConvergesOn)
open Specs.YeChenExp.Field (LocallyL1ConvergesOn)
open Specs.YeChenExp.M131
open Specs.YeChenExp.MRegular (IsRegularFieldChart regularLocus regularField rescaledCoefficient)
open private source_center source_holomorphic source_deriv_ne_zero disk_hurwitz
  disk_holomorphic_deriv from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageLimits
open private chordal_finite_le_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
open private component_nonconstant pullback_eqOn_of_eqOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
open private locallyL1_congr from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw

private theorem sourceDisk_isDomain : IsDomain unitDisk :=
  ⟨⟨0, mem_ball_self zero_lt_one⟩, isOpen_ball, isPreconnected_ball⟩

private theorem uniformDiskError_of_mean {c : ℂ} {μ : ℂ → ℂ} {x : ℕ → ℂ}
    (hμ : Specs.YeChenExp.MRegime.MRegime c μ)
    (h : Specs.YeChenExp.MMatchData.UniformUnitLebesgueSource μ x) :
    UniformDiskError μ x := by
  have hmeas := hμ.1.2.2.2.1.1
  obtain ⟨E, _, _, _, he⟩ := hμ.1.2.2.2.1.2
  have hb : ∀ᵐ z ∂planeArea, ‖μ z‖ ≤ 1 := by
    filter_upwards [he] with z hz
    rw [hz]
    exact indicator_le_self' (fun _ _ => zero_le_one) z
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h.2.2 ε hε
  refine ⟨δ, hδ, fun n t ht htd => ?_⟩
  let S := ball (x n) t
  letI : IsFiniteMeasure (planeArea.restrict S) :=
    ⟨by simpa [S] using (measure_ball_lt_top (μ := planeArea) (x := x n) (r := t))⟩
  have hi : Integrable (fun z => ‖μ z - μ (x n)‖) (planeArea.restrict S) := by
    apply (integrable_const (2 : ℝ)).mono'
      ((hmeas.restrict.sub aemeasurable_const).norm.aestronglyMeasurable)
    filter_upwards [ae_restrict_of_ae (s := S) hb] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hunit := (h.2.1 n).2
    exact (norm_sub_le (μ z) (μ (x n))).trans (by linarith)
  have hlt := (div_lt_iff₀ (show 0 < Real.pi * t ^ 2 by positivity)).mp (hd t ht htd n)
  change (∫ z in S, ‖μ z - μ (x n)‖ ∂planeArea) < ε * (Real.pi * t ^ 2) at hlt
  change (∫⁻ z in S, ‖μ z - μ (x n)‖ₑ ∂planeArea) < _
  simp_rw [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _),
    mul_comm (Real.pi * t ^ 2) ε]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt

private theorem normalized_source_field {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ}
    {U : FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ} {H : SourceDiskData} {w : ℂ}
    (h : Specs.YeChenExp.MMatchData.MatchingHypotheses c μ Γ U r m H w)
    {G₀ : ℂ → ℂ} (hG₀ : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0)
      G₀ (freeFilter U) unitDisk) (hg : HolomorphicOn unitDisk G₀) :
    ∃ χ : ℂ → ℂ, ∃ ω : ℂ,
      TendstoLocallyUniformlyOn
        (fun n z => (H.chart n (H.q n) z - H.x n) / deriv (H.chart n (H.q n)) 0)
        χ (freeFilter U) unitDisk ∧
      UnivalentOn unitDisk χ ∧ χ 0 = 0 ∧ deriv χ 0 = 1 ∧ ‖ω‖ = 1 ∧
      LocallyL1ConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
        (fun n => Specs.YeChenExp.Field.pullback (H.chart n (H.q n)) μ) (Specs.YeChenExp.Field.pullback χ (fun _ => ω)) := by
  let : (freeFilter U).NeBot := U.1.neBot
  classical
  let J n := H.chart n (H.q n)
  let I n := if J n 0 = H.x n then J n else fun z => H.x n + z
  have hmark (n : ℕ) : I n 0 = H.x n := by
    by_cases he : J n 0 = H.x n <;> simp [I, he]
  have hm : ∀ᶠ n in freeFilter U, I n = J n ∧ UnivalentOn unitDisk (I n) := by
    filter_upwards [h.1.2.2.2.1] with n hn
    have hp := hn.2.2 (H.q n) le_rfl
    have he : J n 0 = H.x n := by
      simpa [J, Specs.YeChenExp.CPuzzleDef.lagPoint] using hp.2
    have hIJ : I n = J n := ite_eq_left he
    exact ⟨hIJ, hIJ ▸ ⟨hp.1.1, hp.1.2.2.2.2.1.injOn⟩⟩
  have hsmall : TendstoLocallyUniformlyOn (fun n => (f c)^[H.q n] ∘ I n)
      (fun _ => (0 : ℂ)) (freeFilter U) unitDisk := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
    intro K hKD hK
    obtain ⟨B, hB⟩ := (hK.image_of_continuousOn
      (fun z hz => (hg.2 z (hKD hz)).continuousAt.continuousWithinAt)).isBounded.subset_closedBall (0 : ℂ)
    have hbound : ∀ᶠ n in freeFilter U, ∀ z ∈ K, ‖sourceImage c r H n 0 z‖ ≤ |B| + 1 := by
      have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hG₀ K hKD hK
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with n hn z hz
      have hdist := hn z hz
      have hnorm := mem_closedBall_zero_iff.mp (hB (mem_image_of_mem G₀ hz))
      rw [dist_comm, dist_eq_norm] at hdist
      have htri := norm_sub_norm_le (sourceImage c r H n 0 z) (G₀ z)
      linarith [le_abs_self B]
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hr := h.1.2.2.1.2.eventually_lt_const (show 0 < ε / (|B| + 1) by positivity)
    filter_upwards [hbound, hr, hm] with n hn hrn hIJ z hz
    have hnr := h.1.2.2.1.1 n
    have he : (f c)^[H.q n] (I n z) = sourceImage c r H n 0 z * (r n : ℂ) := by
      rw [hIJ.1]
      change (f c)^[H.q n] (J n z) = ((f c)^[H.q n - 0] (J n z) / (r n : ℂ)) * (r n : ℂ)
      rw [Nat.sub_zero, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnr.ne')]
    rw [dist_comm, dist_zero_right, comp_apply, he, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hnr]
    exact (mul_le_mul_of_nonneg_right (hn z hz) hnr.le).trans_lt
      (by rwa [mul_comm, ← lt_div_iff₀ (show 0 < |B| + 1 by positivity)])
  have hdata : ChartPullbackData (freeFilter U) c (fun _ => unitDisk) unitDisk I (fun _ => 0)
      0 H.q μ := by
    refine ⟨h.1.1.1.1, sourceDisk_isDomain, mem_ball_self zero_lt_one,
      fun _ _ hK => Eventually.of_forall fun _ => hK, hm.mono fun _ hn => hn.2,
      tendsto_const_nhds, ?_, ?_, ⟨unitDisk, isOpen_ball, mem_ball_self zero_lt_one, Or.inl hsmall⟩,
      h.1.1.1.2.2.2.1.1, ?_, ?_⟩
    · exact Eventually.of_forall fun n => h.1.1.1.2.1.symm ▸ mem_univ (I n 0)
    · obtain ⟨S, hS, _, hmem⟩ := h.2.2.2.2.1
      obtain ⟨B, hB⟩ := hS.isBounded.subset_closedBall (0 : ℂ)
      exact ⟨B, Eventually.of_forall fun n => (hmark n).symm ▸ mem_closedBall_zero_iff.mp (hB (hmem n))⟩
    · exact fun n => (hmark n).symm ▸ (h.2.2.2.2.2.1 n).2
    · simpa only [hmark] using uniformDiskError_of_mean h.1.1 h.2.2.2.2
  obtain ⟨χ, ω, hχ, _, hχu, hχ0, hχ1, hω, hfield⟩ :=
    lebesgue_chart_pullback_ultralimit U c _ _ I _ 0 H.q μ hdata
  refine ⟨χ, ω, ?_, hχu, hχ0, hχ1, hω, ?_⟩
  · apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
    intro K hKD hK
    exact (hχ hK hKD).2.congr (hm.mono fun n hn z _ => by simp [normalizedChart, chartScale, hmark, hn.1, J])
  · intro K hK hKD
    obtain ⟨ha, he, ht⟩ := hfield hK hKD
    refine ⟨ha, ?_, ht.congr' ?_⟩
    · filter_upwards [he, hm] with n hn hIJ
      simpa only [hIJ.1, J] using hn
    · filter_upwards [hm] with n hIJ
      simp only [hIJ.1, J]
      rfl

private theorem sourceImage_pullback {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ}
    {U : FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ} {H : SourceDiskData}
    (h : IsSourceDiskHistory c μ Γ U r m H) (i : ℕ → ℕ) :
    ∀ᶠ n in freeFilter U,
      Specs.YeChenExp.Field.pullback (sourceImage c r H n (i n)) (rescaledCoefficient μ r n)
        =ᵐ[planeArea.restrict unitDisk] Specs.YeChenExp.Field.pullback (H.chart n (H.q n)) μ := by
  filter_upwards [h.2.2.2.1] with n hn
  let J := H.chart n (H.q n)
  let F := (f c)^[H.q n - i n]
  let a : ℂ := r n
  let D : ℂ → ℂ := fun z => z / a
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (h.2.2.1.1 n).ne'
  have hJ := (hn.2.2 _ le_rfl).1.1
  have hJn (z : ℂ) (hz : z ∈ unitDisk) : deriv J z ≠ 0 :=
    UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero unitDisk J
      sourceDisk_isDomain hJ (hn.2.2 _ le_rfl).1.2.2.2.2.1.injOn z hz
  have hc := h.1.1.1
  have hF := (iterate_conformal hc (H.q n - i n)).1
  have hD : HolomorphicOn univ D :=
    ⟨isOpen_univ, fun z _ => (differentiableAt_id.div_const a)⟩
  have hdil : Specs.YeChenExp.Field.pullback D (rescaledCoefficient μ r n) = μ := by
    funext z
    have hd : deriv D z = 1 / a := ((hasDerivAt_id z).div_const a).deriv
    change μ (a * (z / a)) * (starRingEnd ℂ (deriv D z) / deriv D z) = μ z
    rw [hd, map_div₀, map_one, show starRingEnd ℂ a = a from Complex.conj_ofReal _,
      div_self (div_ne_zero one_ne_zero ha), mul_one, mul_div_cancel₀ _ ha]
  have he : Specs.YeChenExp.Field.pullback F μ =ᵐ[planeArea.restrict univ] μ :=
    invariant_pullback_iterate univ (f c) μ (iterate_conformal hc 1).1
      (component_nonconstant isOpen_univ (iterate_conformal hc 1).2) (mapsTo_univ _ _)
      (ae_restrict_of_ae h.1.1.2.2.2.2) _
  have hcongr := pullback_congr_ae unitDisk univ J _ _ hJ
    (component_nonconstant isOpen_ball hJn) MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _) he
  have hFJ : HolomorphicOn unitDisk (F ∘ J) :=
    ⟨isOpen_ball, fun z hz => (hF.2 _ (mem_univ _)).comp z (hJ.2 z hz)⟩
  refine Filter.EventuallyEq.trans ?_ hcongr
  apply (ae_restrict_iff' isOpen_ball.measurableSet).mpr
  refine Eventually.of_forall fun z hz => ?_
  have hs : sourceImage c r H n (i n) = D ∘ (F ∘ J) := rfl
  rw [hs, pullback_comp unitDisk univ _ D _ hFJ hD (mapsTo_univ _ _) hz, hdil]
  exact pullback_comp unitDisk univ J F _ hJ hF (mapsTo_univ _ _) hz

private theorem image_field_of_limit {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ}
    {U : FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ} {H : SourceDiskData}
    (h : IsSourceDiskHistory c μ Γ U r m H) {χ : ℂ → ℂ} {ω : ℂ}
    (hχ : UnivalentOn unitDisk χ) (hω : ‖ω‖ = 1)
    (hf : LocallyL1ConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
      (fun n => Specs.YeChenExp.Field.pullback (H.chart n (H.q n)) μ) (Specs.YeChenExp.Field.pullback χ (fun _ => ω)))
    (i : ℕ → ℕ) (G : ℂ → ℂ)
    (hG : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (i n)) G
      (freeFilter U) unitDisk)
    (hnc : ∃ z ∈ unitDisk, ∃ v ∈ unitDisk, G z ≠ G v) :
    G '' unitDisk ⊆ regularLocus U r μ ∧
      EqOn (Specs.YeChenExp.Field.pullback G (regularField U r μ)) (Specs.YeChenExp.Field.pullback χ (fun _ => ω)) unitDisk := by
  let : (freeFilter U).NeBot := U.1.neBot
  let g n := sourceImage c r H n (i n)
  have hh : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (g n) :=
    h.2.2.2.1.mono fun _ hn => source_holomorphic _ (hn.2.2 _ le_rfl)
  have hdiff : ∀ᶠ n in freeFilter U, DifferentiableOn ℂ (g n) unitDisk :=
    hh.mono fun _ hn z hz => (hn.2 z hz).differentiableWithinAt
  have hGhol : HolomorphicOn unitDisk G :=
    ⟨isOpen_ball, fun z hz =>
      (hG.differentiableOn hdiff isOpen_ball z hz).differentiableAt (isOpen_ball.mem_nhds hz)⟩
  have hgn : ∀ᶠ n in freeFilter U, ∀ z ∈ unitDisk, deriv (g n) z ≠ 0 := by
    filter_upwards [h.2.2.2.1] with n hn z hz
    exact source_deriv_ne_zero _ h.1.1.1 (h.2.2.1.1 n).ne' (hn.2.2 _ le_rfl) hz
  have hder : ∀ z ∈ unitDisk, deriv G z ≠ 0 := by
    apply (disk_hurwitz ((hh.and hgn).mono fun _ hn =>
      ⟨disk_holomorphic_deriv hn.1, hn.2⟩) (disk_holomorphic_deriv hGhol)
      (hG.deriv hdiff isOpen_ball)).resolve_right
    intro hz
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    apply hxy
    have he : EqOn G (fun _ => G x) unitDisk := by
      apply IsOpen.eqOn_of_deriv_eq isOpen_ball isPreconnected_ball
        (fun z hz => (hGhol.2 z hz).differentiableWithinAt) (differentiableOn_const _) _ hx rfl
      intro z hzin
      simpa only [deriv_const] using hz hzin
    exact (he hx).trans (he hy).symm
  have hc : HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk g G :=
    ⟨hGhol, hh, fun K hK hKD => ⟨Eventually.of_forall fun _ => hKD,
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hG K hKD hK⟩⟩
  have hlocal (z : ℂ) (hz : z ∈ unitDisk) :
      G z ∈ regularLocus U r μ ∧
        Specs.YeChenExp.Field.pullback G (regularField U r μ) z = Specs.YeChenExp.Field.pullback χ (fun _ => ω) z := by
    obtain ⟨a, b, _, hb, hab, k, K, _, hk, hright, hkz, heK, hconv, hp⟩ :=
      inverse_pullback_locallyL1 (freeFilter U) _ _ unitDisk unitDisk g G _ _ z
        hc hz (hder z hz) isOpen_ball hz hf
    let W := ball (G z) b
    have hzw : G z ∈ W := mem_ball_self hb
    have hsub : ball z a ⊆ unitDisk :=
      ball_subset_closedBall.trans (hab.trans inter_subset_left)
    have hmk : MapsTo k W unitDisk := fun _ hv => hsub (hk hv)
    have he : ∀ᶠ n in freeFilter U, Specs.YeChenExp.Field.pullback (K n) (Specs.YeChenExp.Field.pullback (H.chart n (H.q n)) μ)
        =ᵐ[planeArea.restrict W] rescaledCoefficient μ r n := by
      filter_upwards [heK, hconv.2.1, hh, sourceImage_pullback h i] with n hn hKn hgn' hinv
      have hmK : MapsTo (K n) W unitDisk := fun _ hv => hsub (hn.2.2.1 hv)
      have hkder (v : ℂ) (hv : v ∈ W) : deriv (K n) v ≠ 0 := by
        intro hzero
        have hid : g n ∘ K n =ᶠ[𝓝 v] id :=
          mem_of_superset (isOpen_ball.mem_nhds hv) fun _ hw => hn.2.2.2 hw
        have hd := deriv_comp v (hgn'.2 _ (hmK hv)) (hKn.2 _ hv)
        rw [hid.deriv_eq, deriv_id, hzero, mul_zero] at hd
        exact one_ne_zero hd
      have he' := pullback_congr_ae W unitDisk (K n) _ _ hKn
        (component_nonconstant isOpen_ball hkder) isOpen_ball.measurableSet.nullMeasurableSet hmK hinv
      refine he'.symm.trans ((ae_restrict_iff' isOpen_ball.measurableSet).mpr ?_)
      exact Eventually.of_forall fun v hv =>
        (pullback_comp W unitDisk (K n) (g n) _ hKn hgn' hmK hv).symm.trans
          ((pullback_eqOn_of_eqOn isOpen_ball (show EqOn (g n ∘ K n) id W from hn.2.2.2) hv).trans
            (by simp [Specs.YeChenExp.Field.pullback]))
    have hchart : IsRegularFieldChart U r μ W (χ ∘ k) ω := by
      refine ⟨⟨⟨isOpen_ball, fun v hv => (hχ.1.2 _ (hmk hv)).comp v (hconv.1.2 v hv)⟩,
        hχ.2.comp hright.injOn hmk⟩, hω, ?_⟩
      exact locallyL1_congr hp he (pullback_comp W unitDisk k χ _ hconv.1 hχ.1 hmk).symm
    refine ⟨⟨W, hzw, χ ∘ k, ω, hchart⟩, ?_⟩
    have hrep := (regularField_properties U r μ).1 W (χ ∘ k) ω hchart hzw
    have hkd : DifferentiableAt ℂ k (G z) := hconv.1.2 _ hzw
    have hχd : DifferentiableAt ℂ χ (k (G z)) := hχ.1.2 _ (hmk hzw)
    have hcomp : G ∘ k =ᶠ[𝓝 (G z)] id :=
      mem_of_superset (isOpen_ball.mem_nhds hzw) fun _ hv => hright hv
    have hdk := deriv_comp (G z) (hGhol.2 _ (hmk hzw)) hkd
    rw [hcomp.deriv_eq, deriv_id, hkz] at hdk
    have hderχ := deriv_comp (G z) hχd hkd
    rw [hkz] at hderχ
    change Specs.YeChenExp.MRegular.regularField U r μ (G z) * (starRingEnd ℂ (deriv G z) / deriv G z) = _
    rw [hrep]
    have hphase : (starRingEnd ℂ (deriv k (G z)) / deriv k (G z)) *
        (starRingEnd ℂ (deriv G z) / deriv G z) = 1 := by
      rw [mul_comm, ← mul_div_mul_comm, ← map_mul, ← hdk, map_one, div_one]
    simp only [Specs.YeChenExp.Field.pullback, hderχ, map_mul, mul_div_mul_comm]
    rw [mul_assoc, mul_assoc, hphase, mul_one]
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    exact (hlocal z hz).1
  · exact fun z hz => (hlocal z hz).2

open private sphereMetric sphere_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra

section
attribute [local instance] sphereMetric

private theorem finite_source_limit {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ}
    {U : FreeUltrafilter} {r : ℕ → ℝ} {m : ℕ} {H : SourceDiskData}
    (h : IsSourceDiskHistory c μ Γ U r m H) {i : ℕ → ℕ} {G : ℂ → ℂ}
    (hG : IsSourceImageLimit c U r H i (sphereFinite ∘ G)) :
    TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (i n)) G
      (freeFilter U) unitDisk := by
  let : (freeFilter U).NeBot := U.1.neBot
  let g n := sourceImage c r H n (i n)
  have hs : TendstoLocallyUniformlyOn (fun n => sphereFinite ∘ g n) (sphereFinite ∘ G)
      (freeFilter U) unitDisk := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
    intro K hKD hK
    exact Metric.tendstoUniformlyOn_iff.mpr (by simpa only [sphere_dist, Specs.YeChenExp.Base.chordal, comp_apply, g] using hG.2 K hK hKD)
  have hcont : ContinuousOn (sphereFinite ∘ G) unitDisk := by
    apply hs.continuousOn
    exact (h.2.2.2.1.mono fun n hn => continuous_sphereFinite.comp_continuousOn
      (fun z hz => ((source_holomorphic (i n) (hn.2.2 _ le_rfl)).2 z hz).continuousAt.continuousWithinAt)).frequently
  let inv := Function.invFun sphereFinite
  have hleft : LeftInverse inv sphereFinite := leftInverse_invFun sphereFinite_injective
  have hopen : Topology.IsOpenEmbedding sphereFinite := OnePoint.isOpenEmbedding_coe
  have hinv := hopen.isOpenMap.continuousOn_range_of_leftInverse hleft
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
  intro K hKD hK
  let S := (sphereFinite ∘ G) '' K
  have hS : IsCompact S := hK.image_of_continuousOn (hcont.mono hKD)
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_cthickening_subset_open hopen.isOpen_range
    (by rintro _ ⟨z, _, rfl⟩; exact mem_range_self (G z))
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hs K hKD hK
  have he : ∀ᶠ n in freeFilter U, ∀ z ∈ K, sphereFinite (g n z) ∈ cthickening δ S := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn z hz
    exact mem_cthickening_of_dist_le _ (sphereFinite (G z)) _ S (mem_image_of_mem _ hz)
      (by simpa only [dist_comm, comp_apply] using (hn z hz).le)
  have hlim : ∀ z ∈ K, sphereFinite (G z) ∈ cthickening δ S :=
    fun z hz => self_subset_cthickening _ (mem_image_of_mem _ hz)
  have huc := (hS.cthickening).uniformContinuousOn_of_continuous (hinv.mono hsub)
  have hinv_apply (z : ℂ) : inv (sphereFinite z) = z := hleft z
  simpa only [comp_apply, hinv_apply, g] using huc.comp_tendstoUniformlyOn_eventually he hlim hu

end

theorem source_image_field_conditional
    (cover : Specs.YeChenExp.M163.source_terminal_universal_cover_type)
    (boundary : Specs.YeChenExp.MRegularBoundary.regularLocus_disjoint_closedSingularSet_type) :
    Specs.YeChenExp.MImageField.source_image_field_type := by
  intro c μ Γ U r m H w h
  let : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨G₀, hG₀, hGh, hGd⟩ := (source_image_limits c μ Γ U r m H h.1).1
  obtain ⟨χ, ω, hχ, hχu, hχ0, hχ1, hω, hf⟩ := normalized_source_field h hG₀ hGh
  have hfield := image_field_of_limit h.1 hχu hω hf
  have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hGz : G₀ 0 = w := by
    apply tendsto_nhds_unique (hG₀.tendsto_at hzero)
    exact h.2.2.2.1.congr' (h.1.2.2.2.1.mono fun n hn => (source_center (hn.2.2 _ le_rfl)).symm)
  have hnonconst : ∃ z ∈ unitDisk, ∃ v ∈ unitDisk, G₀ z ≠ G₀ v := by
    by_contra! he
    have heq : G₀ =ᶠ[𝓝 0] fun _ => G₀ 0 :=
      mem_of_superset (isOpen_ball.mem_nhds hzero) fun v hv => he v hv 0 hzero
    exact (hGd 0 hzero).2 (by simpa using heq.deriv_eq)
  have him := (hfield (fun _ => 0) G₀ hG₀ hnonconst).1
  have hb := (boundary c μ Γ U r h.1.1 h.1.2.1 h.1.2.2.1).1
  have hdisj := hb.mono_left him
  have hcap : SourceCapHypotheses c Γ U r m H G₀ := by
    refine ⟨h.2.1, ⟨h.1.2.2.2.1.mono fun _ _ => Nat.zero_le _, ?_⟩, hdisj⟩
    intro K hK hKD ε hε
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hG₀ K hKD hK
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn z hz
    exact (chordal_finite_le_dist _ _).trans_lt (hn z hz)
  obtain ⟨hc, hs⟩ := cover c μ Γ U r m H G₀ h.1 hcap
  rw [hGz] at hc
  have hcomponent : connectedComponentIn (regularLocus U r μ) w =
      connectedComponentIn (Specs.YeChenExp.MSingularSet.closedSingularSet c U r)ᶜ w := by
    apply (connectedComponentIn_mono _ (disjoint_left.mp hb)).antisymm
    have hrange : connectedComponentIn (Specs.YeChenExp.MSingularSet.closedSingularSet c U r)ᶜ w =
        G₀ '' unitDisk := by
      obtain ⟨hm, hsurj, _⟩ := hc.2.2.1
      apply Subset.antisymm _ (image_subset_iff.mpr hm)
      intro z hz
      obtain ⟨v, hv⟩ := hsurj ⟨z, hz⟩
      exact ⟨v, v.property, congrArg Subtype.val hv⟩
    refine (le_of_eq hrange).trans ?_
    exact (isPreconnected_ball.image _ (fun z hz =>
      (hGh.2 z hz).continuousAt.continuousWithinAt)).subset_connectedComponentIn
        (hGz ▸ mem_image_of_mem _ hzero) him
  exact ⟨χ, G₀, ω, hχ, hχu, hχ0, hχ1, hω, hf,
    fun i G _ hG hnc => hfield i G (finite_source_limit h.1 hG) hnc, hG₀, hGz, hdisj, hcomponent, hcomponent.symm ▸ hc, hs⟩

end YeChenExp

theorem _root_.«YeChenExp».«source_image_field» : _root_.«Specs».«YeChenExp».«MImageField».«source_image_field_type» :=
  @_root_.«YeChenExp».«source_image_field_conditional» (@_root_.«YeChenExp».«source_terminal_universal_cover») (@_root_.«YeChenExp».«regularLocus_disjoint_closedSingularSet»)
