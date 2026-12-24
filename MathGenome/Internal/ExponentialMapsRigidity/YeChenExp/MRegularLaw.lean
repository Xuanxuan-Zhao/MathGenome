import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegularLaw
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegular
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPullback
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

open Filter Function MeasureTheory Metric Set D12Complex
open scoped Topology

namespace YeChenExp

open private component_nonconstant pullback_eqOn_of_eqOn pullback_id
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
open private holomorphic_iteratedDeriv from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
open private l1Dist l1Dist_triangle l1Dist_nonneg from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPullRegular
open D12Complex.UnivalentHolomorphicInverse (injective_holomorphic_deriv_ne_zero)

private theorem univalent_deriv_ne_zero {V : Set ℂ} {φ : ℂ → ℂ}
    (h : UnivalentOn V φ) {z : ℂ} (hz : z ∈ V) : deriv φ z ≠ 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp h.1.1 z hz
  exact injective_holomorphic_deriv_ne_zero (ball z r) φ
    ⟨⟨z, mem_ball_self hr⟩, isOpen_ball, (convex_ball z r).isPreconnected⟩
    ⟨isOpen_ball, fun w hw => h.1.2 w (hsub hw)⟩ (h.2.mono hsub) z (mem_ball_self hr)

private theorem continuousOn_deriv_of_holomorphic {V : Set ℂ} {φ : ℂ → ℂ}
    (h : HolomorphicOn V φ) : ContinuousOn (deriv φ) V := by
  have ha : DifferentiableOn ℂ φ V := fun z hz => (h.2 z hz).differentiableWithinAt
  exact fun z hz => ((ha.analyticOnNhd h.1 z hz).deriv.continuousAt).continuousWithinAt

private theorem continuousOn_pullback {V W : Set ℂ} {φ μ : ℂ → ℂ}
    (h : HolomorphicOn V φ) (hd : ∀ z ∈ V, deriv φ z ≠ 0)
    (hm : MapsTo φ V W) (hμ : ContinuousOn μ W) : ContinuousOn (pullback φ μ) V := by
  have hc : ContinuousOn φ V := fun z hz => (h.2 z hz).continuousAt.continuousWithinAt
  have hder := continuousOn_deriv_of_holomorphic h
  exact (hμ.comp hc hm).mul ((Complex.continuous_conj.comp_continuousOn hder).div hder hd)

theorem isOpen_regularLocus : Specs.YeChenExp.MRegularLaw.isOpen_regularLocus_type := by
  intro U r μ
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨V, hz, φ, ω, h⟩
  exact mem_of_superset (h.1.1.1.mem_nhds hz) fun w hw => ⟨V, hw, φ, ω, h⟩

private theorem eqOn_of_locallyL1 {l : Filter ℕ} [l.NeBot] {V W : Set ℂ}
    {ν : ℕ → ℂ → ℂ} {a b : ℂ → ℂ} (hV : IsOpen V) (hW : IsOpen W)
    (ha : ContinuousOn a V) (hb : ContinuousOn b W)
    (hca : LocallyL1ConvergesOn l (fun _ => univ) V ν a)
    (hcb : LocallyL1ConvergesOn l (fun _ => univ) W ν b) :
    EqOn a b (V ∩ W) := by
  rintro z ⟨hzV, hzW⟩
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp ((hV.inter hW).mem_nhds ⟨hzV, hzW⟩)
  let K := closedBall z (ρ / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKVW : K ⊆ V ∩ W := (closedBall_subset_ball (half_lt_self hρ)).trans hsub
  obtain ⟨haK, hν, hta⟩ := hca hK (hKVW.trans inter_subset_left)
  obtain ⟨hbK, _, htb⟩ := hcb hK (hKVW.trans inter_subset_right)
  have hsymm : l1Dist K a = fun u => l1Dist K u a := by
    funext u
    exact integral_congr_ae (Eventually.of_forall fun _ => norm_sub_rev _ _)
  have hle : ∀ᶠ n in l, l1Dist K a b ≤ l1Dist K (ν n) a + l1Dist K (ν n) b := by
    filter_upwards [hν] with n hn
    simpa only [congrFun hsymm (ν n)] using l1Dist_triangle haK hn.2 hbK
  have ht := hta.add htb
  rw [zero_add] at ht
  have he : l1Dist K a b = 0 :=
    le_antisymm (ge_of_tendsto ht hle) (l1Dist_nonneg _ _ _)
  have hae : a =ᵐ[planeArea.restrict K] b := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun w => norm_nonneg (a w - b w))
      (haK.sub hbK).norm).mp he] with w hw
    exact sub_eq_zero.mp (norm_eq_zero.mp hw)
  have hbK' : ball z (ρ / 2) ⊆ K := ball_subset_closedBall
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hbK' hae) isOpen_ball
    (ha.mono (hbK'.trans (hKVW.trans inter_subset_left)))
    (hb.mono (hbK'.trans (hKVW.trans inter_subset_right))) (mem_ball_self (half_pos hρ))

private theorem continuousOn_chart {U : FreeUltrafilter} {r : ℕ → ℝ} {μ : ℂ → ℂ}
    {V : Set ℂ} {φ : ℂ → ℂ} {ω : ℂ} (h : IsRegularFieldChart U r μ V φ ω) :
    ContinuousOn (pullback φ (fun _ => ω)) V :=
  continuousOn_pullback h.1.1 (fun _ => univalent_deriv_ne_zero h.1)
    (mapsTo_univ _ _) continuousOn_const

theorem regularFieldChart_eqOn : Specs.YeChenExp.MRegularLaw.regularFieldChart_eqOn_type := by
  intro U r μ V W φ ψ ω η hV hW
  have : (freeFilter U).NeBot := U.1.neBot
  exact eqOn_of_locallyL1 hV.1.1.1 hW.1.1.1 (continuousOn_chart hV)
    (continuousOn_chart hW) hV.2.2 hW.2.2

private theorem regularField_eqOn_chart {U : FreeUltrafilter} {r : ℕ → ℝ} {μ : ℂ → ℂ}
    {V : Set ℂ} {φ : ℂ → ℂ} {ω : ℂ} (h : IsRegularFieldChart U r μ V φ ω) :
    EqOn (regularField U r μ) (pullback φ (fun _ => ω)) V := by
  intro z hz
  have hzR : z ∈ regularLocus U r μ := ⟨V, hz, φ, ω, h⟩
  unfold regularField Specs.YeChenExp.MRegular.regularField
  rw [dite_eq_left hzR]
  let W := Classical.choose hzR
  let ψ := Classical.choose (Classical.choose_spec hzR).2
  let η := Classical.choose (Classical.choose_spec (Classical.choose_spec hzR).2)
  have hzW : z ∈ W := (Classical.choose_spec hzR).1
  have hW : IsRegularFieldChart U r μ W ψ η :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hzR).2)
  exact regularFieldChart_eqOn U r μ W V ψ φ η ω hW h ⟨hzW, hz⟩

theorem regularField_properties : Specs.YeChenExp.MRegularLaw.regularField_properties_type := by
  intro U r μ
  refine ⟨fun _ _ _ h => regularField_eqOn_chart h, ?_, ?_⟩
  · rintro z ⟨V, hz, φ, ω, h⟩
    exact ((continuousOn_chart h z hz).continuousAt (h.1.1.1.mem_nhds hz)).congr
      (mem_of_superset (h.1.1.1.mem_nhds hz) fun w hw => (regularField_eqOn_chart h hw).symm)
      |>.continuousWithinAt
  · rintro z ⟨V, hz, φ, ω, h⟩
    change ‖regularField U r μ z‖ = 1
    rw [regularField_eqOn_chart h hz, norm_pullback φ (fun _ => ω) z
      (univalent_deriv_ne_zero h.1 hz)]
    exact h.2.1

private theorem holomorphic_rescaled (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (n : ℕ) :
    HolomorphicOn univ (rescaledIterate c r i n) := by
  refine ⟨isOpen_univ, fun z _ => ?_⟩
  have hf : Differentiable ℂ (f c) := fun w => (hasDerivAt_f c w).differentiableAt
  exact (((hf.iterate (i n)).comp (differentiable_id.const_mul (r n : ℂ))) z).div_const _

private theorem deriv_rescaled_ne_zero {c : ℂ} (hc : c ≠ 0)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (i : ℕ → ℕ) (n : ℕ) (z : ℂ) :
    deriv (rescaledIterate c r i n) z ≠ 0 := by
  rw [deriv_rescaledIterate c r i n z (hr n).ne']
  exact (iterate_conformal hc (i n)).2 _ (mem_univ _)

theorem invariant_rescaledIterate : Specs.YeChenExp.MRegularLaw.invariant_rescaledIterate_type := by
  intro c r i μ hc hr hinv n
  let V : Set ℂ := univ
  let a : ℂ := r n
  have ha : a ≠ 0 := by
    change (r n : ℂ) ≠ 0
    exact_mod_cast (hr n).ne'
  let h : ℂ → ℂ := fun z => a * z
  let k : ℂ → ℂ := fun z => z / a
  have hh : Differentiable ℂ h := differentiable_id.const_mul a
  have hk : Differentiable ℂ k := differentiable_id.div_const _
  have hp : BiholomorphicPair V V h k :=
    ⟨⟨isOpen_univ, fun z _ => hh z⟩, ⟨isOpen_univ, fun z _ => hk z⟩,
      mapsTo_univ _ _, mapsTo_univ _ _, fun z _ => mul_div_cancel_left₀ z ha,
      fun z _ => mul_div_cancel₀ z ha⟩
  have hiter := (iterate_conformal hc (i n)).1
  have hconj : EqOn (h ∘ rescaledIterate c r i n) ((f c)^[i n] ∘ h) V := by
    intro z _
    exact mul_div_cancel₀ _ ha
  have hiterInv : pullback ((f c)^[i n]) μ =ᵐ[planeArea.restrict V] μ :=
    invariant_pullback_iterate V (f c) μ (iterate_conformal hc 1).1
      (component_nonconstant isOpen_univ fun z _ => by
        rw [(hasDerivAt_f c z).deriv]
        exact f_ne_zero hc z)
      (mapsTo_univ _ _) (ae_restrict_of_ae hinv) (i n)
  have hpull : pullback h μ = rescaledCoefficient μ r n := by
    funext z
    have hd : deriv h z = a := by
      simp [h]
    change μ (h z) * (starRingEnd ℂ (deriv h z) / deriv h z) = μ (h z)
    rw [hd, show starRingEnd ℂ a = a from Complex.conj_ofReal _, div_self ha, mul_one]
  have he := (coordinate_invariance V V h k (rescaledIterate c r i n) ((f c)^[i n]) μ
    hp (holomorphic_rescaled c r i n) (mapsTo_univ _ _) hiter (mapsTo_univ _ _) hconj).mp hiterInv
  change pullback (rescaledIterate c r i n) (pullback h μ) =ᵐ[planeArea.restrict V]
    pullback h μ at he
  rw [hpull] at he
  change pullback (rescaledIterate c r i n) (rescaledCoefficient μ r n) =ᵐ[planeArea]
    rescaledCoefficient μ r n
  simpa [V] using he

private theorem conformal_rescaledIterate_limit {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {i : ℕ → ℕ} {D : Set ℂ} {H : ℂ → ℂ}
    (hc : c ≠ 0) (hr : ∀ n, 0 < r n) (hD : IsDomain D)
    (hnc : ∃ x ∈ D, ∃ y ∈ D, H x ≠ H y)
    (h : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) D (rescaledIterate c r i) H) :
    ∀ z ∈ D, deriv H z ≠ 0 := by
  have hd : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) D
      (fun n => deriv (rescaledIterate c r i n)) (deriv H) := by
    simpa only [iteratedDeriv_one] using
      (show HolomorphicConvergesOn (freeFilter U) (fun _ => univ) D
          (fun n => iteratedDeriv 1 (rescaledIterate c r i n)) (iteratedDeriv 1 H) from
        ⟨holomorphic_iteratedDeriv h.1 1,
          h.2.1.mono fun _ hn => holomorphic_iteratedDeriv hn 1,
          iteratedDeriv_compactConvergesOn _ _ _ _ _ h 1⟩)
  rcases omitted_moving_value_ultralimit U (fun _ => univ) D _ _ (fun _ => 0) 0
    hD hd tendsto_const_nhds (Eventually.of_forall fun n z _ => deriv_rescaled_ne_zero hc hr i n z)
    with hne | hzero
  · exact hne
  · obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    exact False.elim (hxy (hD.2.1.is_const_of_deriv_eq_zero hD.2.2
      (fun z hz => (h.1.2 z hz).differentiableWithinAt) hzero hx hy))

private theorem locallyL1_congr {l : Filter ℕ} {O : ℕ → Set ℂ} {V : Set ℂ}
    {u v : ℕ → ℂ → ℂ} {a b : ℂ → ℂ}
    (h : LocallyL1ConvergesOn l O V u a)
    (huv : ∀ᶠ n in l, u n =ᵐ[planeArea.restrict (O n)] v n) (hab : EqOn a b V) :
    LocallyL1ConvergesOn l (fun _ => univ) V v b := by
  intro K hK hKV
  obtain ⟨ha, hu, ht⟩ := h hK hKV
  have habK : a =ᵐ[planeArea.restrict K] b := (ae_restrict_iff' hK.measurableSet).mpr
    (Eventually.of_forall fun _ hz => hab (hKV hz))
  have he : ∀ᶠ n in l, u n =ᵐ[planeArea.restrict K] v n := by
    filter_upwards [hu, huv] with n hn he
    exact ae_restrict_of_ae_restrict_of_subset hn.1 he
  refine ⟨ha.congr_fun_ae habK, ?_, ?_⟩
  · filter_upwards [hu, he] with n hn hen
    exact ⟨subset_univ _, hn.2.congr_fun_ae hen⟩
  · apply ht.congr'
    filter_upwards [he] with n hn
    apply integral_congr_ae
    filter_upwards [hn, habK] with z hz hz'
    rw [hz, hz']

private theorem inverse_invariance {V W : Set ℂ} {F k ν : ℂ → ℂ}
    (hF : HolomorphicOn V F) (hk : HolomorphicOn W k) (hm : MapsTo k W V)
    (hright : RightInvOn k F W) (hinv : pullback F ν =ᵐ[planeArea.restrict V] ν) :
    pullback k ν =ᵐ[planeArea.restrict W] ν := by
  have hkn : ∀ z ∈ W, deriv k z ≠ 0 := by
    intro z hz hzero
    have he : F ∘ k =ᶠ[𝓝 z] id := mem_of_superset (hk.1.mem_nhds hz) fun _ hw => hright hw
    have hd := deriv_comp z (hF.2 _ (hm hz)) (hk.2 _ hz)
    rw [he.deriv_eq, deriv_id, hzero, mul_zero] at hd
    exact one_ne_zero hd
  have hp := pullback_congr_ae W V k _ _ hk (component_nonconstant hk.1 hkn)
    hF.1.measurableSet.nullMeasurableSet hm hinv
  refine hp.symm.trans ((ae_restrict_iff' hk.1.measurableSet).mpr ?_)
  exact Eventually.of_forall fun z hz =>
    (pullback_comp W V k F ν hk hF hm hz).symm.trans <|
      (pullback_eqOn_of_eqOn hk.1 (show EqOn (F ∘ k) id W from hright) hz).trans
        (pullback_id ν z)

private theorem transport_regularChart {U : FreeUltrafilter} {r : ℕ → ℝ} {μ : ℂ → ℂ}
    {O : ℕ → Set ℂ} {D V : Set ℂ} {G : ℕ → ℂ → ℂ} {g φ : ℂ → ℂ} {ω : ℂ}
    (hG : HolomorphicConvergesOn (freeFilter U) O D G g)
    (hg : InjOn g D) (hm : MapsTo g D V)
    (hV : IsRegularFieldChart U r μ V φ ω)
    (he : ∀ᶠ n in freeFilter U, pullback (G n) (rescaledCoefficient μ r n)
      =ᵐ[planeArea.restrict (O n)] rescaledCoefficient μ r n) :
    IsRegularFieldChart U r μ D (φ ∘ g) ω := by
  have : (freeFilter U).NeBot := U.1.neBot
  have hgu : UnivalentOn D g := ⟨hG.1, hg⟩
  have hp := pullback_locallyL1_of_conformal (freeFilter U) O (fun _ => univ) D V G g
    (rescaledCoefficient μ r) (pullback φ (fun _ => ω)) hG
    (fun _ => univalent_deriv_ne_zero hgu) hV.1.1.1 hm hV.2.2
  exact ⟨⟨⟨hG.1.1, fun z hz => (hV.1.1.2 _ (hm hz)).comp z (hG.1.2 z hz)⟩,
      hV.1.2.comp hg hm⟩, hV.2.1,
    locallyL1_congr hp he (pullback_comp D V g φ _ hG.1 hV.1.1 hm).symm⟩

private theorem regularChart_at_preimage {U : FreeUltrafilter} {r : ℕ → ℝ} {μ : ℂ → ℂ}
    {D : Set ℂ} {G : ℕ → ℂ → ℂ} {H : ℂ → ℂ} {z : ℂ}
    (hG : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) D G H)
    (he : ∀ n, InvariantCoefficient (G n) (rescaledCoefficient μ r n))
    (hz : z ∈ D) (hd : deriv H z ≠ 0) (hreg : H z ∈ regularLocus U r μ) :
    ∃ (A V : Set ℂ) (φ : ℂ → ℂ) (ω : ℂ), z ∈ A ∧ A ⊆ D ∧ MapsTo H A V ∧
      IsRegularFieldChart U r μ V φ ω ∧ IsRegularFieldChart U r μ A (φ ∘ H) ω := by
  obtain ⟨V, hzV, φ, ω, hV⟩ := hreg
  obtain ⟨W, Y, k, hzW, _, hWD, hp, _, _⟩ :=
    LocalHolomorphicInverse.local_holomorphic_inverse D H z hG.1 hz hd
  let A := W ∩ H ⁻¹' V
  have hcont : ContinuousOn H W := fun w hw => (hp.1.2 w hw).continuousAt.continuousWithinAt
  have ha : IsOpen A := hcont.isOpen_inter_preimage hp.1.1 hV.1.1.1
  have hAD : A ⊆ D := inter_subset_left.trans hWD
  have hGA : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) A G H :=
    ⟨⟨ha, fun w hw => hG.1.2 w (hAD hw)⟩, hG.2.1, fun _ hK hKA => hG.2.2 hK (hKA.trans hAD)⟩
  have hinj : InjOn H A := hp.2.2.2.2.1.injOn.mono inter_subset_left
  have hm : MapsTo H A V := fun _ hw => hw.2
  exact ⟨A, V, φ, ω, ⟨hzW, hzV⟩, hAD, hm, hV,
    transport_regularChart hGA hinj hm hV (Eventually.of_forall fun n => ae_restrict_of_ae (he n))⟩

private theorem regular_image {U : FreeUltrafilter} {r : ℕ → ℝ} {μ : ℂ → ℂ}
    {D : Set ℂ} {G : ℕ → ℂ → ℂ} {H : ℂ → ℂ} {z : ℂ}
    (hG : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) D G H)
    (he : ∀ n, InvariantCoefficient (G n) (rescaledCoefficient μ r n))
    (hz : z ∈ D) (hd : deriv H z ≠ 0) (hreg : z ∈ regularLocus U r μ) :
    H z ∈ regularLocus U r μ := by
  have : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨V, hzV, φ, ω, hV⟩ := hreg
  obtain ⟨a, b, _, hb, hsub, k, K, _, hk, hright, _, heK, hconv, _⟩ :=
    regularInverseGermConvergence (freeFilter U) (fun _ => univ) D G H z V
      hG hz hd hV.1.1.1 hzV
  let W := ball (H z) b
  have he' : ∀ᶠ n in freeFilter U, pullback (K n) (rescaledCoefficient μ r n)
      =ᵐ[planeArea.restrict W] rescaledCoefficient μ r n := by
    filter_upwards [heK, hconv.2.1, hG.2.1] with n hn hKn hGn
    exact inverse_invariance hGn hKn (mapsTo_univ _ _)
      hn.2.2.2 (ae_restrict_of_ae (he n))
  exact ⟨W, mem_ball_self hb, φ ∘ k, ω,
    transport_regularChart hconv hright.injOn
      (fun _ hw => (hsub (ball_subset_closedBall (hk hw))).2) hV he'⟩

theorem rescaledIterate_preserves_regularField :
    Specs.YeChenExp.MRegularLaw.rescaledIterate_preserves_regularField_type := by
  intro c U r i S D μ H hc hr hμ hD hnc hG
  have hd := conformal_rescaledIterate_limit hc hr.1 hD hnc hG
  have he := invariant_rescaledIterate c r i μ hc hr.1 hμ.2
  refine ⟨hd, ?_, ?_⟩
  · intro z hz
    constructor
    · exact regular_image hG he hz (hd z hz)
    · intro hreg
      obtain ⟨A, V, φ, ω, hzA, _, _, _, hA⟩ :=
        regularChart_at_preimage hG he hz (hd z hz) hreg
      exact ⟨A, hzA, φ ∘ H, ω, hA⟩
  · rintro z ⟨hz, hreg⟩
    have hreg' := regular_image hG he hz (hd z hz) hreg
    obtain ⟨A, V, φ, ω, hzA, hAD, hm, hV, hA⟩ :=
      regularChart_at_preimage hG he hz (hd z hz) hreg'
    have hh : HolomorphicOn A H := ⟨hA.1.1.1, fun w hw => hG.1.2 w (hAD hw)⟩
    calc
      pullback H (regularField U r μ) z = pullback H (pullback φ (fun _ => ω)) z := by
        simp only [Specs.YeChenExp.Field.pullback, regularField_eqOn_chart hV (hm hzA)]
      _ = pullback (φ ∘ H) (fun _ => ω) z := (pullback_comp A V H φ _ hh hV.1.1 hm hzA).symm
      _ = regularField U r μ z := (regularField_eqOn_chart hA hzA).symm

end YeChenExp
