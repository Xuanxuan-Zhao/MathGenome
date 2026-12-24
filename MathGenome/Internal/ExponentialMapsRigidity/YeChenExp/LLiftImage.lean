import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLiftImage
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPullback

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularBoundary
noncomputable section

open Filter Function MeasureTheory Metric Set D12Complex
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.LLiftImage Specs.YeChenExp.M131 Specs.YeChenExp.MRegularBoundary
open private chart_deriv_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M131
open private component_nonconstant pullback_eqOn_of_eqOn pullback_id from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws

private theorem holomorphic_of_compact_convergence {l : Filter ℕ} [l.NeBot]
    {O : ℕ → Set ℂ} {V : Set ℂ} {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hV : IsOpen V) (hG : ∀ᶠ n in l, HolomorphicOn (O n) (G n))
    (hc : CompactConvergesOn l O V G g) : HolomorphicOn V g := by
  refine ⟨hV, fun z hz => ?_⟩
  obtain ⟨s, hs, hsub⟩ := isOpen_iff.mp hV z hz
  have hclosed : closedBall z (s / 2) ⊆ V :=
    (closedBall_subset_ball (half_lt_self hs)).trans hsub
  have hsmall : ball z (s / 2) ⊆ V := ball_subset_closedBall.trans hclosed
  have hu : TendstoLocallyUniformlyOn G g l V :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).2
      fun K hKV hK => (hc hK hKV).2
  have hdiff : ∀ᶠ n in l, DifferentiableOn ℂ (G n) (ball z (s / 2)) := by
    filter_upwards [hG, (hc (isCompact_closedBall _ _) hclosed).1] with n hn hOn w hw
    exact (hn.2 w (hOn (ball_subset_closedBall hw))).differentiableWithinAt
  exact ((hu.mono hsmall).differentiableOn hdiff isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self (half_pos hs)))

private theorem lift_pullback_ae {c : ℂ} {μ J B : ℂ → ℂ} {O : Set ℂ}
    {r : ℝ} {m : ℕ} (hc : c ≠ 0) (hr : 0 < r)
    (hinv : Specs.YeChenExp.Field.InvariantCoefficient (f c) μ)
    (hJ : UnivalentOn O J) (hB : HolomorphicOn O B)
    (hformula : ∀ z, B z = (f c)^[m] (J z) / (r : ℂ)) :
    pullback B (fun w => μ ((r : ℂ) * w)) =ᵐ[planeArea.restrict O] pullback J μ := by
  let S : ℂ → ℂ := fun w => (r : ℂ) * w
  have hS : HolomorphicOn univ S :=
    ⟨isOpen_univ, fun w _ => differentiableAt_id.const_mul _⟩
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpS : pullback S μ = fun w => μ ((r : ℂ) * w) := by
    funext w
    have hd : deriv S w = (r : ℂ) := by simp [S]
    change μ (S w) * (starRingEnd ℂ (deriv S w) / deriv S w) = μ ((r : ℂ) * w)
    rw [hd, Complex.conj_ofReal, div_self hrC, mul_one]
  have hiter := (iterate_conformal hc m).1
  have heq : S ∘ B = (f c)^[m] ∘ J := by
    funext z
    change (r : ℂ) * B z = (f c)^[m] (J z)
    rw [hformula, mul_div_cancel₀ _ hrC]
  have hcomp : EqOn (pullback B (pullback S μ))
      (pullback J (pullback ((f c)^[m]) μ)) O := by
    intro z hz
    exact (pullback_comp O univ B S μ hB hS (mapsTo_univ _ _) hz).symm.trans
      ((congrArg (fun H => pullback H μ z) heq).trans
        (pullback_comp O univ J ((f c)^[m]) μ hJ.1 hiter (mapsTo_univ _ _) hz))
  have hi := invariant_pullback_iterate univ (f c) μ (iterate_conformal hc 1).1
    (component_nonconstant isOpen_univ fun z _ => by
      rw [(hasDerivAt_f c z).deriv]
      exact f_ne_zero hc z)
    (mapsTo_univ _ _) (ae_restrict_of_ae hinv) m
  rw [← hpS]
  have hae : pullback B (pullback S μ) =ᵐ[planeArea.restrict O]
      pullback J (pullback ((f c)^[m]) μ) :=
    (ae_restrict_iff' hB.1.measurableSet).mpr (Eventually.of_forall fun _ hz => hcomp hz)
  exact hae.trans
    (pullback_congr_ae O univ J _ _ hJ.1
      (component_nonconstant hJ.1.1 fun _ hz => chart_deriv_ne_zero hJ hz)
      MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _) hi)

private theorem inverse_lift_pullback_ae {O D : Set ℂ} {B K J μ ν : ℂ → ℂ}
    (hB : HolomorphicOn O B) (hK : HolomorphicOn D K) (hKD : MapsTo K D O)
    (hright : RightInvOn K B D)
    (he : pullback B ν =ᵐ[planeArea.restrict O] pullback J μ) :
    pullback K (pullback J μ) =ᵐ[planeArea.restrict D] ν := by
  have hd : ∀ w ∈ D, deriv K w ≠ 0 := by
    intro w hw hz
    have hlocal : B ∘ K =ᶠ[𝓝 w] id :=
      Eventually.mono (hK.1.mem_nhds hw) fun _ h => hright h
    have hder := deriv_comp w (hB.2 _ (hKD hw)) (hK.2 _ hw)
    rw [hlocal.deriv_eq, deriv_id, hz, mul_zero] at hder
    exact one_ne_zero hder
  apply (pullback_congr_ae D O K _ _ hK (component_nonconstant hK.1 hd)
    hB.1.measurableSet.nullMeasurableSet hKD he.symm).trans
  apply (ae_restrict_iff' hK.1.measurableSet).mpr
  refine Eventually.of_forall fun w hw => ?_
  exact (pullback_comp D O K B ν hK hB hKD hw).symm.trans
    ((pullback_eqOn_of_eqOn (μ := ν) hK.1
      (show EqOn (B ∘ K) id D from hright) hw).trans (pullback_id ν w))

private theorem locallyL1_replace {l : Filter ℕ} {D : Set ℂ}
    {a b : ℂ → ℂ} {u v : ℕ → ℂ → ℂ}
    (hc : LocallyL1ConvergesOn l (fun _ => D) D u a)
    (huv : ∀ᶠ n in l, u n =ᵐ[planeArea.restrict D] v n) (hab : EqOn a b D) :
    LocallyL1ConvergesOn l (fun _ => univ) D v b := by
  intro K hK hKD
  obtain ⟨ha, hu, ht⟩ := hc hK hKD
  have habK : a =ᵐ[planeArea.restrict K] b := (ae_restrict_iff' hK.measurableSet).mpr
    (Eventually.of_forall fun _ hz => hab (hKD hz))
  have he := huv.mono fun _ hn => ae_restrict_of_ae_restrict_of_subset hKD hn
  refine ⟨ha.congr_fun_ae habK, ?_, ?_⟩
  · filter_upwards [hu, he] with n hn hen
    exact ⟨subset_univ _, hn.2.congr_fun_ae hen⟩
  · apply ht.congr'
    filter_upwards [he] with n hn
    apply integral_congr_ae
    filter_upwards [hn, habK] with z hz hz'
    rw [hz, hz']

theorem liftImage_regular_conditional
    (hboundary : regularLocus_disjoint_closedSingularSet_type) : liftImage_regular_type := by
  intro c μ Γ U r O V J m B₀
  dsimp only
  intro hreg hΓ hr hV h1 hbounded hunit herror huniv hcompact hnonconst
  let l := freeFilter U
  let B : ℕ → ℂ → ℂ := fun n z => (f c)^[m n] (J n z) / (r n : ℂ)
  have : l.NeBot := U.1.neBot
  have hcompactB : CompactConvergesOn l O V B B₀ := hcompact
  have hBhol : ∀ᶠ n in l, HolomorphicOn (O n) (B n) :=
    huniv.mono fun _ hn => hn.2.2.1
  have hB₀hol := holomorphic_of_compact_convergence hV.2.1 hBhol hcompactB
  have hBconv : HolomorphicConvergesOn l O V B B₀ := ⟨hB₀hol, hBhol, hcompactB⟩
  have hB₀univ : UnivalentOn V B₀ := by
    refine ⟨hB₀hol, ?_⟩
    rcases injective_or_constant_ultralimit U O V B B₀ hV hBconv (fun K hK hKV => by
      filter_upwards [huniv, (hcompactB hK hKV).1] with n hn hsub
      exact hn.2.2.2.mono hsub) with hinj | ⟨b, hb⟩
    · exact hinj
    · obtain ⟨v, hv, w, hw, hne⟩ := hnonconst
      exact False.elim (hne ((hb hv).trans (hb hw).symm))
  have hBlocal : TendstoLocallyUniformlyOn B B₀ l V :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hV.2.1).2
      fun K hKV hK => (hcompactB hK hKV).2
  have hscale : Tendsto (fun n => (r n : ℂ)) l (𝓝 0) := by
    have hcast : ContinuousAt Complex.ofReal (0 : ℝ) :=
      Complex.continuous_ofReal.continuousAt
    change Tendsto (Complex.ofReal ∘ r) (freeFilter U) (𝓝 (0 : ℂ))
    exact (Complex.ofReal_zero ▸ hcast.tendsto).comp hr.2
  have hscaled : TendstoLocallyUniformlyOn (fun (n : ℕ) (_ : ℂ) => (r n : ℂ))
      (fun _ => (0 : ℂ)) l V :=
    (hscale.tendstoUniformlyOn_const V).tendstoLocallyUniformlyOn
  have hfzero : TendstoLocallyUniformlyOn (fun n => (f c)^[m n] ∘ J n)
      (fun _ => (0 : ℂ)) l V := by
    have hmzero := hscaled.mul₀ hBlocal continuousOn_const
      (fun z hz => (hB₀hol.2 z hz).continuousAt.continuousWithinAt)
    apply (hmzero.congr ?_).congr_right (fun _ _ => zero_mul _)
    intro n z _
    have hrC : (r n : ℂ) ≠ 0 := by exact_mod_cast (hr.1 n).ne'
    exact mul_div_cancel₀ _ hrC
  have hcharts : ChartPullbackData l c O V J (fun _ => 1) 1 m μ :=
    ⟨hreg.1.1, hV, h1, fun _ hK hKV => (hcompactB hK hKV).1,
      huniv.mono fun _ hn => hn.2.1, tendsto_const_nhds,
      Eventually.of_forall fun n => by rw [hreg.1.2.1]; exact mem_univ _,
      hbounded, ⟨V, hV.2.1, h1, Or.inl hfzero⟩, hreg.1.2.2.2.1.1,
      hunit, herror⟩
  obtain ⟨Q, ω, _, _, hQ, _, _, hω, hpull⟩ :=
    lebesgue_chart_pullback_ultralimit U c O V J (fun _ => 1) 1 m μ hcharts
  refine ⟨?_, fun w hw hwB => (Set.disjoint_left.mp (hboundary c μ Γ U r hreg hΓ hr).1) hw hwB⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨a, s, _, hs, haV, k, K, _, hk, hright, _, hKinverse, hKconv, hinverse⟩ :=
    inverse_pullback_locallyL1 l O O V V B B₀ (fun n => pullback (J n) μ)
      (limitCoefficient Q ω) z hBconv hz (chart_deriv_ne_zero hB₀univ hz) hV.2.1 hz hpull
  let D := ball (B₀ z) s
  have hkV : MapsTo k D V := fun w hw =>
    (haV (ball_subset_closedBall (hk hw))).1
  have hφ : UnivalentOn D (Q ∘ k) := by
    refine ⟨⟨hKconv.1.1, fun w hw => (hQ.1.2 _ (hkV hw)).comp w (hKconv.1.2 w hw)⟩, ?_⟩
    exact hQ.2.comp (hright.injOn) hkV
  refine ⟨D, mem_ball_self hs, Q ∘ k, ω, hφ, hω, ?_⟩
  apply locallyL1_replace hinverse
  · filter_upwards [hKinverse, hKconv.2.1, huniv] with n hKn hKh hn
    have hmaps : MapsTo (K n) D (O n) := fun w hw =>
      hKn.1 (ball_subset_closedBall (hKn.2.2.1 hw))
    exact inverse_lift_pullback_ae hn.2.2.1 hKh hmaps hKn.2.2.2
      (lift_pullback_ae hreg.1.1 (hr.1 n) hreg.1.2.2.2.2 hn.2.1 hn.2.2.1 (fun _ => rfl))
  · exact (pullback_comp D V k Q (fun _ => ω) hKconv.1 hQ.1 hkV).symm

end YeChenExp

theorem _root_.«YeChenExp».«liftImage_regular» : _root_.«Specs».«YeChenExp».«LLiftImage».«liftImage_regular_type» :=
  @_root_.«YeChenExp».«liftImage_regular_conditional» (@_root_.«YeChenExp».«regularLocus_disjoint_closedSingularSet»)
