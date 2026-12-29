import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SobolevPatch
import MathGenome.FourierSobolev.Topics.P102.Trace

noncomputable section
open Filter Set MeasureTheory P102.U4 P102.Trace.Ordinary
open scoped ContDiff Topology NNReal
namespace FourVolumes.EQ01.SobolevPatch
open FourVolumes.EQ01.Spatial.Spec hiding Space multiPartial MultiIndex boundaryMeasure
set_option maxHeartbeats 800000

theorem localDensity : Spec.localDensity := by
  intro d m 𝕜 _ Ω f hf U hU
  obtain ⟨u, hu⟩ := hf U hU
  obtain ⟨a,v,ha,hv,_⟩ := meyersSerrin_smoothDensity U m 2 (by simp) (P201.hToW 𝕜 U m u)
  exact ⟨P201.hToW 𝕜 U m u, v, a, hu, hv, ha⟩

theorem compactDensity : Spec.compactDensity := by
  intro d m 𝕜 _ Ω u hu
  obtain ⟨w,hw,_,_⟩ := zeroExtension_compact Ω m 2 (by simp) u hu
  obtain ⟨K,hK,hz⟩ := hu
  have hwK : ∀ᵐ x ∂volume, x ∉ K → sobolevUnderlying w x = 0 := by
    rw [hw]
    filter_upwards [lpZeroExtension_ae Ω 2 (sobolevUnderlying u),
      (ae_restrict_iff' Ω.isOpen.measurableSet).mp hz] with x hx he
    intro hn
    rw [hx]
    by_cases h : x ∈ Ω
    · exact (indicator_of_mem h _).trans (he h hn)
    · exact indicator_of_notMem h _
  obtain ⟨δ,hδ,_,hs⟩ := exists_supportRadius K hK zero_lt_one
  choose a v ha hv ht using fun k : ℕ =>
    exists_mollified_approximation (by simp) w K hwK hδ
      (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
  have hlim : Tendsto v atTop (𝓝 w) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hv k).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  let R := sobolevRestrictCLM (m := m) (p := 2) (𝕜 := 𝕜) Ω
  have hR : R w = u := by
    apply sobolevUnderlying_injective Ω m 2
    change domainLpRestrict Ω (sobolevUnderlying w) = _
    rw [hw, domainLpRestrict_zeroExtension]
  refine ⟨R ∘ v, fun k => ⟨a k, (a k).contDiff, (a k).hasCompactSupport,
    (ht k).trans hs⟩, hR ▸ (R.continuous.tendsto w).comp hlim, ?_⟩
  intro k α
  exact (domainLpRestrict_ae Ω (sobolevDerivative (v k) α)).trans (ae_restrict_of_ae (ha k α))

variable {d m r : ℕ} {𝕜 : Type} [RCLike 𝕜] {U V : Domain d}

def lowerJet (U : Domain d) (α : MultiIndex d) (h : α.card + r ≤ m) :
    W 𝕜 U m 2 →L[𝕜] W 𝕜 U r 2 := by
  let b : SobolevIndex d r → SobolevIndex d m := fun β =>
    ⟨β.val + α, by rw [Multiset.card_add, add_comm]; exact (Nat.add_le_add_left β.property _).trans h⟩
  let A : W 𝕜 U m 2 →ₗ[𝕜] W 𝕜 U r 2 := {
    toFun := fun u => ⟨WithLp.toLp 1 (fun β => sobolevDerivative u (b β)), by
      rw [mem_sobolevSubmodule_iff]
      intro β
      apply (distributionPartial_eq_regularLp_iff U 2 _ _ _).mp
      change distributionPartial β.val (regularDistribution U
        (sobolevDerivative u (b (zeroSobolevIndex d r)))) =
        regularDistribution U (sobolevDerivative u (b β))
      rw [← sobolev_derivative_distribution, ← sobolev_derivative_distribution,
        ← derivative_add]
      simp [b, zeroSobolevIndex]⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  apply A.mkContinuous (Fintype.card (SobolevIndex d r))
  intro u
  rw [sobolev_norm, sobolev_norm]
  calc
    _ ≤ ∑ _ : SobolevIndex d r, ∑ γ : SobolevIndex d m, ‖sobolevDerivative u γ‖ :=
      Finset.sum_le_sum fun β _ => Finset.single_le_sum
        (f := fun γ => ‖sobolevDerivative u γ‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (b β))
    _ = _ := by simp

theorem lowerJet_zero (α : SobolevIndex d m) (h : α.val.card + r ≤ m) (u : W 𝕜 U m 2) :
    sobolevUnderlying (lowerJet U α.val h u) = sobolevDerivative u α := by
  change sobolevDerivative u ⟨0 + α.val, _⟩ = _
  congr 1
  exact Subtype.ext (zero_add _)

theorem traceJets : Spec.traceJets := by
  intro n m 𝕜 _ D hD
  obtain ⟨_,_,T,hT,_⟩ := ordinary_trace.1 n (P201.graphFrame n) D hD 𝕜 2 (by simp)
  refine ⟨T,hT,?_⟩
  intro α hα
  let A := lowerJet (𝕜 := 𝕜) (m := m) (r := 1) D α.val hα
  refine ⟨A, lowerJet_zero α hα, ?_⟩
  intro u v hv
  have h := (A.continuous.tendsto u).comp hv
  exact ⟨h, (T.continuous.tendsto _).comp h⟩

private def cutLp (V : Domain d) (u : DomainLp 𝕜 U 2) : DomainLp 𝕜 V 2 :=
  domainLpRestrict V (lpZeroExtension U 2 u)

private theorem cutLp_ae (u : DomainLp 𝕜 U 2) :
    cutLp V u =ᵐ[domainMeasure V] (U : Set (Space d)).indicator u :=
  (domainLpRestrict_ae V _).trans (ae_restrict_of_ae (lpZeroExtension_ae U 2 u))

open P102.Sobolev.Extension in
private theorem cutLp_congr (u v : W 𝕜 U 1 2)
    (h : sobolevUnderlying u =ᵐ[domainMeasure (U ⊓ V)] sobolevUnderlying v)
    (α : SobolevIndex d 1) :
    cutLp V (sobolevDerivative u α) = cutLp V (sobolevDerivative v α) := by
  let i : U ⊓ V ≤ U := inf_le_left
  let R := P102.Sobolev.Extension.sobolevRestrict (𝕜 := 𝕜) i 1 2
  have hh : R u = R v := by
    apply sobolevUnderlying_injective _ 1 2
    exact Lp.ext ((sobolevRestrict_derivative_ae i 1 2 u (zeroSobolevIndex d 1)).trans
      (h.trans (sobolevRestrict_derivative_ae i 1 2 v (zeroSobolevIndex d 1)).symm))
  have he : sobolevDerivative u α =ᵐ[domainMeasure (U ⊓ V)] sobolevDerivative v α := by
    have a := sobolevRestrict_derivative_ae i 1 2 u α
    change sobolevDerivative (R u) α =ᵐ[_] _ at a
    rw [hh] at a
    exact a.symm.trans (sobolevRestrict_derivative_ae i 1 2 v α)
  apply Lp.ext
  refine (cutLp_ae _).trans (EventuallyEq.trans ?_ (cutLp_ae _).symm)
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet,
    ae_restrict_of_ae ((ae_restrict_iff' (U ⊓ V).isOpen.measurableSet).mp he)] with x hx heq
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU, indicator_of_mem hxU, heq ⟨hxU,hx⟩]
  · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]

private theorem firstCut {n : ℕ} {D O B : Domain (n+1)}
    (hD : P201.IsBoundedLipschitzOpen D) (hB : CompactlyContained B O)
    (T : W 𝕜 D 1 2 →L[𝕜] BoundaryLp 𝕜 D 2) (hT : IsTrace T)
    (u : W 𝕜 D 1 2) (hz : ∀ᵐ x ∂boundaryMeasure D, x ∈ O → T u x = 0) :
    ∃ v : W 𝕜 B 1 2, ∀ α, sobolevDerivative v α = cutLp B (sobolevDerivative u α) := by
  obtain ⟨χ,_,G,hG,_,hχ⟩ := P102.U4.cutoff _ O ⟨_,hB.1⟩ hB.2
  obtain ⟨M,hM,ht⟩ := exists_sobolevCutoffCLM cutoff_compatibility
    (P201.graphFrame n) hD (by simp) T hT χ χ.contDiff χ.hasCompactSupport
  have hm : M u ∈ sobolevZeroSubmodule 𝕜 D 1 2 := by
    rw [← ordinary_trace.2.1 n (P201.graphFrame n) D hD 𝕜 2 (by simp) T hT]
    change T (M u) = 0
    apply Lp.ext
    filter_upwards [ht u, hz, Lp.coeFn_zero 𝕜 2 (boundaryMeasure D)] with x hx he h0
    rw [hx, h0, Pi.zero_apply]
    by_cases ho : x ∈ O
    · rw [he ho, smul_zero]
    · have hc : χ x = 0 := by
        by_contra hn
        exact ho (χ.tsupport_subset (subset_tsupport _ hn))
      rw [hc, zero_smul]
  have he : sobolevUnderlying (M u) =ᵐ[domainMeasure (D ⊓ B)] sobolevUnderlying u := by
    filter_upwards [ae_restrict_mem (D ⊓ B).isOpen.measurableSet,
      (hM u).filter_mono (ae_mono (Measure.restrict_mono
        (show D ⊓ B ≤ D from inf_le_left) le_rfl))] with x hx hx'
    rw [hx', hχ x (hG (subset_closure hx.2)), one_smul]
  obtain ⟨E,_,hE,_⟩ := zeroExtension_operator (𝕜 := 𝕜) D 1 2 (by simp)
  refine ⟨sobolevRestrict B (E ⟨M u, hm⟩), fun α => ?_⟩
  rw [sobolevRestrict_derivative, hE]
  exact cutLp_congr _ _ he α

theorem extendSide : Spec.extendSide := by
  intro n m 𝕜 _ D O B hD hB T hT u hz
  let v := fun α : SobolevIndex (n+1) m => cutLp B (sobolevDerivative u α)
  have eq (α : MultiIndex (n+1)) (ha : α.card ≤ m) :
      distributionPartial α (regularDistribution B (v (zeroSobolevIndex _ m))) =
        regularDistribution B (v ⟨α,ha⟩) := by
    induction α using Multiset.induction_on with
    | empty => exact derivative_zero _ _ _ _
    | @cons i β ih =>
      have hb : β.card < m := by rw [Multiset.card_cons] at ha; exact ha
      let a : SobolevIndex (n+1) m := ⟨β,hb.le⟩
      let w := lowerJet (r := 1) (m := m) D β hb u
      have hw : sobolevUnderlying w = sobolevDerivative u a := lowerJet_zero a hb u
      obtain ⟨z,hz'⟩ := firstCut hD hB T hT w (hz a hb w hw)
      have h0 : sobolevUnderlying z = v a := (hz' (zeroSobolevIndex _ 1)).trans
        (congrArg (cutLp B) hw)
      have hd := sobolev_derivative_distribution B 1 2 z (firstSobolevIndex i)
      rw [h0, hz'] at hd
      conv_lhs => rw [← Multiset.singleton_add, derivative_add, ih hb.le]
      exact hd
  have hm : WithLp.toLp 1 v ∈ sobolevSubmodule 𝕜 B m 2 := by
    rw [mem_sobolevSubmodule_iff]
    intro α
    exact (distributionPartial_eq_regularLp_iff B 2 _ _ _).mp (eq α.val α.property)
  exact ⟨⟨_,hm⟩, fun α => cutLp_ae _⟩

private theorem orderZero (f : DomainLp 𝕜 U 2) :
    ∃ u : W 𝕜 U 0 2, sobolevUnderlying u = f := by
  change f ∈ range (@sobolevUnderlying d 𝕜 _ U 0 2 _)
  rw [sobolev_range]
  intro α h
  have : α = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  subst α
  exact ⟨f, derivative_zero _ _ _ _⟩

private theorem orderSucc (f : DomainLp 𝕜 U 2)
    (h : ∀ i : Fin d, ∃ v : W 𝕜 U m 2,
      distributionPartial {i} (regularDistribution U f) =
        regularDistribution U (sobolevUnderlying v)) :
    ∃ u : W 𝕜 U (m+1) 2, sobolevUnderlying u = f := by
  change f ∈ range (@sobolevUnderlying d 𝕜 _ U (m+1) 2 _)
  rw [sobolev_range]
  intro α ha
  induction α using Multiset.induction_on with
  | empty => exact ⟨f, derivative_zero _ _ _ _⟩
  | @cons i β _ =>
    obtain ⟨v,hv⟩ := h i
    have hb : β.card ≤ m := by simpa using ha
    refine ⟨sobolevDerivative v ⟨β,hb⟩, ?_⟩
    rw [← Multiset.singleton_add, add_comm, derivative_add, hv]
    exact sobolev_derivative_distribution U m 2 v ⟨β,hb⟩

private def partialJet (u : W 𝕜 U (m+1) 2) (i : Fin d) : W 𝕜 U m 2 :=
  lowerJet U {i} (by simp [add_comm]) u

private theorem partialJet_eq (u : W 𝕜 U (m+1) 2) (i : Fin d) :
    sobolevUnderlying (partialJet u i) = sobolevDerivative u ⟨{i}, by simp⟩ :=
  lowerJet_zero ⟨{i}, by simp⟩ (by simp [add_comm]) u

private theorem regularProduct (a : SmoothCoefficient 𝕜 U)
    (v w : DomainLp 𝕜 U 2) (hw : w =ᵐ[domainMeasure U] fun x => a.val x * v x) :
    regularDistribution U w = distributionMultiplier a (regularDistribution U v) := by
  ext ψ
  change regularDistribution U w ψ = regularDistribution U v (coefficientTestProduct a ψ)
  rw [regular_pairing d 𝕜 U _ (domainLp_locallyIntegrable U 2 _),
    regular_pairing d 𝕜 U _ (domainLp_locallyIntegrable U 2 _)]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [hx]
  change a.val x * v x * ψ x = v x * (a.val x * ψ x)
  ring

theorem smoothProduct (hU : IsCompact (closure (U : Set (Space d))))
    (a : Space d → 𝕜) (ha : ∀ x ∈ closure (U : Set (Space d)), ContDiffAt ℝ ∞ a x)
    (u : W 𝕜 U m 2) :
    ∃ v : W 𝕜 U m 2, sobolevUnderlying v =ᵐ[domainMeasure U]
      fun x => a x * sobolevUnderlying u x := by
  induction m generalizing a with
  | zero =>
    have hc : ContinuousOn a (closure (U : Set (Space d))) :=
      fun x hx => (ha x hx).continuousAt.continuousWithinAt
    obtain ⟨C,hC⟩ := hU.exists_bound_of_continuousOn hc
    have hm : MemLp a ⊤ (domainMeasure U) :=
      memLp_top_of_bound ((hc.mono subset_closure).aestronglyMeasurable U.isOpen.measurableSet)
        C ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx))
    have hp : MemLp (fun x => a x * sobolevUnderlying u x) 2 (domainMeasure U) :=
      hm.mul (Lp.memLp _)
    obtain ⟨v,hv⟩ := orderZero (U := U) (hp.toLp _)
    exact ⟨v, hv.symm ▸ hp.coeFn_toLp⟩
  | succ m ih =>
    let c : SmoothCoefficient 𝕜 U := ⟨a, fun x hx => (ha x (subset_closure hx)).contDiffWithinAt⟩
    let w := lowerJet (m := m+1) (r := m) U 0 (by simp) u
    have hw : sobolevUnderlying w = sobolevUnderlying u :=
      lowerJet_zero (zeroSobolevIndex d (m+1)) (by simp [zeroSobolevIndex]) u
    obtain ⟨b,hb⟩ := ih a ha w
    rw [hw] at hb
    suffices ∃ v : W 𝕜 U (m+1) 2, sobolevUnderlying v = sobolevUnderlying b by
      obtain ⟨v,hv⟩ := this
      exact ⟨v, by rw [hv]; exact hb⟩
    apply orderSucc
    intro i
    obtain ⟨p,hp⟩ := ih (coefficientPartial i c).val (fun x hx =>
      ((ha x hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) w
    rw [hw] at hp
    obtain ⟨q,hq⟩ := ih a ha (partialJet u i)
    refine ⟨p + q, ?_⟩
    have hadd : regularDistribution U (sobolevUnderlying (p + q)) =
        regularDistribution U (sobolevUnderlying p) + regularDistribution U (sobolevUnderlying q) := by
      ext ψ
      simp only [add_apply, regularLp_pairing U 2]
      exact map_add (lpTestPairing U 2 ψ) _ _
    rw [hadd, regularProduct c _ _ hb, distributionMultiplier_productRule,
      regularProduct (coefficientPartial i c) _ _ hp, regularProduct c _ _ hq,
      partialJet_eq]
    exact congrArg (fun t => _ + distributionMultiplier c t)
      (sobolev_derivative_distribution U (m+1) 2 u ⟨{i},by simp⟩)

variable {L M : ℝ≥0}

private theorem chainFirst (hd : 0 < d) (g : BiLipschitzChart U V L M)
    (u : W 𝕜 U m 2) (hm : 0 < m) (j : Fin d) :
    ∃ f : DomainLp 𝕜 V 2,
      distributionPartial {j} (regularDistribution V (g.lpPullback 𝕜 2 (sobolevUnderlying u))) =
        regularDistribution V f ∧
      f =ᵐ[domainMeasure V] fun x => ∑ i : Fin d, chartDerivative g x (coordinateVector d j) i •
        sobolevDerivative u ⟨{i}, by simp; exact hm⟩ (g.toFun x) := by
  let w := lowerJet (m := m) (r := 1) U 0 (by simpa only [Multiset.card_zero, zero_add] using
    (show 1 ≤ m from hm)) u
  have hw : sobolevUnderlying w = sobolevUnderlying u :=
    lowerJet_zero (zeroSobolevIndex d m) (by simp [zeroSobolevIndex]; exact hm) u
  have he (i : Fin d) : firstWeakDerivative w i = sobolevDerivative u ⟨{i}, by simp; exact hm⟩ := by
    change sobolevDerivative u ⟨{i} + 0, _⟩ = _
    congr 1
  let z := g.sobolevPullback meyersSerrin_smoothDensity hd 𝕜 2 w
  refine ⟨firstWeakDerivative z j, ?_, ?_⟩
  · have hz := sobolev_derivative_distribution V 1 2 z (firstSobolevIndex j)
    unfold z at hz
    rw [BiLipschitzChart.sobolevPullback_underlying, hw] at hz
    exact hz
  · unfold z
    rw [BiLipschitzChart.sobolevPullback_derivative]
    simpa only [he] using g.derivativePullback_ae 𝕜 2 w j

private theorem pullExists (hd : 0 < d) (g : BiLipschitzChart U V L M)
    (hV : IsCompact (closure (V : Set (Space d))))
    (hg : ∀ x ∈ closure (V : Set (Space d)), ContDiffAt ℝ ∞ g.toFun x)
    (u : W 𝕜 U m 2) :
    ∃ v : W 𝕜 V m 2, sobolevUnderlying v = g.lpPullback 𝕜 2 (sobolevUnderlying u) := by
  induction m with
  | zero => exact orderZero _
  | succ m ih =>
    apply orderSucc
    intro j
    obtain ⟨f,hf,he⟩ := chainFirst hd g u (Nat.succ_pos _) j
    let a (i : Fin d) (x : Space d) : 𝕜 :=
      RCLike.ofRealCLM (chartDerivative g x (coordinateVector d j) i)
    have ha (i : Fin d) (x) (hx : x ∈ closure (V : Set (Space d))) :
        ContDiffAt ℝ ∞ (a i) x := by
      let A : Space d →L[ℝ] 𝕜 := RCLike.ofRealCLM.comp (EuclideanSpace.proj i)
      exact A.contDiff.contDiffAt.comp x
        (((hg x hx).fderiv_right (m := ∞) (by simp)).clm_apply
          (contDiffAt_const (c := coordinateVector d j)))
    choose w hw using fun i => ih (partialJet u i)
    choose b hb using fun i => smoothProduct hV (a i) (ha i) (w i)
    have hterm (i : Fin d) : sobolevUnderlying (b i) =ᵐ[domainMeasure V]
        fun x => chartDerivative g x (coordinateVector d j) i •
          sobolevDerivative u ⟨{i}, by simp⟩ (g.toFun x) := by
      have hh := hb i
      rw [hw, partialJet_eq] at hh
      filter_upwards [hh, g.lpPullback_ae 𝕜 2 (sobolevDerivative u ⟨{i},by simp⟩)] with x hx hx'
      rw [hx,hx']
      exact (RCLike.real_smul_eq_coe_mul _ _).symm
    refine ⟨∑ i, b i, ?_⟩
    have hs : sobolevUnderlying (∑ i, b i) = ∑ i, sobolevUnderlying (b i) :=
      map_sum (sobolevUnderlyingCLM V m 2) b Finset.univ
    have hsum : (∑ i, sobolevUnderlying (b i)) = f := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => sobolevUnderlying (b i)),
        ae_all_iff.mpr hterm, he] with x hx hy hz
      rw [hx,hz,Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => hy i
    rw [hs, hsum]
    exact hf

private theorem chartBound {g : Space d → Space d}
    (hV : IsCompact (closure (V : Set (Space d))))
    (hg : ∀ x ∈ closure (V : Set (Space d)), ContDiffAt ℝ ∞ g x) :
    ∃ C, LipschitzOnWith C g (V : Set (Space d)) := by
  have hl : LocallyLipschitzOn (closure (V : Set (Space d))) g := by
    intro x hx
    obtain ⟨C,s,hs,h⟩ := ((hg x hx).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds hs,h⟩
  obtain ⟨C,hC⟩ := hl.exists_lipschitzOnWith_of_compact hV
  exact ⟨C,hC.mono subset_closure⟩

theorem chartRule : Spec.chartRule := by
  intro d m 𝕜 _ hd U V g h hV hU hg hh hgu hhv hleft hright
  obtain ⟨L,hL⟩ := chartBound hV hg
  obtain ⟨M,hM⟩ := chartBound hU hh
  let G : BiLipschitzChart U V L M := ⟨g,h,hgu,hhv,hleft,hright,hL,hM⟩
  choose A hA using fun u : W 𝕜 U m 2 => pullExists hd G hV hg u
  let Q := (G.lpPullback 𝕜 2).comp (sobolevUnderlyingCLM U m 2)
  let R := sobolevUnderlyingCLM (𝕜 := 𝕜) V m 2
  have he (u) : R (A u) = Q u := hA u
  have hi : Function.Injective R := sobolevUnderlying_injective V m 2
  let F : W 𝕜 U m 2 →ₗ[𝕜] W 𝕜 V m 2 := {
    toFun := A
    map_add' := by
      intro u v
      apply hi
      rw [he,map_add,map_add,he,he]
    map_smul' := by
      intro c u
      apply hi
      rw [he,map_smul,map_smul,he]
      rfl }
  have hc : IsClosed (F.graph : Set (W 𝕜 U m 2 × W 𝕜 V m 2)) := by
    have hset : (F.graph : Set (W 𝕜 U m 2 × W 𝕜 V m 2)) = {z | R z.2 = Q z.1} := by
      ext z
      change z.2 = A z.1 ↔ R z.2 = Q z.1
      rw [← he, hi.eq_iff]
    rw [hset]
    exact isClosed_eq (R.continuous.comp continuous_snd) (Q.continuous.comp continuous_fst)
  let T := ContinuousLinearMap.ofIsClosedGraph hc
  have ht (u) : sobolevUnderlying (T u) = G.lpPullback 𝕜 2 (sobolevUnderlying u) := hA u
  have ha (u) : sobolevUnderlying (T u) =ᵐ[domainMeasure V] (sobolevUnderlying u ∘ g) := by
    rw [ht]
    exact G.lpPullback_ae 𝕜 2 _
  refine ⟨T,ha,?_,?_⟩
  · intro u f hf hu
    have hg' : ContDiffOn ℝ ∞ g V := fun x hx => (hg x (subset_closure hx)).contDiffWithinAt
    apply representsSobolevOn_of_underlying (hf.comp hg' hgu)
    exact (ha u).trans (G.ae_comp (P := fun y => sobolevUnderlying u y = f y) hu)
  · intro hm u j
    obtain ⟨v,hv,hv'⟩ := chainFirst hd G u hm j
    rw [← ht] at hv
    have heq := sobolev_derivative_unique V m 2 (T u) ⟨{j},by simp; exact hm⟩ v hv
    rw [← heq]
    exact hv'

end FourVolumes.EQ01.SobolevPatch
