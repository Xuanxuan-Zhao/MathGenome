import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoConstantLimit
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M142
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPullback
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.MeasureTheory.Measure.OpenPos

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M142
open Set Filter Function MeasureTheory
open scoped Topology

namespace YeChenExp

open private freeFilter_neBot from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
open private component_nonconstant holomorphicOn_iterate pullback_eqOn_of_eqOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
open private l1Dist l1Dist_nonneg l1Dist_triangle from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPullRegular

private theorem compact_ultrafilter_limit {X : Type*} [TopologicalSpace X]
    (U : FreeUltrafilter) {K : Set X} (hK : IsCompact K) {a : ℕ → X}
    (ha : ∀ᶠ n in freeFilter U, a n ∈ K) :
    ∃ x ∈ K, Tendsto a (freeFilter U) (𝓝 x) := by
  exact hK.ultrafilter_le_nhds' (U.1.map a) ha

private theorem real_dilation_pullback {t : ℝ} (ht : t ≠ 0) (μ : ℂ → ℂ) :
    pullback (fun z => (t : ℂ) * z) μ = fun z => μ ((t : ℂ) * z) := by
  funext z
  have hd : deriv (fun z : ℂ => (t : ℂ) * z) z = (t : ℂ) := by
    simpa only [id, mul_one] using ((hasDerivAt_id z).const_mul (t : ℂ)).deriv
  simp [Specs.YeChenExp.Field.pullback, hd, Complex.ofReal_ne_zero.mpr ht]

private theorem dilation_converges_locallyL1 {l : Filter ℕ} [l.NeBot]
    {a : ℕ → ℝ} {t : ℝ} (ha : Tendsto a l (𝓝 t)) (ht : t ≠ 0)
    (ha₀ : ∀ᶠ n in l, a n ≠ 0) (ν : ℕ → ℂ → ℂ) (ω : ℂ)
    (hν : LocallyL1ConvergesOn l (fun _ => univ) univ ν (fun _ => ω)) :
    LocallyL1ConvergesOn l (fun _ => univ) univ
      (fun n z => ν n ((a n : ℂ) * z)) (fun _ => ω) := by
  let G (n : ℕ) (z : ℂ) := (a n : ℂ) * z
  let g (z : ℂ) := (t : ℂ) * z
  have hg : ∀ z : ℂ, HasDerivAt g (t : ℂ) z := fun z => by
    simpa only [g, id, mul_one] using (hasDerivAt_id z).const_mul (t : ℂ)
  have hG : HolomorphicConvergesOn l (fun _ => univ) univ G g := by
    refine ⟨⟨isOpen_univ, fun z _ => (hg z).differentiableAt⟩, ?_, ?_⟩
    · exact Eventually.of_forall fun n => ⟨isOpen_univ, fun z _ => by
        dsimp [G]
        fun_prop⟩
    · intro K hK _
      refine ⟨Eventually.of_forall fun _ => subset_univ _, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
      obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
      have hc : Tendsto (fun n => (a n : ℂ)) l (𝓝 (t : ℂ)) :=
        (Complex.continuous_ofReal.tendsto t).comp ha
      intro ε hε
      have hb : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      filter_upwards [(Metric.tendsto_nhds.mp hc) (ε / max 1 M) (div_pos hε hb)] with n hn z hz
      change dist ((t : ℂ) * z) ((a n : ℂ) * z) < ε
      rw [dist_comm, dist_eq_norm, ← sub_mul, norm_mul]
      calc
        _ ≤ ‖(a n : ℂ) - (t : ℂ)‖ * max 1 M :=
          mul_le_mul_of_nonneg_left ((hM z hz).trans (le_max_right _ _)) (norm_nonneg _)
        _ < ε := (lt_div_iff₀ hb).mp (by simpa only [dist_eq_norm] using hn)
  have hp := pullback_locallyL1_of_conformal l _ _ _ _ G g ν (fun _ => ω) hG
    (fun z _ => (hg z).deriv.symm ▸ Complex.ofReal_ne_zero.mpr ht) isOpen_univ
    (fun _ _ => mem_univ _) hν
  rw [show Specs.YeChenExp.Field.pullback g (fun _ => ω) = fun _ => ω from real_dilation_pullback ht _] at hp
  intro K hK hsub
  obtain ⟨hω, hi, hc⟩ := hp hK hsub
  have he : ∀ᶠ n in l, pullback (G n) (ν n) = fun z => ν n ((a n : ℂ) * z) :=
    ha₀.mono fun n hn => real_dilation_pullback hn _
  refine ⟨hω, (hi.and he).mono ?_, hc.congr' (he.mono ?_)⟩
  · intro n ⟨hn, h⟩
    refine ⟨hn.1, ?_⟩
    change IntegrableOn (fun z => ν n ((a n : ℂ) * z)) K planeArea
    rw [← h]
    exact hn.2
  · intro n h
    exact congrArg (fun v : ℂ → ℂ => ∫ z in K, ‖v z - ω‖ ∂planeArea) h

private theorem pullback_iterate_lift_ae {D : Set ℂ} {c : ℂ} {μ ψ : ℂ → ℂ}
    (hc : c ≠ 0) (hμ : Specs.YeChenExp.Field.InvariantCoefficient (Specs.YeChenExp.Exp.f c) μ)
    (hψ : D12Complex.HolomorphicOn D ψ) (hψ' : ∀ z ∈ D, deriv ψ z ≠ 0)
    {r : ℝ} (hr : r ≠ 0) (d : ℕ)
    (heq : EqOn (fun z => (Specs.YeChenExp.Exp.f c)^[d] ((r : ℂ) * ψ z))
      (fun z => (r : ℂ) * Complex.exp z) D) :
    pullback ψ (fun z => μ ((r : ℂ) * z)) =ᵐ[planeArea.restrict D]
      pullback Complex.exp (fun z => μ ((r : ℂ) * z)) := by
  let f := Specs.YeChenExp.Exp.f c
  let R (z : ℂ) := (r : ℂ) * z
  have hf' (z : ℂ) : HasDerivAt f (c * Complex.exp z) z :=
    (Complex.hasDerivAt_exp z).const_mul c
  have hf : D12Complex.HolomorphicOn univ f :=
    ⟨isOpen_univ, fun z _ => (hf' z).differentiableAt⟩
  have hfmap : MapsTo f univ univ := mapsTo_univ _ _
  have hi := invariant_pullback_iterate univ f μ hf
    (component_nonconstant isOpen_univ fun z _ => by
      rw [(hf' z).deriv]; exact mul_ne_zero hc (Complex.exp_ne_zero z))
    hfmap (by
      change pullback f μ =ᵐ[planeArea.restrict univ] μ
      rw [Measure.restrict_univ]
      exact hμ) d
  have hR : D12Complex.HolomorphicOn univ R :=
    ⟨isOpen_univ, fun z _ => by dsimp [R]; fun_prop⟩
  have hRψ : D12Complex.HolomorphicOn D (R ∘ ψ) :=
    ⟨hψ.1, fun z hz => (hR.2 _ (mem_univ _)).comp z (hψ.2 z hz)⟩
  have he : D12Complex.HolomorphicOn D Complex.exp :=
    ⟨hψ.1, fun z _ => (Complex.hasDerivAt_exp z).differentiableAt⟩
  have hcomp := pullback_congr_ae D univ (R ∘ ψ) _ _ hRψ
    (component_nonconstant hψ.1 fun z hz => by
      have hd := ((hψ.2 z hz).hasDerivAt.const_mul (r : ℂ)).deriv
      change deriv (R ∘ ψ) z = _ at hd
      rw [hd]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (hψ' z hz))
    MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _) hi
  rw [← show pullback R μ = (fun z => μ ((r : ℂ) * z)) from real_dilation_pullback hr μ]
  filter_upwards [hcomp, ae_restrict_mem hψ.1.measurableSet] with z hz hzD
  calc
    _ = pullback (R ∘ ψ) μ z := (pullback_comp D univ ψ R μ hψ hR (mapsTo_univ _ _) hzD).symm
    _ = pullback (R ∘ ψ) (pullback (f^[d]) μ) z := hz.symm
    _ = pullback ((f^[d]) ∘ (R ∘ ψ)) μ z :=
      (pullback_comp D univ (R ∘ ψ) (f^[d]) μ hRψ (holomorphicOn_iterate hf hfmap d)
        (mapsTo_univ _ _) hzD).symm
    _ = pullback (R ∘ Complex.exp) μ z := pullback_eqOn_of_eqOn hψ.1 heq hzD
    _ = _ := pullback_comp D univ Complex.exp R μ he hR (mapsTo_univ _ _) hzD

private theorem locallyL1_limits_ae {l : Filter ℕ} [l.NeBot]
    {D : Set ℂ} (hD : IsOpen D) {a b : ℕ → ℂ → ℂ} {f g : ℂ → ℂ}
    (ha : LocallyL1ConvergesOn l (fun _ => D) D a f)
    (hb : LocallyL1ConvergesOn l (fun _ => D) D b g)
    (he : ∀ᶠ n in l, a n =ᵐ[planeArea.restrict D] b n) :
    f =ᵐ[planeArea.restrict D] g := by
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  obtain ⟨S, hSc, hSD⟩ := (isSigmaCompact_iff_sigmaCompactSpace (s := D)).mpr inferInstance
  rw [← hSD]
  apply (ae_restrict_iUnion_iff _ _).2
  intro n
  let K := S n
  have hKD : K ⊆ D := hSD ▸ subset_iUnion S n
  obtain ⟨hf, hai, hac⟩ := ha (hSc n) hKD
  obtain ⟨hg, _, hbc⟩ := hb (hSc n) hKD
  have hle : ∀ᶠ i in l, l1Dist K f g ≤ l1Dist K (a i) f + l1Dist K (b i) g := by
    filter_upwards [hai, he] with i hi hie
    have h := l1Dist_triangle hf hi.2 hg
    have hfg : l1Dist K f (a i) = l1Dist K (a i) f :=
      integral_congr_ae (Eventually.of_forall fun _ => norm_sub_rev _ _)
    have hab : l1Dist K (a i) g = l1Dist K (b i) g := integral_congr_ae
      ((ae_restrict_of_ae_restrict_of_subset hKD hie).mono fun z hz => congrArg (fun v => ‖v - g z‖) hz)
    rwa [hfg, hab] at h
  have ht : Tendsto (fun i => l1Dist K (a i) f + l1Dist K (b i) g) l (𝓝 0) := by
    change Tendsto (fun i => (∫ z in S n, ‖a i z - f z‖ ∂planeArea) +
      ∫ z in S n, ‖b i z - g z‖ ∂planeArea) l (𝓝 0)
    simpa only [zero_add] using hac.add hbc
  have hz : l1Dist K f g = 0 := le_antisymm (ge_of_tendsto ht hle) (l1Dist_nonneg _ _ _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => norm_nonneg (f z - g z))
    (hf.sub hg).norm).mp hz] with z h
  exact sub_eq_zero.mp (norm_eq_zero.mp h)

private theorem leftHalfPlane_domain : D12Complex.IsDomain leftHalfPlane :=
  ⟨⟨-1, by
    change (-(1 : ℂ)).re < 0
    norm_num⟩, isOpen_lt Complex.continuous_re continuous_const,
    (convex_halfSpace_re_lt 0).isPreconnected⟩

private theorem exp_phase_incompatible_with_injective {ψ : ℂ → ℂ} {ω : ℂ}
    (hψ : Specs.YeChenExp.Base.UnivalentOn leftHalfPlane ψ)
    (hψ' : ∀ z ∈ leftHalfPlane, deriv ψ z ≠ 0) (hω : ω ≠ 0)
    (heq : pullback ψ (fun _ => ω) =ᵐ[planeArea.restrict leftHalfPlane]
      pullback Complex.exp (fun _ => ω)) : False := by
  have hD := leftHalfPlane_domain
  have hd : DifferentiableOn ℂ ψ leftHalfPlane :=
    fun z hz => (hψ.1.2 z hz).differentiableWithinAt
  let q (z : ℂ) := deriv ψ z / Complex.exp z
  have hq : AnalyticOnNhd ℂ q leftHalfPlane :=
    (hd.analyticOnNhd hD.2.1).deriv.div
      analyticOnNhd_cexp (fun z _ => Complex.exp_ne_zero z)
  have hAE : (fun z => (q z).im) =ᵐ[planeArea.restrict leftHalfPlane] fun _ => 0 := by
    filter_upwards [heq, ae_restrict_mem hD.2.1.measurableSet] with z hz hzD
    change ω * (starRingEnd ℂ (deriv ψ z) / deriv ψ z) =
      ω * (starRingEnd ℂ (deriv Complex.exp z) / deriv Complex.exp z) at hz
    rw [Complex.deriv_exp] at hz
    have hs := mul_left_cancel₀ hω hz
    have hcross := (div_eq_div_iff (hψ' z hzD) (Complex.exp_ne_zero z)).mp hs
    apply Complex.conj_eq_iff_im.mp
    change starRingEnd ℂ (deriv ψ z / Complex.exp z) = _
    rw [map_div₀]
    exact (div_eq_div_iff ((map_ne_zero (starRingEnd ℂ)).mpr (Complex.exp_ne_zero z))
      (Complex.exp_ne_zero z)).mpr (hcross.trans (mul_comm _ _))
  have him : ∀ z ∈ leftHalfPlane, (q z).im = 0 :=
    Measure.eqOn_open_of_ae_eq hAE hD.2.1
      (Complex.continuous_im.comp_continuousOn hq.continuousOn) continuousOn_const
  obtain ⟨A, hA⟩ := hq.eq_const_of_im_eq_const him hD.2.1 ⟨hD.1, hD.2.2⟩
  have hg (z : ℂ) : HasDerivAt (fun z => A * Complex.exp z) (A * Complex.exp z) z :=
    (Complex.hasDerivAt_exp z).const_mul A
  obtain ⟨B, hB⟩ := hD.2.1.exists_eq_add_of_deriv_eq hD.2.2 hd
    (fun z _ => (hg z).differentiableAt.differentiableWithinAt)
    (fun z hz => ((div_eq_iff (Complex.exp_ne_zero z)).mp (hA z hz)).trans (hg z).deriv.symm)
  let z : ℂ := -1
  let w : ℂ := z + 2 * Real.pi * Complex.I
  have hz : z ∈ leftHalfPlane := by
    change z.re < 0
    norm_num [z]
  have hw : w ∈ leftHalfPlane := by
    change w.re < 0
    simpa [w, Complex.add_re, Complex.mul_re] using (show z.re < 0 from hz)
  have hzw : z ≠ w := by
    intro h
    have hi := congrArg Complex.im h
    simp [z, w, Complex.add_im, Complex.mul_im, Real.pi_ne_zero] at hi
  apply hzw
  apply hψ.2 hz hw
  have hp : Complex.exp w = Complex.exp z := Complex.exp_periodic z
  simp only [hB hz, hB hw, hp]

theorem no_constant_limit_conditional
    (hreturn : Specs.YeChenExp.M142.return_with_halfPlaneLift_type) :
    Specs.YeChenExp.MNoConstantLimit.no_constant_limit_type := by
  classical
  intro c μ Γ hreg hΓ s ω hs hs₀ hω hν
  obtain ⟨s₀, L, C, hs₀pos, hL, hC, K, hK, hKD, hret⟩ := hreturn c μ Γ hreg hΓ
  have hex (n : ℕ) : ∃ (r : ℝ) (d : ℕ) (ψ : ℂ → ℂ) (x : ℂ),
      s n < s₀ →
        L * s n ≤ r ∧ r ≤ C * s n ∧
        Specs.YeChenExp.Base.UnivalentOn leftHalfPlane ψ ∧
        EqOn (fun z => (Specs.YeChenExp.Exp.f c)^[d] ((r : ℂ) * ψ z))
          (fun z => (r : ℂ) * Complex.exp z) leftHalfPlane ∧
        x ∈ K ∧ ‖ψ x‖ ≤ C ∧ L ≤ ‖deriv ψ x‖ ∧ ‖deriv ψ x‖ ≤ C := by
    by_cases hn : s n < s₀
    · obtain ⟨p, d, _, _, _, hlow, hupp, _, _, _, _, _, _, ψ, x, hψ, _, he, hx, hv, hdl, hdu⟩ :=
        hret (s n) (hs n) hn
      exact ⟨_, d, ψ, x, fun _ => ⟨hlow, hupp, hψ, he, hx, hv, hdl, hdu⟩⟩
    · exact ⟨1, 0, id, 0, fun h => (hn h).elim⟩
  choose r d ψ x hdata using hex
  obtain ⟨U⟩ := freeUltrafilter_nonempty
  let l := freeFilter U
  let : l.NeBot := freeFilter_neBot U
  have hle : l ≤ (atTop : Filter ℕ) := U.2
  have hsmall : ∀ᶠ n in l, s n < s₀ := (hs₀.mono_left hle).eventually_lt_const hs₀pos
  have hgood := hsmall.mono fun n hn => hdata n hn
  have hr : ∀ᶠ n in l, 0 < r n :=
    hgood.mono fun n hn => (mul_pos hL (hs n)).trans_le hn.1
  obtain ⟨x₀, hx₀, hxlim⟩ := compact_ultrafilter_limit U hK
    (hgood.mono fun _ hn => hn.2.2.2.2.1)
  let B := Metric.closedBall (0 : ℂ) C
  let A := {a ∈ B | L ≤ ‖a‖}
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hAc : IsCompact A := hBc.inter_right (isClosed_le continuous_const continuous_norm)
  have hA₀ : (0 : ℂ) ∉ A := fun h => hL.not_ge (by simpa using h.2)
  obtain ⟨g, hg, _, _, hgconv⟩ := koebe_marked_ultralimit U (fun _ => leftHalfPlane)
    leftHalfPlane ψ x x₀ B A leftHalfPlane_domain (hKD hx₀) hxlim hBc hAc hA₀
    (hgood.mono fun n hn => by
      obtain ⟨_, _, hψ, _, _, hv, hdl, hdu⟩ := hn
      exact ⟨hψ, by simpa [B, Metric.mem_closedBall, dist_zero_right] using hv,
        ⟨by simpa [B, Metric.mem_closedBall, dist_zero_right] using hdu, hdl⟩⟩)
    (fun _ _ h => Eventually.of_forall fun _ => h)
  let a (n : ℕ) := r n / s n
  have ha : ∀ᶠ n in l, a n ∈ Icc L C := hgood.mono fun n hn =>
    ⟨(le_div_iff₀ (hs n)).mpr hn.1, (div_le_iff₀ (hs n)).mpr hn.2.1⟩
  obtain ⟨t, ht, hat⟩ := compact_ultrafilter_limit U isCompact_Icc ha
  have hνl : LocallyL1ConvergesOn l (fun _ => univ) univ
      (fun n z => μ ((s n : ℂ) * z)) (fun _ => ω) := by
    intro T hT hsub
    obtain ⟨hi, he, hc⟩ := hν hT hsub
    exact ⟨hi, he.filter_mono hle, hc.mono_left hle⟩
  let ν (n : ℕ) (z : ℂ) := μ ((r n : ℂ) * z)
  have hνr : LocallyL1ConvergesOn l (fun _ => univ) univ ν (fun _ => ω) := by
    have hp := dilation_converges_locallyL1 hat (hL.trans_le ht.1).ne'
      (hr.mono fun n hn => div_ne_zero hn.ne' (hs n).ne') _ ω hνl
    convert hp using 1
    funext n z
    dsimp [ν, a]
    push_cast
    rw [← mul_assoc, mul_div_cancel₀ (r n : ℂ) (Complex.ofReal_ne_zero.mpr (hs n).ne')]
  have hdg : ∀ z ∈ leftHalfPlane, deriv g z ≠ 0 :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      _ _ leftHalfPlane_domain hg.1 hg.2
  have hleft := pullback_locallyL1_of_conformal l _ _ _ _ ψ g ν (fun _ => ω)
    hgconv hdg isOpen_univ (mapsTo_univ _ _) hνr
  have hexp : D12Complex.HolomorphicOn leftHalfPlane Complex.exp :=
    ⟨leftHalfPlane_domain.2.1, fun z _ => (Complex.hasDerivAt_exp z).differentiableAt⟩
  have hexpc : HolomorphicConvergesOn l (fun _ => leftHalfPlane) leftHalfPlane
      (fun _ => Complex.exp) Complex.exp :=
    ⟨hexp, Eventually.of_forall fun _ => hexp, fun _ _ hsub =>
      ⟨Eventually.of_forall fun _ => hsub, by intro u hu; exact Eventually.of_forall fun _ z _ => refl_mem_uniformity hu⟩⟩
  have hright := pullback_locallyL1_of_conformal l _ _ _ _ (fun _ => Complex.exp)
    Complex.exp ν (fun _ => ω) hexpc
    (fun z _ => by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero z)
    isOpen_univ (mapsTo_univ _ _) hνr
  have hsame : ∀ᶠ n in l, pullback (ψ n) (ν n) =ᵐ[planeArea.restrict leftHalfPlane]
      pullback Complex.exp (ν n) := by
    filter_upwards [hgood, hr] with n hn hrn
    obtain ⟨_, _, hu, he, _⟩ := hn
    exact pullback_iterate_lift_ae hreg.1.1 hreg.1.2.2.2.2 hu.1
      (D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
        _ _ leftHalfPlane_domain hu.1 hu.2) hrn.ne' (d n) he
  exact exp_phase_incompatible_with_injective hg hdg
    (norm_ne_zero_iff.mp (hω ▸ one_ne_zero))
    (locallyL1_limits_ae leftHalfPlane_domain.2.1 hleft hright hsame)

end YeChenExp

theorem _root_.«YeChenExp».«no_constant_limit» : _root_.«Specs».«YeChenExp».«MNoConstantLimit».«no_constant_limit_type» :=
  @_root_.«YeChenExp».«no_constant_limit_conditional» (@_root_.«YeChenExp».«return_with_halfPlaneLift»)
