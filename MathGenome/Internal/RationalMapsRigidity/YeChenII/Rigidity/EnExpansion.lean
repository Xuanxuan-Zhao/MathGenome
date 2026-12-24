import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.EnExpansion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClOpen
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClExpandDomain
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClExpandRate
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Function Filter
open scoped Topology
open D12Complex (sphereCoordinate)
open D12Complex.Mobius
open GermSpec LiftSpec
open private holomorphic_restrict homeChart homeChart_equiv
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private coordinate_pair inverse_pair_cover cover_norm_pos derivativeNorm_nonneg id_norm
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private bounded_plane_hyperbolic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClExpandRate

/-- In a fixed target chart near each point, the spherical derivative is a
continuous weight times the norm of an analytic derivative. -/
private theorem plane_sphere_derivative_continuous {q : ℂ → S}
    (hq : Holomorphic (M := .plane) (N := .sphere) univ q) :
    Continuous (derivativeNorm (M := .plane) (N := .sphere) q) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let c := chosenChart .sphere (q z)
  have hz : q z ∈ (chart c).source := Germs.chart_valid .sphere (q z)
  have ho : IsOpen (chart c).source := by
    rw [← homeChart_equiv]
    exact (homeChart c).open_source
  have ⟨hcont, hgerm⟩ := ((Germs.holomorphic_iff (M := .plane) (N := .sphere) univ q).mp hq).2 z (mem_univ _)
  obtain ⟨D, hzD, hD⟩ := hgerm () c (mem_univ _) hz
  let g := coordinateMap (M := .plane) (N := .sphere) () c q
  have hdiff : DifferentiableOn ℂ g D := fun w hw => (hD.2 w hw).differentiableWithinAt
  have hg : AnalyticAt ℂ g z :=
    hdiff.analyticAt (hD.1.mem_nhds hzD)
  have heq : derivativeNorm (M := .plane) (N := .sphere) q =ᶠ[𝓝 z]
      fun w => ‖deriv g w‖ * sphericalDensity (g w) := by
    filter_upwards [hcont (ho.mem_nhds hz)] with w hw
    simpa [g, coordinateMap, chart, density] using
      Germs.derivative_norm_in_charts (M := .plane) (N := .sphere) () c hq
        (x := w) (mem_univ _) (mem_univ _) hw
  have hden : Continuous fun w : ℂ => sphericalDensity w := by
    change Continuous fun w : ℂ => (1 + ‖w‖ ^ 2)⁻¹
    have hpos (w : ℂ) : (1 + ‖w‖ ^ 2 : ℝ) ≠ 0 := by positivity
    exact (continuous_const.add (continuous_norm.pow 2)).inv₀ hpos
  exact ((hg.deriv.continuousAt.norm).mul
    (hden.continuousAt.comp hg.continuousAt)).congr heq.symm

private theorem expansion_from_trapping_domain {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (hf : Hyperbolic f) :
    ∃ C Λ : ℝ, 0 < C ∧ 1 < Λ ∧
      ∀ (n : ℕ) (z : S), z ∈ juliaSet f →
        C * Λ ^ n ≤ sphereSphericalDeriv (ratIterate f n) z := by
  obtain ⟨W, M, hW, hM, ⟨pole, hpW, hpole⟩, _, _, _, hV, hU, hJU, hcU, hUV, hcover⟩ :=
    hyperbolic_expansion_domain hd f hf
  let V : Set S := (closure W)ᶜ
  let U : Set S := f.val ⁻¹' V
  let J := juliaSet f
  have hsub : U ⊆ V := subset_closure.trans hUV
  let m := mobiusMap M
  let k := mobiusMap (inverseCoefficients M)
  have hm : Holomorphic (M := .sphere) (N := .sphere) univ m := mobiusMap_holomorphic M hM
  have hk : Holomorphic (M := .sphere) (N := .sphere) univ k :=
    mobiusMap_holomorphic _ (regular_inverseCoefficients M hM)
  have hl : LeftInverse k m := (mobiusMap_inverse M hM).1
  have hr : RightInverse k m := (mobiusMap_inverse M hM).2
  have hmPole : m pole = sphereInfty := hpole
  let B : Set S := {sphereInfty}ᶜ
  have hB : IsOpen B := isClosed_singleton.isOpen_compl
  obtain ⟨hchart, hfinite, _, _, _, _⟩ := coordinate_pair .finite hB (subset_rfl)
  have hfin : Holomorphic (M := .plane) (N := .sphere) univ sphereFinite := by
    have he : sphereCoordinate .finite '' B = univ := by
      apply eq_univ_of_forall
      intro z
      exact ⟨sphereFinite z, OnePoint.coe_ne_infty z, rfl⟩
    rwa [he] at hfinite
  let q := k ∘ sphereFinite
  let p := finiteChart ∘ m
  have hq : Holomorphic (M := .plane) (N := .sphere) univ q :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hfin hk (mapsTo_univ _ _)
  have hqcont : Continuous q := continuous_iff_continuousAt.mpr fun z =>
    ((Germs.holomorphic_iff (M := .plane) (N := .sphere) univ q).mp hq).2 z (mem_univ _) |>.1
  have havoid : MapsTo m (closure V) B := by
    intro x hx hxinf
    change m x = sphereInfty at hxinf
    have hxne : x ≠ pole := fun he => by
      subst x
      have hcl : closure V ⊆ Wᶜ :=
        closure_minimal (compl_subset_compl.mpr subset_closure) hW.isClosed_compl
      exact hcl hx hpW
    exact hxne (hl.injective (hxinf.trans hmPole.symm))
  have hp : Holomorphic (M := .sphere) (N := .plane) V p :=
    Germs.holomorphic_comp (M := .sphere) (N := .sphere) (P := .plane)
      (holomorphic_restrict hm hV (subset_univ _)) hchart
      (havoid.mono_left subset_closure)
  have hqp (x : S) (hx : x ∈ closure V) : q (p x) = x := by
    change k ((sphereCoordinate .finite).symm (sphereCoordinate .finite (m x))) = x
    rw [(sphereCoordinate .finite).left_inv (havoid hx)]
    exact hl x
  have hpq (z : ℂ) : p (q z) = z := by
    change finiteChart (m (k (sphereFinite z))) = z
    rw [hr (sphereFinite z)]
    rfl
  have hcompactCoord {A : Set S} (hA : IsCompact A) (hAV : A ⊆ closure V) :
      IsCompact (q ⁻¹' A) := by
    have hmcont : Continuous m := continuous_iff_continuousAt.mpr fun x =>
      (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ m).mp hm).2 x (mem_univ _)).1
    have hchartcont : ContinuousOn (sphereCoordinate .finite) B :=
      D12Complex.continuousOn_finiteCoordinate
    have hpcont : ContinuousOn p (closure V) := hchartcont.comp hmcont.continuousOn havoid
    have he : q ⁻¹' A = p '' A := by
      ext z
      constructor
      · intro hz
        exact ⟨q z, hz, hpq z⟩
      · rintro ⟨x, hx, rfl⟩
        change q (p x) ∈ A
        rwa [hqp x (hAV hx)]
    rw [he]
    exact hA.image_of_continuousOn (hpcont.mono hAV)
  let V₀ := q ⁻¹' V
  let U₀ := q ⁻¹' U
  let K := q ⁻¹' J
  have hV₀ : IsOpen V₀ := hV.preimage hqcont
  have hU₀ : IsOpen U₀ := hU.preimage hqcont
  have hb : Bornology.IsBounded V₀ :=
    (hcompactCoord isClosed_closure.isCompact subset_rfl).isBounded.subset
      (preimage_mono subset_closure)
  have hcl₀ : closure U₀ ⊆ q ⁻¹' closure U := hqcont.closure_preimage_subset U
  have hc₀ : IsCompact (closure U₀) :=
    (hcompactCoord hcU (hUV.trans subset_closure)).of_isClosed_subset isClosed_closure hcl₀
  have hUV₀ : closure U₀ ⊆ V₀ := hcl₀.trans (preimage_mono hUV)
  have hKV : K ⊆ V₀ := preimage_mono (hJU.trans hsub)
  have hK : IsCompact K :=
    hcompactCoord (juliaSet_closed f).isCompact (hJU.trans (hsub.trans subset_closure))
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := juliaSet_nonempty f hd
    exact ⟨p x, show q (p x) ∈ J by rwa [hqp x (subset_closure (hsub (hJU hx)))]⟩
  have homit : LoopSeparationSpec.OmitsThree V := by
    obtain ⟨R, hR, hball⟩ := hb.subset_ball_lt 0 (0 : ℂ)
    have hout (z : ℂ) (hz : R ≤ ‖z‖) : q z ∉ V := by
      intro hzV
      have hz₀ : z ∈ V₀ := hzV
      have hlt : ‖z‖ < R := by
        simpa [Metric.mem_ball, dist_zero_right] using hball hz₀
      exact hz.not_gt hlt
    have hplus : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    have hminus : ‖-(R : ℂ)‖ = R := by rw [norm_neg, hplus]
    have hnePole (z : ℂ) : q z ≠ pole := by
      intro he
      have h := congrArg m he
      change m (k (sphereFinite z)) = m pole at h
      rw [hr, hmPole] at h
      exact OnePoint.coe_ne_infty z h
    refine ⟨q (R : ℂ), hout _ hplus.ge, q (-(R : ℂ)), hout _ hminus.ge,
        pole, fun h => h (subset_closure hpW), ?_, hnePole _, hnePole _⟩
    intro he
    have h := congrArg (Complex.re ∘ p) he
    simp only [comp_apply, hpq, Complex.ofReal_re, Complex.neg_re] at h
    linarith
  have hVhyp := isHyperbolic_of_omitsThree V hV homit
  have hUhyp : CoverdefsSpec.IsHyperbolic U := by
    obtain ⟨a, ha, b, hbom, c, hc, hab, hac, hbc⟩ := homit
    exact isHyperbolic_of_omitsThree U hU
      ⟨a, fun h => ha (hsub h), b, fun h => hbom (hsub h), c, fun h => hc (hsub h), hab, hac, hbc⟩
  have hcoordCover {A : Set S} (ho : IsOpen A) (hAV : A ⊆ V) :
      HolomorphicCover (E := .plane) (B := .sphere) (q ⁻¹' A) A q :=
    inverse_pair_cover (M := .plane) (N := .sphere) (holomorphic_restrict hq (ho.preimage hqcont) (subset_univ _))
      (holomorphic_restrict hp ho hAV) (fun _ hx => hx)
      (fun x hx => show q (p x) ∈ A by rwa [hqp x (subset_closure (hAV hx))])
      (fun z _ => hpq z) (fun x hx => hqp x (subset_closure (hAV hx)))
  have hUVsub : U₀ ⊆ V₀ := preimage_mono hsub
  -- Pullback by the inverse coordinate scales both covering radii by the same factor.
  have hUr (z : ℂ) (hz : z ∈ U₀) :
      planeSphericalDeriv q z * planeCoveringRadius U₀ z = coveringRadius U (q z) :=
    coveringRadius_comp_eq (M := .plane) (N := .sphere)
      (bounded_plane_hyperbolic hU₀ (hb.subset hUVsub)) hUhyp (hcoordCover hU hsub) z hz
  have hVr (z : ℂ) (hz : z ∈ V₀) :
      planeSphericalDeriv q z * planeCoveringRadius V₀ z = coveringRadius V (q z) :=
    coveringRadius_comp_eq (M := .plane) (N := .sphere)
      (bounded_plane_hyperbolic hV₀ hb) hVhyp (hcoordCover hV subset_rfl) z hz
  obtain ⟨η, hη, hgain⟩ := planeRadius_gain hU₀ hV₀ hb hc₀ hUV₀
  let Λ := 1 + η
  have hΛ : 1 < Λ := by dsimp [Λ]; linarith
  let r := coveringRadius V
  have hstep (x : S) (hx : x ∈ J) :
      Λ * r (f.val x) ≤ sphereSphericalDeriv f.val x * r x := by
    have hxU := hJU hx
    have hxV := hsub hxU
    have hzU : p x ∈ U₀ := by change q (p x) ∈ U; rwa [hqp x (subset_closure hxV)]
    have hrad : Λ * coveringRadius U x ≤ r x := by
      have he := hqp x (subset_closure hxV)
      dsimp [r]
      rw [← he, ← hUr _ hzU, ← hVr _ (hUVsub hzU), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hgain _ hzU)
        (derivativeNorm_nonneg (M := .plane) (N := .sphere) q _)
    have hcov := coveringRadius_comp_eq (M := .sphere) (N := .sphere) hUhyp hVhyp hcover x hxU
    change sphereSphericalDeriv f.val x * coveringRadius U x = r (f.val x) at hcov
    rw [← hcov, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hrad (derivativeNorm_nonneg (M := .sphere) (N := .sphere) _ _)
  obtain ⟨a, b, ha, hb', hrplane⟩ := planeRadius_bounds hV₀ hb hK hKV
  have hdcont := (plane_sphere_derivative_continuous hq).continuousOn (s := K)
  obtain ⟨lo, hlo, hmin⟩ := hK.exists_isMinOn hKne hdcont
  obtain ⟨hi, hhi, hmax⟩ := hK.exists_isMaxOn hKne hdcont
  let A := planeSphericalDeriv q lo * a
  let D := planeSphericalDeriv q hi * b
  have hpos (z : ℂ) (hz : z ∈ K) : 0 < planeSphericalDeriv q z :=
    cover_norm_pos (hcoordCover hV subset_rfl) (hKV hz)
  have hA : 0 < A := mul_pos (hpos lo hlo) ha
  have hD : 0 < D := mul_pos (hpos hi hhi) hb'
  have hrbounds (x : S) (hx : x ∈ J) : A ≤ r x ∧ r x ≤ D := by
    have he := hqp x (subset_closure (hsub (hJU hx)))
    have hz : p x ∈ K := by change q (p x) ∈ J; rwa [he]
    have ⟨hlo', hhi'⟩ := hrplane _ hz
    have hlow : planeSphericalDeriv q lo ≤ planeSphericalDeriv q (p x) := isMinOn_iff.mp hmin _ hz
    have hupp : planeSphericalDeriv q (p x) ≤ planeSphericalDeriv q hi := isMaxOn_iff.mp hmax _ hz
    change A ≤ coveringRadius V x ∧ coveringRadius V x ≤ D
    rw [← he, ← hVr _ (hKV hz)]
    exact ⟨mul_le_mul hlow hlo' ha.le (hpos _ hz).le,
      mul_le_mul hupp hhi' (ha.le.trans hlo') (hpos hi hhi).le⟩
  have hinv : MapsTo f.val J J := by
    intro x hx
    change x ∈ f.val ⁻¹' DynSpec.juliaSet f
    rwa [juliaSet_preimage f]
  have hhol (n : ℕ) : Holomorphic (M := .sphere) (N := .sphere) univ (ratIterate f n) := by
    obtain ⟨g, hg⟩ := rat_iterate f n
    change SphereHolomorphicOn univ (RatdefsSpec.ratIterate f n)
    rw [← hg]
    exact rat_holomorphic g
  have hnneg (n : ℕ) (x : S) : 0 ≤ sphereSphericalDeriv (ratIterate f n) x :=
    derivativeNorm_nonneg (M := .sphere) (N := .sphere) _ _
  -- The intermediate radius cancels when the one-step inequalities are composed.
  have htel (n : ℕ) (x : S) (hx : x ∈ J) :
      Λ ^ n * r (ratIterate f n x) ≤ sphereSphericalDeriv (ratIterate f n) x * r x := by
    induction n generalizing x with
    | zero =>
      have hid : sphereSphericalDeriv id x = 1 :=
        id_norm (M := .sphere) (hhol 0) (mem_univ _) (fun _ _ => rfl)
      change Λ ^ 0 * r x ≤ sphereSphericalDeriv id x * r x
      simp [hid]
    | succ n ih =>
      have hchain : sphereSphericalDeriv (ratIterate f n.succ) x =
          sphereSphericalDeriv (ratIterate f n) (f.val x) * sphereSphericalDeriv f.val x :=
        Germs.derivative_norm_comp (M := .sphere) (N := .sphere) (P := .sphere)
          (rat_holomorphic f) (hhol n) (mapsTo_univ _ _) (mem_univ _)
      change Λ ^ n.succ * r (ratIterate f n (f.val x)) ≤ _
      rw [hchain, pow_succ, mul_comm (Λ ^ n) Λ, mul_assoc]
      calc
        _ ≤ Λ * (sphereSphericalDeriv (ratIterate f n) (f.val x) * r (f.val x)) :=
          mul_le_mul_of_nonneg_left (ih _ (hinv hx)) (zero_lt_one.trans hΛ).le
        _ = sphereSphericalDeriv (ratIterate f n) (f.val x) * (Λ * r (f.val x)) := by ring
        _ ≤ sphereSphericalDeriv (ratIterate f n) (f.val x) *
              (sphereSphericalDeriv f.val x * r x) :=
          mul_le_mul_of_nonneg_left (hstep x hx) (hnneg n _)
        _ = _ := (mul_assoc _ _ _).symm
  refine ⟨A / D, Λ, div_pos hA hD, hΛ, fun n x hx => ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hD, mul_comm A]
  exact ((mul_le_mul_of_nonneg_left (hrbounds _ (hinv.iterate n hx)).1
    (pow_nonneg (zero_lt_one.trans hΛ).le n)).trans (htel n x hx)).trans
      (mul_le_mul_of_nonneg_left (hrbounds x hx).2 (hnneg n x))

theorem hyperbolic_open_and_expanding : EnExpansionSpec.hyperbolic_open_and_expanding_type := by
  intro d hd
  exact ⟨hyperbolic_isOpen d hd, expansion_from_trapping_domain hd⟩

end YeChenII
