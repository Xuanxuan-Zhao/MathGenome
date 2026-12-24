import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ExpConjugacy
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HolomorphicParameter
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ConformalConjugate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Julia
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Filter MeasureTheory Metric D12Complex
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.ExpConjugacy
open Specs.YeChenExp.Resolvent (coefficientNorm)

open private coefficientNorm_le_bound from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HolomorphicParameter
open private mark_nonzero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Beltrami

private theorem exp_conformal {c : ℂ} (hc : c ≠ 0) :
    ConformalOn univ (f c) := by
  simpa using iterate_conformal hc 1

private theorem field_bound {c : ℂ} {μ : ℂ → ℂ}
    (h : InvariantLineFieldOn (f c) (J c) μ) : BeltramiBound μ 1 := by
  obtain ⟨_, E, _, _, _, hE⟩ := h.1
  classical
  filter_upwards [hE] with z hz
  change ‖μ z‖ = E.indicator (fun _ => (1 : ℝ)) z at hz
  rw [hz]
  by_cases hzE : z ∈ E <;> simp [hzE]

private theorem scale_invariant {g μ : ℂ → ℂ} (h : InvariantCoefficient g μ) (t : ℂ) :
    InvariantCoefficient g (fun z => t * μ z) := by
  change pullback g μ =ᵐ[planeArea] μ at h
  filter_upwards [h] with z hz
  change (t * μ (g z)) * (starRingEnd ℂ (deriv g z) / deriv g z) = t * μ z
  rw [mul_assoc]
  exact congrArg (t * ·) hz

theorem invariant_line_field_coefficient : invariant_line_field_coefficient_type := by
  intro c μ hc h
  classical
  let ν : ℂ → ℂ := fun z => if ‖μ z‖ ≤ 1 then μ z else 0
  have hν : ν =ᵐ[planeArea] μ := (field_bound h).mono fun z hz => ite_eq_left hz
  have hm : IsMeasurableBeltrami ν := h.1.1.congr hν.symm
  have hbound (z : ℂ) : ‖ν z‖ ≤ 1 := by
    by_cases hz : ‖μ z‖ ≤ 1 <;> simp [ν, hz]
  have hpre : ∀ᵐ z ∂planeArea, ν (f c z) = μ (f c z) := by
    have hn (x : ℂ) (_ : x ∈ univ) : ∃ y ∈ connectedComponentIn (univ : Set ℂ) x,
        f c y ≠ f c x := by
      by_contra! hbad
      simp only [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ,
        mem_univ, forall_true_left] at hbad
      have hd : deriv (f c) x = 0 := by
        rw [show f c = fun _ => f c x from funext hbad, deriv_const]
      exact (exp_conformal hc).2 x trivial hd
    have hz := preimage_null univ (f c) (exp_conformal hc).1 hn
      {z | ¬ν z = μ z} (ae_iff.mp hν)
    rw [univ_inter] at hz
    exact ae_iff.mpr hz
  have hi : InvariantCoefficient (f c) ν := by
    have hμ : pullback (f c) μ =ᵐ[planeArea] μ := h.2
    filter_upwards [hpre, hν, hμ] with z hp he hi
    change ν (f c z) * _ = ν z
    rw [hp, he]
    exact hi
  refine ⟨ν, hν, hm, hbound, fun t => ⟨aemeasurable_const.mul hm, ?_, scale_invariant hi t⟩⟩
  exact Eventually.of_forall fun z => by
    simpa only [norm_mul, mul_one] using mul_le_mul_of_nonneg_left (hbound z) (norm_nonneg t)

private theorem finite_reconstruct {p : Sphere} (hp : p ≠ sphereInfty) :
    sphereFinite (finiteCoordinate p) = p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
  rfl

private def finitePlane : ℂ ≃ₜ {p : Sphere // p ≠ sphereInfty} where
  toFun z := ⟨sphereFinite z, OnePoint.coe_ne_infty z⟩
  invFun p := finiteCoordinate p
  left_inv := finiteCoordinate_sphereFinite
  right_inv p := Subtype.ext (finite_reconstruct p.2)
  continuous_toFun := continuous_sphereFinite.subtype_mk _
  continuous_invFun := continuousOn_finiteCoordinate.domRestrict

private def finiteHomeomorph (H : Sphere ≃ₜ Sphere) (h : H sphereInfty = sphereInfty) :
    ℂ ≃ₜ ℂ :=
  finitePlane.trans ((H.subtype (p := fun z => z ≠ sphereInfty)
    (q := fun z => z ≠ sphereInfty) (fun _ =>
      ⟨fun hp he => hp (H.injective (he.trans h.symm)),
        fun hp he => hp ((congrArg H he).trans h)⟩)).trans finitePlane.symm)

private theorem conjugate_cover {c : ℂ} (hc : c ≠ 0) (L : ℂ ≃ₜ ℂ) (h0 : L 0 = 0)
    {g : ℂ → ℂ} (hg : g = fun z => L (f c (L.symm z)))
    (hhol : HolomorphicOn univ g) : PlaneHolomorphicCover univ ({0}ᶜ : Set ℂ) g := by
  let V : Set ℂ := {0}ᶜ
  have hV : IsOpen V := isClosed_singleton.isOpen_compl
  let L₀ : V ≃ₜ V := L.subtype (fun z => by
    change z ≠ 0 ↔ L z ≠ 0
    exact ⟨fun hp he => hp (L.injective (he.trans h0.symm)), fun hp he => hp ((congrArg L he).trans h0)⟩)
  let L₁ : (univ : Set ℂ) ≃ₜ (univ : Set ℂ) :=
    L.subtype (fun _ => iff_of_true trivial trivial)
  obtain ⟨mf, hsur, hcover⟩ := (f_universal_cover hc).1.2.2.1
  have mg : MapsTo g univ V := fun z _ => by
    rw [hg]
    change L (f c (L.symm z)) ≠ 0
    exact fun h => f_ne_zero hc _ (L.injective (h.trans h0.symm))
  have he : mg.restrict g univ V = L₀ ∘ mf.restrict (f c) univ V ∘ L₁.symm := by
    funext z
    apply Subtype.ext
    exact congrFun hg z
  have hcg : IsCoveringMap (mg.restrict g univ V) := by
    rw [he]
    exact (hcover.comp_homeomorph L₁.symm).homeomorph_comp L₀
  have hlocal : IsLocallyInjective g := by
    have hl := (hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
      (hcg.comp_homeomorph (Homeomorph.Set.univ ℂ).symm).isLocalHomeomorph).isLocallyInjective
    exact hl
  refine Cover.plane_cover_of_noncritical hV ⟨hhol, ?_⟩ mg ?_ hcg
  · intro z _
    obtain ⟨U, hU, hz, hi⟩ := hlocal z
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU z hz
    exact D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      _ _ ⟨⟨z, mem_ball_self hr⟩, isOpen_ball, (convex_ball z r).isPreconnected⟩
      ⟨isOpen_ball, fun w _ => hhol.2 w trivial⟩ (hi.mono hb) z (mem_ball_self hr)
  · rw [he]
    exact L₀.surjective.comp (hsur.comp L₁.symm.surjective)

private theorem cover_exponential {g : ℂ → ℂ}
    (hg : PlaneHolomorphicCover univ ({0}ᶜ : Set ℂ) g) (hc : g 0 ≠ 0) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ z, g z = f (g 0) (d * z) := by
  have hsc : IsSimplyConnected (univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨E, K, hE, _, _, _, hE0, _, hKE, _, hcomp, _, _⟩ :=
    Cover.pointed_cover_equivalence Cover.plane_atlas Cover.plane_atlas Cover.plane_atlas
      hsc hsc hg (f_universal_cover hc).1 (mem_univ 0) (mem_univ 0)
      (show g 0 = f (g 0) 0 by simp [f])
  obtain ⟨b, d, hd, he⟩ := entire_univalent_affine E
    ⟨(Cover.plane_holomorphic_iff _ _).mp hE, fun x hx y hy hxy => by
      rw [← hKE hx, ← hKE hy, hxy]⟩
  have hb : b = 0 := by simpa [hE0] using (he 0).symm
  refine ⟨d, hd, fun z => ?_⟩
  simpa [Function.comp_apply, he z, hb] using (hcomp (mem_univ z)).symm

/-- The two normalized periods give integer deck translations in both directions. -/
private theorem normalized_slope {c d A : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (hA : A ≠ 0)
    (L : ℂ ≃ₜ ℂ) (h0 : L 0 = 0) (ha : L normalizationMark = normalizationMark)
    (h : ∀ z, L (f c z) = f d (A * L z)) : A = 1 ∨ A = -1 := by
  let a := normalizationMark
  have ha0 : a ≠ 0 := mark_nonzero
  have hmark : (2 * (Real.pi : ℂ) * Complex.I) = a := by
    change 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I
    push_cast
    rfl
  have hperiod : Periodic (f c) a := fun z =>
    (f_eq_iff hc _ _).mpr ⟨1, by simp [hmark]⟩
  have hfiber : f d (A * a) = f d 0 := by
    have haL : L a = a := ha
    simpa only [haL, h0, mul_zero] using
      (h a).symm.trans ((congrArg L hperiod.eq).trans (h 0))
  obtain ⟨k, hk⟩ := (f_eq_iff hd _ _).mp hfiber
  have hk' : A = (k : ℂ) := by
    apply mul_right_cancel₀ ha0
    simpa [hmark] using hk
  let p := a / A
  have hshift (z : ℂ) : f d (A * (z + p)) = f d (A * z) :=
    (f_eq_iff hd _ _).mpr ⟨1, by simp [p, hmark, mul_add, mul_div_cancel₀, hA]⟩
  let T : ℂ ≃ₜ ℂ := (L.trans (Homeomorph.addRight p)).trans L.symm
  have hdeck (z : ℂ) : f c (T z) = f c z := by
    apply L.injective
    rw [h, h]
    change f d (A * L (L.symm (L z + p))) = f d (A * L z)
    rw [L.apply_symm_apply]
    exact hshift (L z)
  obtain ⟨m, hm⟩ := (f_deck hc T).mp hdeck
  have hinc (z : ℂ) : L.symm (z + p) = L.symm z + (m : ℂ) * a := by
    simpa [T, hmark] using hm (L.symm z)
  have hpA : p * A = a := div_mul_cancel₀ a hA
  -- Removing the linear increment makes the inverse map periodic.
  have hper : Periodic (fun z => L.symm z - z * A * (m : ℂ)) p := by
    intro z
    dsimp
    rw [hinc, add_mul, hpA]
    ring
  have hka : (k : ℂ) * p = a := by rw [← hk', mul_comm]; exact hpA
  have hdiv := hper.int_mul_eq k
  have h0' : L.symm 0 = 0 := L.symm_apply_eq.mpr h0.symm
  have ha' : L.symm a = a := L.symm_apply_eq.mpr ha.symm
  simp only [hka, h0', ha', zero_mul, sub_zero] at hdiv
  have hkm : ((k * m : ℤ) : ℂ) = 1 := by
    apply mul_right_cancel₀ ha0
    push_cast
    rw [← hk']
    linear_combination -hdiv
  have hz : k * m = 1 := by exact_mod_cast hkm
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hz with ⟨hk1, _⟩ | ⟨hk1, _⟩
  · left
    simp [hk', hk1]
  · right
    simp [hk', hk1]


private theorem moving_evaluation {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    {g : ℂ → ℂ} {x : ι → ℂ} {y : ℂ}
    (h : TendstoLocallyUniformly F g l) (hx : Tendsto x l (𝓝 y))
    (hg : ContinuousAt g y) : Tendsto (fun i => F i (x i)) l (𝓝 (g y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨U, hU, hclose⟩ := h _ (Metric.dist_mem_uniformity (half_pos hε)) y
  filter_upwards [hclose, hx.eventually hU,
    (Metric.tendsto_nhds.mp (hg.tendsto.comp hx)) (ε / 2) (half_pos hε)] with i hi hui hgi
  have hd : dist (g (x i)) (F i (x i)) < ε / 2 := hi (x i) hui
  have htri := dist_triangle (F i (x i)) (g (x i)) (g y)
  rw [dist_comm (F i (x i)) (g (x i))] at htri
  change dist (g (x i)) (g y) < ε / 2 at hgi
  linarith

theorem exp_normalized_conjugacy : exp_normalized_conjugacy_type := by
  intro c μ hc hμ
  let D := ball (0 : ℂ) 1
  let P := {t : ℂ | ‖t‖ * coefficientNorm μ < 1}
  have hbd := field_bound hμ
  have hsub : D ⊆ P := by
    intro t ht
    have hnorm := coefficientNorm_le_bound hμ.1.1 (by norm_num : (0 : ℝ) ≤ 1) hbd
    exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg t)).trans_lt
      (by simpa using (mem_ball_zero_iff.mp ht : ‖t‖ < 1))
  obtain ⟨H, hH0, hsol, hhol, hlim⟩ := holomorphic_parameter μ hμ.1.1 ⟨1, hbd⟩
  let L := fun (t z : ℂ) => finiteCoordinate (H t (sphereFinite z))
  let M := fun (t z : ℂ) => finiteCoordinate ((H t).symm (sphereFinite z))
  let G := fun (t z : ℂ) => L t (f c (M t z))
  have hzero (z : ℂ) : L 0 z = z := by simp [L, hH0]
  have hzero' (z : ℂ) : M 0 z = z := by simp [M, hH0]
  have hD0 : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one
  have hdata (t : ℂ) (ht : t ∈ D) :
      L t c ≠ 0 ∧ PlaneHolomorphicCover univ ({0}ᶜ : Set ℂ) (G t) ∧
        ∃ A : ℂ, (A = 1 ∨ A = -1) ∧ ∀ z, G t z = f (L t c) (A * z) := by
    have hs := hsol t (hsub ht)
    let B := finiteHomeomorph (H t) hs.2.1
    have hb (z : ℂ) : B z = L t z := rfl
    have hb' (z : ℂ) : B.symm z = M t z := rfl
    have hb0 : B 0 = 0 := by rw [hb]; exact (congrArg finiteCoordinate hs.2.2.1)
    have hba : B normalizationMark = normalizationMark := by
      rw [hb]
      exact congrArg finiteCoordinate hs.2.2.2.1
    have hBc : B c ≠ 0 := fun he => hc (B.injective (he.trans hb0.symm))
    have him : chartMap (H t) .finite .finite '' (univ : Set ℂ) = univ := by
      change B '' (univ : Set ℂ) = univ
      exact image_univ.trans B.surjective.range_eq
    have hbnd : BeltramiBound (fun z => t * μ z) ‖t‖ := by
      filter_upwards [hbd] with z hz
      simpa only [mul_one, norm_mul] using mul_le_mul_of_nonneg_left hz (norm_nonneg t)
    have hinv := scale_invariant hμ.2 t
    have hG : HolomorphicOn univ (G t) := by
      have hg := conformal_conjugate (fun z => t * μ z) ‖t‖ (H t) univ (f c)
        (aemeasurable_const.mul hμ.1.1) hbnd (mem_ball_zero_iff.mp ht) hs (exp_conformal hc)
        (by rw [Measure.restrict_univ]; exact hinv)
      rw [him] at hg
      exact hg
    have hcov := conjugate_cover hc B hb0 (g := G t) rfl hG
    have hg0 : G t 0 = L t c := by
      have hM0 : M t 0 = 0 := B.symm_apply_eq.mpr hb0.symm
      simp [G, hM0, f]
    obtain ⟨A, hA, hformula⟩ := cover_exponential hcov (hg0 ▸ hBc)
    rw [hg0] at hformula
    have heq (z : ℂ) : B (f c z) = f (L t c) (A * B z) := by
      have := hformula (B z)
      change B (f c (B.symm (B z))) = _ at this
      simpa only [B.symm_apply_apply] using this
    exact ⟨hBc, hcov, A, normalized_slope hc hBc hA B hb0 hba heq, hformula⟩
  have hGcont (z : ℂ) : ContinuousOn (fun t => G t z) D := by
    intro t ht
    have hs := hsol t (hsub ht)
    let B := finiteHomeomorph (H t) hs.2.1
    have hf : Continuous (f c) := continuous_const.mul Complex.continuous_exp
    have hlim' := hlim t (hsub ht)
    have hm := moving_evaluation (F := M) hlim'.2.2
      (tendsto_const_nhds (x := z)) (B.symm.continuous.continuousAt (x := z))
    have hm' := hf.continuousAt.tendsto.comp hm
    have hG' := moving_evaluation (F := L) hlim'.2.1 hm' B.continuous.continuousAt
    exact hG'.mono_left (nhdsWithin_mono _ hsub)
  -- This ratio distinguishes the two slopes using only point evaluations.
  let R := fun t : ℂ => G t 1 / L t c
  have hR : ContinuousOn R D :=
    (hGcont 1).div ((hhol c).continuousOn.mono hsub) (fun t ht => (hdata t ht).1)
  have hRmaps : MapsTo R D ({Complex.exp 1, Complex.exp (-1)} : Set ℂ) := by
    intro t ht
    obtain ⟨hn, _, A, hs, hA⟩ := hdata t ht
    have he : R t = Complex.exp A := by simp [R, hA, f, hn]
    rcases hs with rfl | rfl <;> simp [he]
  have hR0 : R 0 = Complex.exp 1 := by simp [R, G, hzero, hzero', f, hc]
  have hRconst (t : ℂ) (ht : t ∈ D) : R t = Complex.exp 1 :=
    ((convex_ball (0 : ℂ) 1).isPreconnected.constant_of_mapsTo
      ((finite_singleton _).insert _).isDiscrete hR hRmaps ht hD0).trans hR0
  have hexp : Complex.exp (-1) ≠ Complex.exp 1 := by
    intro he
    have hr := congrArg Complex.re he
    have hr' : Real.exp (-1) = Real.exp 1 := by
      simpa only [← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.exp_ofReal_re] using hr
    have := Real.exp_strictMono.injective hr'
    norm_num at this
  refine ⟨H, hH0, hzero c, fun z => (hhol z).mono hsub, (hhol c).mono hsub, ?_⟩
  intro t ht
  obtain ⟨hn, hcov, A, hs, hA⟩ := hdata t ht
  have hA1 : A = 1 := by
    rcases hs with h1 | hneg
    · exact h1
    · exfalso
      apply hexp
      calc
        Complex.exp (-1) = R t := by simp [R, hA, hneg, f, hn]
        _ = Complex.exp 1 := hRconst t ht
  refine ⟨hsol t (hsub ht), hn, hcov, inferInstance, fun z => ?_⟩
  change G t z = f (L t c) z
  simpa [hA1] using hA z

end YeChenExp
