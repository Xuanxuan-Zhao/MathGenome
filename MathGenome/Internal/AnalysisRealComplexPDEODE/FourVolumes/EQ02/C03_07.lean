import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C03_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.RealPicardHol
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_07
import Mathlib.Analysis.Calculus.Deriv.Abs

noncomputable section
open Set Metric Filter Topology D13Unified FourVolumes.AN05
namespace FourVolumes.EQ02.RealPicard
open private dx dp from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.RealPicardHol
open private sliceUnique from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_07
open ComplexBounds
variable {n d : ℕ}

private lemma propagate {J : Set ℝ} (hj : OrdConnected J) {s : ℝ} (hs : s ∈ J)
    (P : ℝ → Prop) (base : P s)
    (locality : ∀ r ∈ J, ∀ᶠ u in 𝓝[J] r, P r ↔ P u) :
    ∀ t ∈ J, P t := by
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hj.isPreconnected
  let S := {r : J | P r}
  have loc (r : J) : ∀ᶠ u : J in 𝓝 r, P r ↔ P u :=
    (tendsto_nhdsWithin_iff.mpr
      ⟨continuous_subtype_val.continuousAt, Eventually.of_forall fun a : J => a.property⟩ :
      Tendsto Subtype.val (𝓝 r) (𝓝[J] r.val)).eventually (locality _ r.property)
  have cl : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_), isOpen_iff_mem_nhds.mpr ?_⟩
    · exact fun r hr => (loc r).mono fun _ e h => hr (e.mpr h)
    · exact fun r hr => (loc r).mono fun _ e => e.mp hr
  intro t ht
  exact (show (⟨t, ht⟩ : J) ∈ S by rw [cl.eq_univ ⟨⟨s,hs⟩,base⟩]; trivial)

private lemma dataHol (F : ParameterODE (Cn n) (Cn d))
    (hc : ContinuousOn (fun q : Point n d => F.eval q.1.1 q.1.2 q.2) F.domain)
    (hf : Slices F.domain F.eval) (hl : LocalStateLipschitz F.domain F.eval)
    {J : Set ℝ} (hj : OrdConnected J) {s : ℝ} (hs : s ∈ J)
    {V : Set (Cn (n+d))} (hv : IsOpen V)
    (X : ℝ → Cn (n+d) → Cn n) (I : Cn (n+d) → Set ℝ)
    (hi : ∀ w ∈ V, J ⊆ I w)
    (sol : ∀ w ∈ V, ClassicalIVP (DomainSlice F.domain (param w))
      (FieldSlice F.eval (param w)) (I w) (fun t => X t w) s (state w)) :
    ∀ t ∈ J, HolomorphicMapOn (X t) V := by
  intro t ht
  apply (holomorphicMapIff hv).mpr
  intro z hz
  suffices ∀ r ∈ J, DifferentiableAt ℂ (X r) z from (this t ht).differentiableWithinAt
  apply propagate hj hs
  · exact (dx (n := n) (d := d) z).congr_of_eventuallyEq
      ((hv.eventually_mem hz).mono fun w hw => (sol w hw).2.2)
  intro r hr
  obtain ⟨a,b,e,h,ha,hb,he,hh,stepAt⟩ :=
    step F.domain F.eval F.isOpen_domain hc hf ((r,X r z),param z)
      ((sol z hz).1.2.1 r (hi z hz hr))
  have transfer (u v : ℝ) (hu : u ∈ J) (hv' : v ∈ J) (ua : u ∈ ball r a)
      (ub : X u z ∈ ball (X r z) b) (vu : v ∈ Icc (u-h) (u+h))
      (du : DifferentiableAt ℂ (X u) z) : DifferentiableAt ℂ (X v) z := by
    obtain ⟨Y,ys,_,yh⟩ := stepAt u ua
    let A := fun w => Fin.append (X u w) (param (n := n) (d := d) w)
    have da : DifferentiableAt ℂ A z := by
      apply differentiableAt_pi.mpr
      intro i
      cases i using Fin.addCases with
      | left i => simp only [A, Fin.append_left]; exact differentiableAt_pi.mp du i
      | right j => simp only [A, Fin.append_right]; exact differentiableAt_pi.mp (dp (n := n) (d := d) z) j
    let W := {w : Cn (n+d) | state w ∈ ball (X r z) b ∧ param w ∈ ball (param z) e}
    have fstA (w) : state (n := n) (d := d) (A w) = X u w := by funext i; exact Fin.append_left _ _ i
    have sndA (w) : param (n := n) (d := d) (A w) = param w := by funext i; exact Fin.append_right _ _ i
    have az : A z ∈ W := by
      simp only [W, mem_setOf_eq, fstA, sndA]
      exact ⟨ub,mem_ball_self he⟩
    have hol := yh v vu
    have nw := hol.1.mem_nhds az
    apply (((holomorphicMapIff hol.1).mp hol).differentiableAt nw |>.comp z da).congr_of_eventuallyEq
    filter_upwards [hv.mem_nhds hz, da.continuousAt.preimage_mem_nhds nw] with w hw haw
    have y := ys (A w) haw
    simp only [fstA, sndA] at y
    exact (sliceUnique F hl (param w)).eqOn_overlap (sol w hw).1 y.1
      ⟨hi w hw hu,y.2.1⟩ y.2.2.symm ⟨hi w hw hv',vu⟩
  have cx := ((sol z hz).1.2.2.1.mono (hi z hz)) r hr
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds r ha),
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (show r-h < r by linarith)
      (show r < r+h by linarith)), cx.preimage_mem_nhdsWithin (ball_mem_nhds (X r z) hb)]
      with u hu ua ud ub
  rcases ud with ⟨l,k⟩
  exact ⟨transfer r u hr hu (mem_ball_self ha) (mem_ball_self hb) ⟨l.le,k.le⟩,
    transfer u r hu hr ua ub ⟨by linarith, by linarith⟩⟩

set_option maxHeartbeats 600000 in
theorem realClock : realClockSpec := by
  intro n d F hf s z hz J hk hj hs hjz
  have hc : ContinuousOn (fun q : Point n d => F.eval q.1.1 q.1.2 q.2) F.domain := by
    apply continuousOn_iff_continuous_restrict.mpr
    convert F.continuous_field using 1
    funext q
    exact Canonical.parameter_eval_mem F _ _ _ q.property
  have hl := (bounds F.domain F.eval F.isOpen_domain hc hf).2.2.2.2
  obtain ⟨ho,hm,_,_,H⟩ := C02_07.openDomain F hl
  let B : Cn (n+d) → Point n d := fun w => ((s,state w),param w)
  have cb : Continuous B := (continuous_const.prodMk dx.continuous).prodMk dp.continuous
  let A : ℝ × Cn (n+d) → ℝ × Point n d := fun q => (q.1,B q.2)
  have ca : Continuous A := continuous_fst.prodMk (cb.comp continuous_snd)
  obtain ⟨_,W,_,hw,hj',hzw,sub⟩ := generalized_tube_lemma hk (isCompact_singleton (x := z))
    (ho.preimage ca) (by
      rintro ⟨t,w⟩ ⟨ht,hw⟩
      obtain rfl : w = z := hw
      exact ((H _ _ _ hz).2.2.2 t).mpr (hjz ht))
  let V := W ∩ B ⁻¹' F.domain
  have hv : IsOpen V := hw.inter (F.isOpen_domain.preimage cb)
  have live : MapsTo A (J ×ˢ V) (solutionDomain F) :=
    fun q hq => sub (a := q) ⟨hj' hq.1,hq.2.1⟩
  let I := fun w : Cn (n+d) => lifespan F s (state w) (param w)
  let X := fun (t : ℝ) (w : Cn (n+d)) => F.solutionCurve s (state w) (param w) t
  have hi : ∀ w ∈ V, J ⊆ I w := fun w hw t ht =>
    ((H s (state w) (param w) hw.2).2.2.2 t).mp (live (x := (t,w)) ⟨ht,hw⟩)
  refine ⟨V,hv,⟨hzw (mem_singleton z),hz⟩,hi,?_,?_⟩
  · have cm : ContinuousOn (fun q : ℝ × Point n d =>
        solutionValue F q.1 q.2.1.1 q.2.1.2 q.2.2) (solutionDomain F) := by
      apply continuousOn_iff_continuous_restrict.mpr
      convert hm using 1
      funext q
      obtain ⟨e,g,_⟩ := Canonical.parameter_eval F _ _ _ _ q.property
      exact e.trans g.symm
    exact cm.comp (f := A) (s := J ×ˢ V) ca.continuousOn live
  · have hol := dataHol F hc hf hl hj hs hv X I hi (by
      intro w hw
      obtain ⟨h,b,_⟩ := H s (state w) (param w) hw.2
      exact ⟨h.1,b⟩)
    intro t ht
    apply (holomorphicMapIff hv).mpr
    apply ((holomorphicMapIff hv).mp (hol t ht)).congr
    intro w hw
    exact (Canonical.parameter_eval F s (state w) (param w) t (live (x := (t,w)) ⟨ht,hw⟩)).1

private lemma absPrimitive (t : ℝ) :
    HasDerivAt (fun r : ℝ => r * |r| / 2) |t| t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · convert ((hasDerivAt_id' t).mul (hasDerivAt_abs_neg ht)).div_const 2 using 1
    rw [abs_of_neg ht]
    ring
  · apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have c : Continuous (fun r : ℝ => |r| / 2) := by fun_prop
    have lim := c.continuousAt (x := 0) |>.continuousWithinAt (s := {0}ᶜ)
    unfold ContinuousWithinAt at lim
    simp only [abs_zero, zero_div] at lim ⊢
    apply Tendsto.congr' _ lim
    filter_upwards [self_mem_nhdsWithin] with r hr
    have ne : r ≠ 0 := hr
    simp only [smul_eq_mul, zero_add, zero_mul, zero_div, sub_zero]
    field_simp
  · convert ((hasDerivAt_id' t).mul (hasDerivAt_abs_pos ht)).div_const 2 using 1
    rw [abs_of_pos ht]
    ring

theorem absClock : absClockSpec := by
  constructor
  · intro t
    apply (holomorphicMapIff isOpen_univ).mpr
    apply Differentiable.differentiableOn
    apply differentiable_pi.mpr
    intro i
    exact (differentiable_apply (𝕜 := ℂ) (0 : Fin 2)).add
      ((differentiable_apply (1 : Fin 2)).const_smul (t * |t| / 2))
  intro ξ p x
  have hd (t : ℝ) : HasDerivAt x (|t| • p) t :=
    ((absPrimitive t).smul_const p).const_add ξ
  refine ⟨by simp [x],hd,?_⟩
  intro hp h
  rw [show deriv x = fun t => |t| • p from funext fun t => (hd t).deriv] at h
  have g := Complex.reCLM.differentiableAt.comp (0 : ℝ) (h.div_const p)
  apply not_differentiableAt_abs_zero
  simpa [Function.comp_def, Complex.real_smul, mul_div_cancel_right₀ _ hp] using g

end FourVolumes.EQ02.RealPicard
