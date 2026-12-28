import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.Forms
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.Diffeomorphism
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C04_01
import MathGenome.Internal.MultivariableAnalysis.D04.C07.Orientation

noncomputable section
open D04 D04.JordanRegions D04.Darboux D04.DiscontinuityCriterion Set
namespace FourVolumeAnalysis.AN02.SignedForms

theorem componentSign : Specs.FourVolumeAnalysis.AN02.SignedForms.componentSign := by
  rintro n U V p ⟨rfl, rfl, hp, hi⟩ a ha
  have h := Orientation.component_sign p hp hi a ha
  exact ⟨h.1, h.2.1⟩

theorem topPullback : Specs.FourVolumeAnalysis.AN02.SignedForms.topPullback := by
  intro n φ f x
  have h : pullback φ (fun y => f y • volumeForm n) x =
      (f (φ x) * (fderiv ℝ φ x).det) • volumeForm n := Orientation.pullback_top φ f x
  refine ⟨h, fun v => ?_⟩
  exact congrArg (fun ω : Covector (E n) n => ω v) h

variable {n : ℕ} {S : Set (E n)}

/-- On the support the multiplier is locally constant. Off the support
the signed zero extension vanishes on a neighborhood. -/
private theorem transfer (hn : 0 < n) (p : OpenPartialHomeomorph (E n) (E n))
    (hp : ContDiffOn ℝ 1 p p.source) (hi : ContDiffOn ℝ 1 p.symm p.target)
    (g h : S → ℝ) (he : ∀ x, g x = Real.sign (fderiv ℝ p x).det * h x)
    (hb : RegionBounded h) (hs : tsupport (zeroExtension h) ⊆ p.source) :
    RegionBounded g ∧ Function.support (zeroExtension g) ⊆ Function.support (zeroExtension h) ∧
    ∀ Q : Box n, Integrable (zeroExtension h) Q → Integrable (zeroExtension g) Q := by
  have bg : RegionBounded g := by
    obtain ⟨M, hM⟩ := hb
    refine ⟨max M 0, fun x => ?_⟩
    rw [he]
    rcases Real.sign_apply_eq (fderiv ℝ p x).det with ht | ht | ht <;>
      simp only [ht, neg_one_mul, norm_neg, zero_mul, norm_zero, one_mul] <;>
      first | exact le_max_of_le_left (hM x) | exact le_max_right _ _
  have ext : ∀ x, zeroExtension g x =
      Real.sign (fderiv ℝ p x).det * zeroExtension h x := by
    intro x
    by_cases hx : x ∈ S
    · rw [zeroExtension_apply g ⟨x,hx⟩, zeroExtension_apply h ⟨x,hx⟩]
      exact he _
    · rw [zeroExtension_of_not_mem g hx, zeroExtension_of_not_mem h hx, mul_zero]
  have sub : Function.support (zeroExtension g) ⊆ Function.support (zeroExtension h) :=
    fun x hx hz => hx (by rw [ext, hz, mul_zero])
  refine ⟨bg, sub, fun Q hQ => ?_⟩
  apply (integrable_iff_null_discontinuitySet hn _ Q (zeroExtension_bounded g bg Q)).mpr
  apply NullCovers.null_mono ?_ ((integrable_iff_null_discontinuitySet hn _ Q hQ.1).mp hQ)
  rintro x ⟨hx, hd⟩
  refine ⟨hx, fun hc => hd ?_⟩
  by_cases hu : x ∈ p.source
  · have hsign : ContinuousAt (fun y => Real.sign (fderiv ℝ p y).det) x := by
      apply (continuousAt_const (y := Real.sign (fderiv ℝ p x).det)).congr
      filter_upwards [p.open_source.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn hu)] with y hy
      exact ((Orientation.component_sign p hp hi x hu).2.1 y hy).symm
    rw [funext ext]
    exact hsign.continuousWithinAt.mul hc
  · exact (RiemannSubstitution.continuousAt_off_tsupport _ (fun ht =>
      hu (hs (closure_mono sub ht)))).continuousWithinAt

theorem signedOpen : Specs.FourVolumeAnalysis.AN02.SignedForms.signedOpen := by
  rintro n hn U V p ⟨rfl, rfl, hp, hi⟩ f hb ⟨ho, hk, R, hr, hr'⟩
  let e := p.toHomeomorphSourceTarget
  let h : p.source → ℝ := fun x => f (e x) * |(fderiv ℝ p x).det|
  let g : p.source → ℝ := fun x =>
    pullback p (fun y => zeroExtension f y • volumeForm n) x (standardBasis n)
  have hf := (Integration.openIntegralOnBox hn f ho R hr hr').1
  have sub := RiemannSubstitution.riemann_substitution e p p.symm p.open_source
    p.open_target hp hi (fun _ => rfl) (fun _ => rfl) f hb hk
  have he : ∀ x, g x = Real.sign (fderiv ℝ p x).det * h x := by
    intro x
    dsimp only [g, h]
    rw [Orientation.pullback_coefficient]
    change zeroExtension f (e x) * _ = _
    rw [zeroExtension_apply, mul_left_comm (Real.sign _), Orientation.sign_mul_abs]
  obtain ⟨bg, sg, ig⟩ := transfer hn p hp hi g h he sub.1 sub.2.2.2.1
  obtain ⟨Q, hQ, hI⟩ := (sub.2.2.2.2.1.mp hf).2.2
  have kg : HasCompactSupport g := by
    rw [funext he]
    exact (show HasCompactSupport h from sub.2.1).mul_left
  refine ⟨bg, ⟨p.open_source, kg, Q, sg.trans ?_, ig Q hI⟩, ?_⟩
  · exact subset_closure.trans (Subset.trans hQ interior_subset)
  · intro σ hσ hor
    exact (Orientation.signed_open_substitution p hp hi σ hσ hor f hb hk).2.2.2 (Or.inl hf)

theorem signedRegion : Specs.FourVolumeAnalysis.AN02.SignedForms.signedRegion := by
  rintro n hn U V p ⟨rfl, rfl, hp, hi⟩ S hj hk hu f hb hf
  let h : S → ℝ := fun x => f ⟨p x, mem_image_of_mem p x.property⟩ * |(fderiv ℝ p x).det|
  let g : S → ℝ := fun x =>
    pullback p (fun y => zeroExtension f y • volumeForm n) x (standardBasis n)
  have sub := RegionSubstitution.region_substitution p hp hi S hj hk hu f hb
  have he : ∀ x, g x = Real.sign (fderiv ℝ p x).det * h x := by
    intro x
    dsimp only [g, h]
    rw [Orientation.pullback_coefficient,
      zeroExtension_apply f ⟨p x, mem_image_of_mem p x.property⟩,
      mul_left_comm (Real.sign _), Orientation.sign_mul_abs]
  have hs : tsupport (zeroExtension h) ⊆ p.source :=
    (closure_mono (RegionSubstitution.support_zeroExtension_subset h)).trans hu
  obtain ⟨bg, _, ig⟩ := transfer hn p hp hi g h he sub.1 hs
  obtain ⟨Q, hQ, hI⟩ := (sub.2.1.mp hf).2
  refine ⟨bg, ⟨bg, Q, hQ, ig Q hI⟩, ?_⟩
  intro σ hσ hor
  exact (Orientation.signed_region_substitution p hp hi S hj hk hu σ hσ hor f hb).2.2
    (Or.inl hf)

end FourVolumeAnalysis.AN02.SignedForms
