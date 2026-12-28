import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.LowerGrowth
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Distortion
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C01_05
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace FourVolumeAnalysis.AN04.LowerGrowth
open D12Complex Filter Metric Set
open scoped Topology
noncomputable section

private lemma disk : unitDisk = ball (0 : ℂ) 1 := by
  ext z
  simp [unitDisk, mem_ball]

private lemma covering {f g : ℂ → ℂ} (hg : BiholomorphicPair unitDisk (f '' unitDisk) f g)
    (h0 : f 0 = 0) {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 0 < R)
    (hmin : ∀ z : ℂ, ‖z‖ = r → R ≤ ‖f z‖) :
    ball (0 : ℂ) R ⊆ f '' ball 0 r := by
  have sub : closedBall (0 : ℂ) r ⊆ unitDisk := by
    rw [disk]
    exact closedBall_subset_ball hr1
  have hcont : ContinuousOn f (closedBall 0 r) :=
    fun z hz => (hg.1.2 z (sub hz)).continuousAt.continuousWithinAt
  have gcont : ContinuousOn g (f '' unitDisk) :=
    fun z hz => (hg.2.1.2 z hz).continuousAt.continuousWithinAt
  have ho : IsOpen (f '' ball 0 r) := by
    have he : f '' ball 0 r = (f '' unitDisk) ∩ g ⁻¹' ball 0 r := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        have hd := sub (ball_subset_closedBall hx)
        exact ⟨⟨x,hd,rfl⟩, show g (f x) ∈ ball 0 r by rw [hg.2.2.2.2.1 hd]; exact hx⟩
      · rintro ⟨hy,hy'⟩
        exact ⟨g y, hy', hg.2.2.2.2.2 hy⟩
    rw [he]
    exact gcont.isOpen_inter_preimage hg.2.1.1 isOpen_ball
  apply (convex_ball (0 : ℂ) R).isPreconnected.subset_of_closure_inter_subset ho
    ⟨0, mem_ball_self hR, 0, mem_ball_self hr, h0⟩
  have hc : closure (f '' ball 0 r) ⊆ f '' closedBall 0 r :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image_of_continuousOn hcont).isClosed
  rintro y ⟨hy,hy'⟩
  obtain ⟨x,hx,rfl⟩ := hc hy
  rw [mem_closedBall, dist_zero_right] at hx
  rw [mem_ball, dist_zero_right] at hy'
  refine ⟨x, ?_, rfl⟩
  rw [mem_ball, dist_zero_right]
  exact hx.lt_of_ne fun e => hy'.not_ge (hmin x e)

private lemma radial {γ : ℝ → ℂ} {t : ℝ} {v : ℂ} (d : HasDerivAt γ v t)
    (hn : γ t ≠ 0) (hu : ‖γ t‖ < 1) :
    ∃ a : ℝ, HasDerivAt (fun s => ‖γ s‖ / (1 + ‖γ s‖)^2) a t ∧
      a ≤ (1 - ‖γ t‖) / (1 + ‖γ t‖)^3 * ‖v‖ := by
  have hp := norm_pos_iff.mpr hn
  let b := (2 * inner ℝ (γ t) v) / (2 * ‖γ t‖)
  have db : HasDerivAt (fun s => ‖γ s‖) b t := by
    simpa only [Real.sqrt_sq (norm_nonneg _), b] using
      d.norm_sq.sqrt (pow_ne_zero 2 hp.ne')
  have hb : b ≤ ‖v‖ := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * ‖γ t‖)).mpr
    nlinarith [real_inner_le_norm (γ t) v]
  have h : 0 < 1 + ‖γ t‖ := by positivity
  refine ⟨(1 - ‖γ t‖) / (1 + ‖γ t‖)^3 * b, ?_,
    mul_le_mul_of_nonneg_left hb (div_nonneg (sub_nonneg.mpr hu.le) (by positivity))⟩
  convert db.div ((db.const_add 1).pow 2) (pow_ne_zero 2 h.ne') using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private lemma lifted {f g : ℂ → ℂ} (hf : NormalizedUnivalent f)
    (hg : BiholomorphicPair unitDisk (f '' unitDisk) f g)
    {w : ℂ} (hw : w ≠ 0)
    (seg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ f '' unitDisk) :
    ‖g w‖ / (1 + ‖g w‖)^2 ≤ ‖w‖ := by
  let γ := fun t : ℝ => g (t * w)
  let F := fun t : ℝ => ‖γ t‖ / (1 + ‖γ t‖)^2
  have h0 : g 0 = 0 := by
    simpa [hf.2.2.1] using hg.2.2.2.2.1 (show (0 : ℂ) ∈ unitDisk by simp [unitDisk])
  have dc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt γ (deriv g (t * w) * w) t := by
    simpa [Function.comp_def, γ] using
      ((hg.2.1.2 _ (seg t ht)).hasDerivAt.comp (t : ℂ)
        ((hasDerivAt_id' (t : ℂ)).mul_const w)).comp_ofReal
  have fc : ContinuousOn F (Icc 0 1) := by
    intro t ht
    have h := (dc t ht).continuousAt.norm
    exact (h.div ((continuousAt_const.add h).pow 2)
      (by change (1 + ‖γ t‖)^2 ≠ 0; positivity)).continuousWithinAt
  have bound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∃ a, HasDerivAt F a t ∧ a ≤ ‖w‖ := by
    have hm := seg t (Ioo_subset_Icc_self ht)
    have hu : γ t ∈ unitDisk := hg.2.2.2.1 hm
    have hn : γ t ≠ 0 := by
      intro he
      have h : f (γ t) = (t : ℂ) * w := hg.2.2.2.2.2 hm
      rw [he, hf.2.2.1] at h
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne') hw h.symm
    obtain ⟨a,da,ha⟩ := radial (dc t (Ioo_subset_Icc_self ht)) hn hu
    refine ⟨a,da,ha.trans ?_⟩
    have dinv : deriv f (γ t) * deriv g (t * w) = 1 := by
      have h := (hf.1.2 _ hu).hasDerivAt.comp ((t : ℂ) * w) (hg.2.1.2 _ hm).hasDerivAt
      exact h.unique ((hasDerivAt_id' _).congr_of_eventuallyEq
        (hg.2.1.1.eventually_mem hm |>.mono fun _ hx => hg.2.2.2.2.2 hx))
    apply (mul_le_mul_of_nonneg_right (Distortion.distortion f hf _ hu).1
      (norm_nonneg (deriv g (t * w) * w))).trans
    rw [← norm_mul, ← mul_assoc, dinv, one_mul]
  have fd : DifferentiableOn ℝ F (Ioo 0 1) := fun t ht =>
    (bound t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope F zero_lt_one fc fd
  obtain ⟨a,da,ha⟩ := bound t ht
  rw [← da.deriv, he] at ha
  simpa [F, γ, h0] using ha

theorem lowerGrowth : Specs.FourVolumeAnalysis.AN04.LowerGrowth.lowerGrowth_type := by
  intro f hf z hz
  by_cases hzero : z = 0
  · simp [hzero]
  have hr := norm_pos_iff.mpr hzero
  have hr1 : ‖z‖ < 1 := hz
  have dom : D12Complex.IsDomain unitDisk :=
    ⟨⟨0, by simp [unitDisk]⟩, hf.1.1, by rw [disk]; exact (convex_ball (0 : ℂ) 1).isPreconnected⟩
  obtain ⟨g,hg⟩ := C01_05.univalentInverse _ _ dom hf.1 hf.2.1
  have sz : z ∈ sphere (0 : ℂ) ‖z‖ := by simp
  have sub : sphere (0 : ℂ) ‖z‖ ⊆ unitDisk := by
    rw [disk]
    exact sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
  have hc : ContinuousOn (fun x => ‖f x‖) (sphere (0 : ℂ) ‖z‖) :=
    fun x hx => (hf.1.2 _ (sub hx)).continuousAt.norm.continuousWithinAt
  obtain ⟨x,hx,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn ⟨z,sz⟩ hc
  have hd := sub hx
  have eq : ‖x‖ = ‖z‖ := by simpa [mem_sphere] using hx
  have hw : f x ≠ 0 := by
    intro e
    have ex := hf.2.1 hd (show (0 : ℂ) ∈ unitDisk by simp [unitDisk]) (e.trans hf.2.2.1.symm)
    exact hr.ne' (by rw [← eq, ex, norm_zero])
  have cov := covering hg hf.2.2.1 hr hr1 (norm_pos_iff.mpr hw)
    (fun y hy => hmin (show y ∈ sphere (0 : ℂ) ‖z‖ by simpa [mem_sphere] using hy))
  have seg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * f x ∈ f '' unitDisk := by
    intro t ht
    rcases ht.2.eq_or_lt with e|lt
    · rw [e, Complex.ofReal_one, one_mul]
      exact ⟨x,hd,rfl⟩
    apply image_mono (show ball (0 : ℂ) ‖z‖ ⊆ unitDisk by
      rw [disk]; exact ball_subset_ball hr1.le) (cov ?_)
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hw) lt
  have h := lifted hf hg hw seg
  rw [hg.2.2.2.2.1 hd, eq] at h
  exact h.trans (hmin sz)

end
end FourVolumeAnalysis.AN04.LowerGrowth
