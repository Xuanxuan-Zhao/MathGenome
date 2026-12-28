import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Distortion
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.KoebeCoefficient
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C04_02
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace FourVolumeAnalysis.AN04.Distortion
open D12Complex Filter Metric Set
open scoped Topology ComplexConjugate
noncomputable section

private lemma disk : unitDisk = ball (0 : ℂ) 1 := by
  ext z
  simp [unitDisk, mem_ball]

private lemma nz {f : ℂ → ℂ} (hf : NormalizedUnivalent f) :
    ∀ a ∈ unitDisk, deriv f a ≠ 0 := by
  apply C01_05.univalentDeriv _ _ _ hf.1 hf.2.1
  exact ⟨⟨0, by simp [unitDisk]⟩, hf.1.1, by rw [disk]; exact (convex_ball (0 : ℂ) 1).isPreconnected⟩

private lemma d2 {f : ℂ → ℂ} (hf : NormalizedUnivalent f) {a : ℂ} (ha : a ∈ unitDisk) :
    DifferentiableAt ℂ (deriv f) a := by
  have h : DifferentiableOn ℂ f unitDisk :=
    fun z hz => (hf.1.2 z hz).differentiableWithinAt
  exact (h.deriv hf.1.1).differentiableAt (hf.1.1.mem_nhds ha)

theorem preSchwarzian : Specs.FourVolumeAnalysis.AN04.Distortion.preSchwarzian_type := by
  intro f hf a ha
  have hb := C04_02.diskPhi a (disk ▸ ha)
  rw [← disk] at hb
  let T := DiskPhi (-a)
  have hT : MapsTo T unitDisk unitDisk := hb.2.2.2.2.1
  have Ti : InjOn T unitDisk := hb.2.2.2.2.2.2.injOn
  have T0 : T 0 = a := by simp [T, DiskPhi]
  let c : ℂ := 1 - (‖a‖ : ℂ)^2
  have hc : c ≠ 0 := by
    have h : 0 < 1 - ‖a‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ha (by decide))
    unfold c
    exact_mod_cast h.ne'
  have ac : a * star a = (‖a‖ : ℂ)^2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hd (z : ℂ) (hz : z ∈ unitDisk) :
      HasDerivAt T (c / (1 + star a * z)^2) z := by
    have hn : 1 + star a * z ≠ 0 := by
      have hm : -a ∈ unitDisk := by simpa [unitDisk] using ha
      simpa using (C04_02.diskPhi (-a) (disk ▸ hm)).1 z (disk ▸ hz)
    have h := ((hasDerivAt_id' z).add_const a).div
      (((hasDerivAt_id' z).const_mul (star a)).const_add 1) hn
    convert h using 1
    · funext w; simp [T, DiskPhi]
    unfold c
    rw [← ac]
    ring
  let b := c * deriv f a
  have bn : b ≠ 0 := mul_ne_zero hc (nz hf a ha)
  let g := fun z => (f (T z) - f a) / b
  have dg (z : ℂ) (hz : z ∈ unitDisk) :
      HasDerivAt g (deriv f (T z) * (c / (1 + star a * z)^2) / b) z :=
    ((((hf.1.2 _ (hT hz)).hasDerivAt.comp z (hd z hz))).sub_const _).div_const _
  have zero : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]
  have dT : HasDerivAt T c 0 := by simpa using hd 0 zero
  have hg : NormalizedUnivalent g := by
    refine ⟨⟨hf.1.1, fun z hz => (dg z hz).differentiableAt⟩, ?_, by simp [g,T0], ?_⟩
    · intro x hx y hy e
      exact Ti hx hy (hf.2.1 (hT hx) (hT hy) (sub_left_injective
        ((div_left_inj' bn).mp e)))
    · rw [(dg 0 zero).deriv]
      simp [T0, b, mul_comm, hc, nz hf a ha]
  have eq : deriv g =ᶠ[𝓝 0] fun z => deriv f (T z) * (c / (1 + star a * z)^2) / b :=
    eventually_of_mem (hf.1.1.mem_nhds zero) fun z hz => (dg z hz).deriv
  have df := (d2 hf (show T 0 ∈ unitDisk from hT zero)).hasDerivAt.comp 0 dT
  have dc := (hasDerivAt_const (0 : ℂ) c).div ((((hasDerivAt_id' (0 : ℂ)).const_mul (star a)).const_add 1).pow 2)
    (by simp)
  have d := ((df.mul dc).div_const b).deriv
  have e : secondCoefficient g =
      c * deriv (deriv f) a / (2 * deriv f a) - star a := by
    unfold secondCoefficient
    rw [eq.deriv_eq]
    erw [d]
    simp [T0, b]
    have hfa := nz hf a ha
    field_simp
    ring
  rw [← e]
  exact KoebeCoefficient.coefficientBound g hg

private lemma logNorm {g : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (h : HasDerivAt g v t) (hn : g t ≠ 0) :
    HasDerivAt (fun x => Real.log ‖g x‖) (v / g t).re t := by
  have H := ((h.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).div_const 2)
  simp only [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at H
  convert H using 1
  rw [Complex.inner, Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_eq_norm_sq]
  ring

private lemma radial {f : ℂ → ℂ} (hf : NormalizedUnivalent f)
    {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ∃ v : ℝ, HasDerivAt (fun s : ℝ => Real.log ‖deriv f (s * u)‖) v t ∧
      (2*t-4)/(1-t^2) ≤ v ∧ v ≤ (2*t+4)/(1-t^2) := by
  let a := (t : ℂ) * u
  have ha : ‖a‖ = t := by simp [a, hu, abs_of_nonneg ht]
  have hD : a ∈ unitDisk := ha.trans_lt ht'
  let q := deriv (deriv f) a * u / deriv f a
  have d : HasDerivAt (fun s : ℝ => deriv f (s * u)) (deriv (deriv f) a * u) t := by
    simpa [Function.comp_def, a] using
      ((d2 hf hD).hasDerivAt.comp (t : ℂ) ((hasDerivAt_id' (t : ℂ)).mul_const u)).comp_ofReal
  refine ⟨q.re, logNorm d (nz hf a hD), ?_⟩
  have h := preSchwarzian f hf a hD
  rw [ha] at h
  have au : star a * u = t := by
    have e : star u * u = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
      simp
    rw [show a = u * (t : ℂ) from mul_comm _ _, star_mul, mul_assoc, e, mul_one]
    simp
  have H : ‖(((1-t^2)/2 : ℝ) : ℂ) * q - t‖ ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h (norm_nonneg u)
    rw [show 2 * ‖u‖ = 2 by simp [hu]] at hmul
    apply le_trans _ hmul
    rw [← norm_mul, sub_mul, au]
    apply le_of_eq
    congr 2
    unfold q
    push_cast
    ring
  have E := (Complex.abs_re_le_norm _).trans H
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_le] at E
  have hp : 0 < 1-t^2 := sub_pos.mpr (pow_lt_one₀ ht ht' (by decide))
  rw [div_le_iff₀ hp, le_div_iff₀ hp]
  constructor <;> linarith

private lemma compareAt {r : ℝ} (hr : 0 ≤ r) {F G : ℝ → ℝ} (h0 : F 0 = G 0)
    (h : ∀ t ∈ Icc 0 r, ∃ x y, HasDerivAt F x t ∧ HasDerivAt G y t ∧ x ≤ y) :
    F r ≤ G r := by
  have H (t) (ht : t ∈ Icc 0 r) : DifferentiableAt ℝ (G - F) t ∧
      0 ≤ deriv (G - F) t := by
    obtain ⟨x,y,hx,hy,e⟩ := h t ht
    exact ⟨(hy.sub hx).differentiableAt, (hy.sub hx).deriv.symm ▸ sub_nonneg.mpr e⟩
  have M : MonotoneOn (G - F) (Icc 0 r) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (H t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (H t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (H t (interior_subset ht)).2)
  simpa [h0] using M (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr

theorem distortion : Specs.FourVolumeAnalysis.AN04.Distortion.distortion_type := by
  intro f hf z hz
  obtain ⟨u, hu, he⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ (‖z‖ : ℂ) * u = z := by
    by_cases h : z = 0
    · exact ⟨1, by simp, by simp [h]⟩
    have hn := norm_ne_zero_iff.mpr h
    exact ⟨z / ‖z‖, by simp [hn], mul_div_cancel₀ _ (by exact_mod_cast hn)⟩
  let F := fun t : ℝ => Real.log ‖deriv f (t * u)‖
  have h0 : F 0 = 0 := by simp [F,hf.2.2.2]
  have hr : ‖z‖ < 1 := hz
  have hp := norm_pos_iff.mpr (nz hf z hz)
  have hm := sub_pos.mpr hr
  have hplus : 0 < 1 + ‖z‖ := by positivity
  constructor
  · rw [← Real.log_le_log_iff (by positivity) hp, Real.log_div hm.ne' (by positivity),
        Real.log_pow, Nat.cast_ofNat]
    suffices Real.log (1 - ‖z‖) - 3 * Real.log (1 + ‖z‖) ≤ F ‖z‖ by simpa [F, he] using this
    apply compareAt (F := fun t => Real.log (1-t) - 3 * Real.log (1+t)) (norm_nonneg z)
      (by simp [h0])
    intro t ht
    have hm' := sub_pos.mpr (ht.2.trans_lt hr)
    have hp' : 0 < 1+t := by linarith [ht.1]
    obtain ⟨v,d,l,_⟩ := radial hf hu ht.1 (ht.2.trans_lt hr)
    refine ⟨_, v, (((hasDerivAt_id' t).const_sub 1).log hm'.ne').sub
      ((((hasDerivAt_id' t).const_add 1).log hp'.ne').const_mul 3), d, ?_⟩
    apply le_trans _ l
    apply le_of_eq
    rw [show 1-t^2 = (1-t)*(1+t) by ring]
    field_simp
    ring
  · rw [← Real.log_le_log_iff hp (by positivity), Real.log_div hplus.ne' (by positivity),
        Real.log_pow, Nat.cast_ofNat]
    suffices F ‖z‖ ≤ Real.log (1 + ‖z‖) - 3 * Real.log (1 - ‖z‖) by simpa [F, he] using this
    apply compareAt (G := fun t => Real.log (1+t) - 3 * Real.log (1-t)) (norm_nonneg z)
      (by simp [h0])
    intro t ht
    have hm' := sub_pos.mpr (ht.2.trans_lt hr)
    have hp' : 0 < 1+t := by linarith [ht.1]
    obtain ⟨v,d,_,l⟩ := radial hf hu ht.1 (ht.2.trans_lt hr)
    refine ⟨v, _, d, (((hasDerivAt_id' t).const_add 1).log hp'.ne').sub
      ((((hasDerivAt_id' t).const_sub 1).log hm'.ne').const_mul 3), ?_⟩
    apply le_trans l
    apply le_of_eq
    rw [show 1-t^2 = (1-t)*(1+t) by ring]
    field_simp
    ring

end
end FourVolumeAnalysis.AN04.Distortion
