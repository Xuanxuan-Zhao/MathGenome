import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ModulatedNorm
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN16
open JointExpansions.AN19
open private W W_apply weight from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
variable {n : ℕ}

private lemma rhoPos (x : E n) : 0 < rho x := by unfold rho; positivity

private lemma weighted (g : SchwartzTests n) (s : ℝ) :
    MemLp (sobolevWeight s g) 2 volume ∧ Continuous (sobolevWeight s g) := by
  have he : sobolevWeight s g = ⇑(W s g) := by
    funext x
    rw [weight, W_apply]
  rw [he]
  exact ⟨(W s g).memLp 2 volume, (W s g).continuous⟩

private lemma positiveNorm (g : SchwartzTests n) (hg : ⇑g ≠ 0) (s : ℝ) :
    0 < lpNorm (sobolevWeight s g) 2 volume := by
  apply lt_of_le_of_ne lpNorm_nonneg
  intro he
  have ha := (lpNorm_eq_zero (weighted g s).1 (by norm_num)).mp he.symm
  have hz := (Continuous.ae_eq_iff_eq volume (weighted g s).2 continuous_zero).mp ha
  apply hg
  funext x
  have hx := congrFun hz x
  change (rho x ^ s : ℝ) • g x = 0 at hx
  exact (smul_eq_zero.mp hx).resolve_left (Real.rpow_pos_of_pos (rhoPos x) s).ne'

private def K (s : ℝ) := (2 : ℝ) ^ (|s| / 2) * (2 : ℝ) ^ |s|

private lemma Kpos (s : ℝ) : 0 < K s := by unfold K; positivity

private lemma upper (s : ℝ) (x y : E n) {t : ℝ} (ht : 1 ≤ t) (hy : ‖y‖ = t) :
    rho x ^ s ≤ K s * t ^ s * rho (x - y) ^ |s| := by
  have ht' : 0 < t := by linarith
  have hb : rho y ^ s ≤ (2 : ℝ) ^ |s| * t ^ s := by
    rcases le_total 0 s with hs|hs
    · rw [abs_of_nonneg hs, ← Real.mul_rpow (by norm_num) ht'.le]
      apply Real.rpow_le_rpow (rhoPos y).le _ hs
      rw [rho, hy, Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith⟩
    · have h : t ≤ rho y := by
        rw [rho, hy, Real.le_sqrt ht'.le (by positivity)]
        linarith
      exact (Real.rpow_le_rpow_of_nonpos ht' h hs).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (abs_nonneg s)))
  have h := C01_02.weight_add s y (x-y)
  rw [show y + (x-y) = x by abel] at h
  rw [K, mul_assoc ((2 : ℝ) ^ (|s| / 2))]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity)) (Real.rpow_nonneg (rhoPos _).le _))

private lemma shift (φ : E n → ℂ) (y : E n) :
    fourier (fun x => Complex.exp (Complex.I * (dot x y : ℂ)) * φ x) =
      fun x => fourier φ (x-y) := by
  funext x
  unfold AN19.fourier
  apply integral_congr_ae
  filter_upwards with z
  rw [← mul_assoc, ← Complex.exp_add, dot, dot, dot, inner_sub_right, Complex.ofReal_sub]
  ring_nf

private lemma lower (s : ℝ) (x y : E n) {t : ℝ} (ht : 1 ≤ t) (hy : ‖y‖ = t) :
    (K (-s))⁻¹ * t ^ s * rho (x-y) ^ (-|s|) ≤ rho x ^ s := by
  have ht' : 0 < t := by linarith
  have h := upper (-s) x y ht hy
  rw [abs_neg, Real.rpow_neg ht'.le, Real.rpow_neg (rhoPos x).le] at h
  have hk := Kpos (-s)
  have hr := rhoPos (x-y)
  have hx := rhoPos x
  have hi := one_div_le_one_div_of_le (by positivity : 0 < (rho x ^ s)⁻¹) h
  rw [one_div, one_div, inv_inv, mul_inv, mul_inv, inv_inv,
    ← Real.rpow_neg hr.le] at hi
  exact hi

private lemma compareLp {f g : E n → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (h : ∀ x, ‖f x‖ ≤ ‖g x‖) : lpNorm f 2 volume ≤ lpNorm g 2 volume :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono hf.aestronglyMeasurable h)

private lemma translatedNorm (g : SchwartzTests n) (a : ℝ) (y : E n) (b : ℝ) (hb : 0 ≤ b) :
    lpNorm (b • (sobolevWeight a g ∘ fun x => x - y)) 2 volume =
      b * lpNorm (sobolevWeight a g) 2 volume := by
  have hm : MeasurePreserving (fun x => x - y) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-y)
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hb, lpNorm, lpNorm,
    eLpNorm_comp_measurePreserving (weighted g a).1.aestronglyMeasurable hm]

private lemma translatedBounds (g : SchwartzTests n) (s : ℝ) (y : E n)
    {t : ℝ} (ht : 1 ≤ t) (hy : ‖y‖ = t) :
    let F := sobolevWeight s (fun x => g (x-y))
    MemLp F 2 volume ∧
    (K (-s))⁻¹ * t ^ s * lpNorm (sobolevWeight (-|s|) g) 2 volume ≤ lpNorm F 2 volume ∧
    lpNorm F 2 volume ≤ K s * t ^ s * lpNorm (sobolevWeight |s| g) 2 volume := by
  intro F
  have ht' : 0 < t := by linarith
  have hm : MeasurePreserving (fun x => x - y) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-y)
  let G := fun (a b : ℝ) => b • (sobolevWeight a g ∘ fun x => x - y)
  have mg (a b : ℝ) : MemLp (G a b) 2 volume :=
    ((weighted g a).1.comp_measurePreserving hm).const_smul b
  have ng (a b : ℝ) (hb : 0 ≤ b) (x : E n) :
      ‖G a b x‖ = b * rho (x-y) ^ a * ‖g (x-y)‖ := by
    simp only [G, Pi.smul_apply, Function.comp_apply, sobolevWeight, norm_smul,
      Real.norm_of_nonneg hb, Real.norm_of_nonneg (Real.rpow_nonneg (rhoPos _).le _), mul_assoc]
  have nf (x : E n) : ‖F x‖ = rho x ^ s * ‖g (x-y)‖ := by
    rw [show F x = (rho x ^ s : ℝ) • g (x-y) from rfl, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (rhoPos _).le _)]
  have hb := mul_nonneg (Kpos s).le (Real.rpow_nonneg ht'.le s)
  have ha := mul_nonneg (inv_nonneg.mpr (Kpos (-s)).le) (Real.rpow_nonneg ht'.le s)
  have hi (x : E n) : ‖F x‖ ≤ ‖G |s| (K s * t ^ s) x‖ := by
    rw [ng _ _ hb, nf]
    exact mul_le_mul_of_nonneg_right (upper s x y ht hy) (norm_nonneg _)
  have hc : Continuous F := by
    have hg := g.continuous
    unfold F sobolevWeight rho
    have hr : Continuous (fun x : E n => rho x ^ s) :=
      Continuous.rpow_const (by unfold rho; fun_prop) (fun x => Or.inl (rhoPos x).ne')
    exact hr.smul (hg.comp (continuous_id.sub (continuous_const (y := y))))
  have mf := (mg _ _).mono hc.aestronglyMeasurable (Filter.Eventually.of_forall hi)
  refine ⟨mf, ?_, ?_⟩
  · rw [← translatedNorm g _ y _ ha]
    apply compareLp (mg _ _) mf
    intro x
    rw [ng _ _ ha, nf]
    exact mul_le_mul_of_nonneg_right (lower s x y ht hy) (norm_nonneg _)
  · rw [← translatedNorm g _ y _ hb]
    exact compareLp mf (mg _ _) hi

theorem modulatedNorm : Expected.modulatedNorm := by
  intro n φ hφ hc hn s
  obtain ⟨g, hg⟩ := (FourierScale.schwartz (hc.toSchwartzMap hφ)).1
  change ⇑g = AN19.fourier φ at hg
  have gn : ⇑g ≠ 0 := by
    intro hz
    apply hn
    have he := (FourierScale.schwartz (hc.toSchwartzMap hφ)).2.2.1
    change inverseFourier (AN19.fourier φ) = φ at he
    rw [← hg, hz] at he
    rw [← he]
    funext x
    simp [inverseFourier]
  let d := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d * (K (-s))⁻¹ * lpNorm (sobolevWeight (-|s|) g) 2 volume,
    d * K s * lpNorm (sobolevWeight |s| g) 2 volume,
    mul_pos (mul_pos hd (inv_pos.mpr (Kpos _))) (positiveNorm g gn _),
    mul_pos (mul_pos hd (Kpos _)) (positiveNorm g gn _), ?_⟩
  intro ν hν t ht f
  have hy : ‖t • ν‖ = t := by
    rw [norm_smul, hν, mul_one, Real.norm_of_nonneg (by linarith)]
  obtain ⟨hm, hl, hu⟩ := translatedBounds g s _ ht hy
  unfold f
  rw [shift]
  simp only [← hg, sobolevFourierNorm, euclideanVolume]
  refine ⟨hm, ?_, ?_⟩
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl hd.le)
  · exact le_trans (mul_le_mul_of_nonneg_left hu hd.le) (le_of_eq (by ring))

end JointExpansions.AN16
