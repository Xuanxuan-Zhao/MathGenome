import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D03_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.InvisibleDecay
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory JointExpansions.AN19 Metric
open scoped ContDiff
namespace JointExpansions.AN16
open InvisibleDecay
open private chartRegular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.InvisibleDecay
variable {n : ℕ} {ι : Type} [Fintype ι]

private lemma scaleH (s : ℝ) (f : E n → ℂ) (z : ℂ) :
    sobolevFourierNorm s (fourier (fun x => z * f x)) =
      ‖z‖ * sobolevFourierNorm s (fourier f) := by
  have he : sobolevWeight s (fourier (fun x => z * f x)) =
      z • sobolevWeight s (fourier f) := by
    funext ξ
    simp only [sobolevWeight, AN19.fourier, mul_left_comm _ z, integral_const_mul,
      Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  unfold sobolevFourierNorm
  rw [he, lpNorm_const_smul, coe_nnnorm]
  ring

private lemma scaleData (P : AngularPartition n ι) (M : ℕ)
    (g : Direction n → ℝ → ℂ) (z : ℂ)
    (hg : ∀ i, ContDiff ℝ ∞ (hyperplaneChart
      (fun w p => (P.weight i w : ℂ) * g w p) (P.pole i))) :
    mixedDataNorm P M (fun w p => z * g w p) = ‖z‖ * mixedDataNorm P M g := by
  have he (i : ι) {k : ℕ} (b : Fin k → Fin (Module.finrank ℝ (perp (P.pole i)) + 1))
      (u : Direction n × ℝ) :
      localizedPartial P (fun w p => z * g w p) i b u = z * localizedPartial P g i b u := by
    have eq : hyperplaneChart (fun w p => (P.weight i w : ℂ) * (z * g w p)) (P.pole i) =
        z • hyperplaneChart (fun w p => (P.weight i w : ℂ) * g w p) (P.pole i) := by
      funext y
      exact mul_left_comm _ _ _
    simp only [localizedPartial, eq]
    split
    · exact (mul_zero _).symm
    · rw [iteratedFDeriv_const_smul_apply ((hg i).of_le (by simp)).contDiffAt]
      rfl
  unfold mixedDataNorm
  simp only [he, norm_mul, mul_pow, integral_const_mul, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma bumpTest (x : E n) (r : ℝ) (hr : 0 < r) :
    ∃ φ : E n → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ≠ 0 ∧ tsupport φ ⊆ ball x r := by
  let b : ContDiffBump x := ⟨r/4, r/2, by positivity, by linarith⟩
  let φ : E n → ℂ := fun y => b y
  have h : tsupport φ ⊆ closedBall x b.rOut := by
    rw [← b.tsupport_eq]
    apply closure_mono
    intro y hy
    exact fun he => hy (by simp [φ, he])
  refine ⟨φ, Complex.ofRealCLM.contDiff.comp b.contDiff,
    (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport _) h, ?_,
    h.trans (closedBall_subset_ball (by change r/2 < r; linarith))⟩
  intro hz
  have he := congrFun hz x
  simp [φ, b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)] at he

private lemma ratio_bound {s t c D h d : ℝ} {N K : ℕ}
    (ht : 1 ≤ t) (hc : 0 < c) (hD : 0 < D) (hK : -s < K)
    (hl : c * t ^ s ≤ h) (hu : d ≤ D / t ^ (N + K)) :
    h⁻¹ * d ≤ (D / c) / t ^ N := by
  have ht' : 0 < t := by linarith
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hl
  have hpow : 1 ≤ t ^ s * t ^ K := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht']
    exact Real.one_le_rpow ht (by linarith)
  have hc' : c ≤ h * t ^ K := calc
    c ≤ c * (t ^ s * t ^ K) := le_mul_of_one_le_right hc.le hpow
    _ ≤ h * t ^ K := by rw [← mul_assoc]; gcongr
  calc
    _ ≤ h⁻¹ * (D / t ^ (N + K)) := by gcongr
    _ = D / (h * t ^ K) / t ^ N := by rw [pow_add]; field_simp
    _ ≤ _ := by gcongr

theorem unstable : Expected.unstable := by
  intro n hn ι _ P a ha ν hp hm x r hr s M test H data
  obtain ⟨φ, hs, hc, hz, hb⟩ := bumpTest x r hr
  let f := fun (t : ℝ) (y : E n) =>
    Complex.exp (Complex.I * (dot y (t • ν.val) : ℂ)) * φ y
  obtain ⟨c, _, hC, _, h⟩ := modulatedNorm φ hs hc hz s
  have lower (t : ℝ) (ht : 1 ≤ t) : c * t ^ s ≤ H (f t) :=
    (h ν.val (norm_eq_of_mem_sphere ν) t ht).2.1
  have pos (t : ℝ) (ht : 1 ≤ t) : 0 < H (f t) := by
    have : 0 < t := by linarith
    exact lt_of_lt_of_le (by positivity) (lower t ht)
  let z : ℝ → ℝ := fun t => (H (f t))⁻¹
  let F := fun t y => (z t : ℂ) * f t y
  have zn (t : ℝ) (ht : 1 ≤ t) : ‖(z t : ℂ)‖ = (H (f t))⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pos t ht))]
  have unit (t : ℝ) (ht : 1 ≤ t) : test (F t) ∧ H (F t) = 1 := by
    have he : ContDiff ℝ ∞ (fun y => (dot y (t • ν.val) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)
    refine ⟨⟨?_, hc.mul_left.mul_left, tsupport_mul_subset_right.trans
      (tsupport_mul_subset_right.trans hb)⟩, ?_⟩
    · unfold F f
      fun_prop
    · change sobolevFourierNorm s (AN19.fourier (fun y => (z t : ℂ) * f t y)) = 1
      rw [scaleH, zn t ht]
      exact inv_mul_cancel₀ (pos t ht).ne'
  have rapid (N : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 1 ≤ t → data (F t) ≤ D / t ^ N := by
    obtain ⟨K,hK⟩ := exists_nat_gt (-s)
    obtain ⟨D,hD,hd⟩ := decay hn P a ha ν hp hm φ hs hc M (N+K)
    refine ⟨D/c, by positivity, fun t ht => ?_⟩
    have eq : (fun w p => a w * R (F t) w p) =
        (fun w p => (z t : ℂ) * masked a ν φ t w p) := by
      funext w p
      unfold F f masked R
      rw [integral_const_mul, mul_left_comm]
    unfold data
    rw [eq, scaleData P M _ _ (fun i => (chartRegular hn P i a ha ν φ hs hc t).1), zn t ht]
    exact ratio_bound ht hC hD hK (lower t ht) (hd t ht)
  refine ⟨?_, F, unit, rapid⟩
  rintro ⟨A,hA⟩
  obtain ⟨D,hD,hd⟩ := rapid 1
  let t := |A| * D + 1
  have ht : 1 ≤ t := le_add_of_nonneg_left (by positivity)
  have h0 : 0 ≤ data (F t) := Real.sqrt_nonneg _
  have hu := hA (F t) (unit t ht).1
  rw [(unit t ht).2] at hu
  have hh := hu.trans (mul_le_mul (le_abs_self A) (hd t ht) h0 (abs_nonneg _))
  rw [pow_one, ← mul_div_assoc, le_div_iff₀ (by linarith : 0 < t)] at hh
  unfold t at hh
  linarith

end JointExpansions.AN16
