import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PowerCoercivity
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PowerFlux
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.AffineBounds

noncomputable section
open MeasureTheory TopologicalSpace Set Filter VariationalNotes.Sobolev VariationalNotes.Flux
open VariationalNotes.Flux.WeakDivergenceSpec VariationalNotes.Flux.PowerWeakEquation
open VariationalNotes.Flux.PowerEnergySpecs
namespace FourVolumeAnalysis.AN17.PowerCoercivity
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000
variable {d : ℕ} (Ω : Opens (Domain d)) (p : Exponent) (hp : 1 < p.real)

lemma strict_support {q : ℝ} (hq : 1 < q) (x y : Domain d) (hne : x ≠ y) :
    energy q x + inner ℝ (B q x) (y - x) < energy q y := by
  have hc := PowerEnergy.strictConvex_power d q hq
  have hs := (VariationalNotes.ConvexAnalysis.convexOn_iff_derivative_supports
    univ (energy q) (fun z : Domain d => innerSL ℝ (B q z)) isOpen_univ convex_univ
    (fun z _ => hasFDerivAt_energy q hq z)).mp hc.convexOn x (mem_univ _)
  have ht : (0 : ℝ) < 1/2 := by norm_num
  have hm := hc.2 (mem_univ x) (mem_univ y) hne ht ht (by norm_num)
  have h := (hs _ (mem_univ _)).trans_lt hm
  rw [show (1/2 : ℝ) • x + (1/2 : ℝ) • y - x = (1/2 : ℝ) • (y - x) by module,
    map_smul, innerSL_apply_apply] at h
  simp only [smul_eq_mul] at h
  linarith

lemma pointwise {q : ℝ} (hq : 1 < q) (x y : Domain d) (hne : x ≠ y) :
    inner ℝ (B q y) (x - y) < inner ℝ (B q x) (x - y) := by
  have h := strict_support hq x y hne
  rw [← neg_sub x y, inner_neg_right] at h
  linarith [strict_support hq y x hne.symm]

open PowerFlux
lemma strict (hd : 0 < d) (hΩ : Bornology.IsBounded (Ω : Set (Domain d)))
    (u v : X Ω p) (hne : u ≠ v) :
    0 < (operator Ω p hp u - operator Ω p hp v) (u - v) := by
  obtain ⟨hu, eu⟩ := formula Ω p hp u (u - v)
  obtain ⟨hv, ev⟩ := formula Ω p hp v (u - v)
  rw [sub_apply, sub_pos, eu, ev]
  have hrep : ⇑(gradientMap Ω p (u - v)) =ᵐ[domainMeasure Ω]
      (⇑(gradientMap Ω p u) - ⇑(gradientMap Ω p v)) := by
    rw [map_sub (gradientMap Ω p) u v]
    exact Lp.coeFn_sub _ _
  have hle : (fun x => inner ℝ (B p.real (gradientMap Ω p v x)) (gradientMap Ω p (u-v) x))
      ≤ᵐ[domainMeasure Ω] fun x =>
      inner ℝ (B p.real (gradientMap Ω p u x)) (gradientMap Ω p (u-v) x) := by
    filter_upwards [hrep] with x hx
    rw [hx, Pi.sub_apply]
    by_cases he : gradientMap Ω p u x = gradientMap Ω p v x
    · rw [he]
    exact (pointwise hp _ _ he).le
  refine lt_of_le_of_ne (integral_mono_ae hv hu hle) fun he => hne ?_
  apply PowerEnergy.gradient_injective hd Ω hΩ p
  rw [DirichletDuality.gradientMap_eq]
  apply Lp.ext
  filter_upwards [hrep, (integral_eq_iff_of_ae_le hv hu hle).mp he] with x hx heq
  rw [hx, Pi.sub_apply] at heq
  by_contra h
  exact (pointwise hp _ _ h).ne heq


lemma self_pair (u : X Ω p) :
    operator Ω p hp u u = ‖gradientMap Ω p u‖ ^ p.real := by
  have hi := integral_norm_rpow (p := p.ennreal)
    (ne_of_gt (ENNReal.ofReal_pos.mpr p.pos)) ENNReal.ofReal_ne_top (gradientMap Ω p u)
  rw [Exponent.toReal] at hi
  rw [(formula Ω p hp u u).2, ← hi]
  apply integral_congr_ae
  filter_upwards with x
  let z := gradientMap Ω p u x
  change inner ℝ (B p.real z) z = ‖z‖ ^ p.real
  rw [B_eq_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]
  by_cases hz : z = 0
  · simp [hz, Real.zero_rpow p.pos.ne']
  rw [← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hz), sub_add_cancel]

lemma lower (u ψ : X Ω p) :
    ‖gradientMap Ω p u‖ ^ p.real -
      ‖gradientMap Ω p u‖ ^ (p.real - 1) * ‖gradientMap Ω p ψ‖ ≤
    operator Ω p hp u (u - ψ) := by
  rw [map_sub (operator Ω p hp u) u ψ, self_pair]
  exact sub_le_sub_left ((le_abs_self _).trans (pairing_le Ω p hp u ψ)) _

private lemma ratio {q C s : ℝ} (hq : 1 < q) (hC : 0 < C) (hs : 0 ≤ s) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ r t a : ℝ, R ≤ t → t ≤ C * (r + s) →
      r ^ q - r ^ (q - 1) * s ≤ a → M < a / t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.mpr hq)).eventually (eventually_gt_atTop (3 * |M| * C)))
  refine ⟨C * (|T| + 3*s + 1), by positivity, ?_⟩
  intro r t a ht hu ha
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h := (mul_le_mul_iff_right₀ hC).mp (ht.trans hu)
  have hr : 2*s < r := by linarith [abs_nonneg T]
  have hb : 3 * |M| * C < r ^ (q - 1) := hT r (by linarith [le_abs_self T])
  have he : r ^ q = r ^ (q - 1) * r := by
    rw [← Real.rpow_add_one (by linarith : r ≠ 0), sub_add_cancel]
  rw [he] at ha
  apply (lt_div_iff₀ ht0).mpr
  calc
    M * t ≤ |M| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht0.le
    _ ≤ |M| * (C * (r + s)) := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    _ ≤ 3 * |M| * C * (r - s) := by
      nlinarith [mul_nonneg (show 0 ≤ |M| * C by positivity) (show 0 ≤ r - 2*s by linarith)]
    _ < r ^ (q - 1) * (r - s) := mul_lt_mul_of_pos_right hb (by linarith)
    _ ≤ a := by rwa [mul_sub]

theorem power_coercivity : Spec.Statement := by
  intro d hd Ω hΩ p hp A hA
  have he : A = operator Ω p hp := by
    funext u
    apply ContinuousLinearMap.ext
    intro h
    exact (hA u h).trans (formula Ω p hp u h).2.symm
  subst A
  refine ⟨strict Ω p hp hd hΩ, lower Ω p hp, ?_⟩
  intro ψ M
  obtain ⟨C,hC,hbound⟩ := AffineBounds.zero_estimate hd Ω hΩ 1 p hp
  obtain ⟨R,hR,h⟩ := ratio hp hC (norm_nonneg (gradientMap Ω p ψ)) M
  refine ⟨R,hR,fun u hu => h _ _ _ hu ?_ (lower Ω p hp u ψ)⟩
  apply (hbound (u - ψ)).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [← scalar_gradient_norm Ω p (u - ψ), DirichletDuality.gradientMap_eq,
    map_sub (gradientMap Ω p) u ψ]
  exact norm_sub_le _ _

end FourVolumeAnalysis.AN17.PowerCoercivity
