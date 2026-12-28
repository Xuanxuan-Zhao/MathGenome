import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C02_05
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.PolynomialMultiplicity
import Mathlib.Analysis.Complex.AbsMax
open Polynomial Filter Metric Specs.FourVolumeAnalysis.AN04.C02_05
open scoped Topology
namespace FourVolumeAnalysis.AN04.C02_05

private lemma eval_formula {n : ℕ} {a : ℤ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    (reciprocalPolynomial n a).eval z = z ^ (2*n) + z ^ n * laurent n a z + 1 := by
  simp only [reciprocalPolynomial, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul,
    eval_C, eval_one, laurent, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := (Finset.mem_Icc.mp hj).1
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ j + (n : ℤ)),
    zpow_add₀ hz, zpow_natCast]
  ring

private lemma reciprocal {n : ℕ} {a : ℤ → ℂ}
    (ha : ∀ j ∈ indices n, a (-j) = a j) {z : ℂ} (hz : z ≠ 0) :
    z ^ (2*n) * (reciprocalPolynomial n a).eval z⁻¹ =
      (reciprocalPolynomial n a).eval z := by
  have neg : ∀ j ∈ indices n, -j ∈ indices n := by
    simp only [indices, Finset.mem_Icc]
    intros
    omega
  have symm : laurent n a z⁻¹ = laurent n a z := by
    unfold laurent
    refine Finset.sum_nbij' Neg.neg Neg.neg neg neg (fun _ _ => neg_neg _)
      (fun _ _ => neg_neg _) fun j hj => ?_
    simp only [ha j hj, inv_zpow, zpow_neg]
  rw [eval_formula (inv_ne_zero hz), eval_formula hz, symm, two_mul, pow_add, pow_add,
    inv_pow]
  field_simp
  ring

private lemma multiplicity (p : Polynomial ℂ) (hp : p ≠ 0) (k : ℕ)
    (h : ∀ w : ℂ, w ≠ 0 → w ^ k * p.eval w⁻¹ = p.eval w) {z : ℂ} (hz : z ≠ 0) :
    p.rootMultiplicity z⁻¹ = p.rootMultiplicity z := by
  let f := fun w : ℂ => p.eval w
  let g := fun w : ℂ => w⁻¹
  let u := fun w : ℂ => w ^ k
  have hg : AnalyticAt ℂ g z := analyticAt_id.inv hz
  have hd : deriv g z ≠ 0 := by simp [g, deriv_inv, hz]
  have hu : AnalyticAt ℂ u z := analyticAt_id.pow _
  have hf : AnalyticAt ℂ f (g z) := p.differentiable.analyticAt _
  have he : u * (f ∘ g) =ᶠ[𝓝 z] f := by
    filter_upwards [eventually_ne_nhds hz] with w hw using h w hw
  have ho := analyticOrderAt_congr he
  rw [analyticOrderAt_mul hu (hf.comp hg), hu.analyticOrderAt_eq_zero.mpr (pow_ne_zero k hz),
    zero_add, analyticOrderAt_comp_of_deriv_ne_zero hg hd] at ho
  have ep (w : ℂ) : analyticOrderAt f w = (p.rootMultiplicity w : ℕ∞) :=
    D12Complex.PolynomialMultiplicity.polynomial_order_eq_rootMultiplicity p hp w
  rw [ep, ep] at ho
  exact_mod_cast ho

private lemma disk_bound (p : Polynomial ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ w : ℂ, ‖w‖ = r → ‖p.eval w - 1‖ < 1) :
    ∀ z : ℂ, p.IsRoot z → r < ‖z‖ := by
  have hd : Differentiable ℂ (fun w => p.eval w - 1) :=
    p.differentiable.sub (differentiable_const _)
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_closedBall (x := (0 : ℂ)) (r := r)) (nonempty_closedBall.mpr hr.le)
    hd.diffContOnCl
  rw [frontier_closedBall _ hr.ne', mem_sphere, dist_zero_right] at hw
  intro z hz
  by_contra! hle
  have hm : ‖p.eval z - 1‖ ≤ ‖p.eval w - 1‖ :=
    hmax (subset_closure (mem_closedBall.mpr (by rwa [dist_zero_right] : dist z 0 ≤ r)))
  change p.eval z = 0 at hz
  simpa [hz] using hm.trans_lt (h w hw)

theorem separation : separation_type := by
  intro n r a _ hr _ ha hb
  let p := reciprocalPolynomial n a
  have lower : ∀ z : ℂ, p.IsRoot z → r < ‖z‖ := by
    apply disk_bound p hr
    intro w hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hr : 0 < ‖w‖)
    unfold p
    rw [eval_formula hw0, add_sub_cancel_right]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_pow, norm_pow, hw, two_mul, pow_add]
    have hpos := pow_pos hr n
    calc
      _ < r ^ n * r ^ n + r ^ n * ((r ^ n)⁻¹ - r ^ n) :=
        add_lt_add_right (mul_lt_mul_of_pos_left (hb w hw) hpos) _
      _ = 1 := by rw [mul_sub, mul_inv_cancel₀ hpos.ne']; ring
  intro z hz
  have hl := lower z hz
  have hz0 := norm_pos_iff.mp (hr.trans hl)
  have hi : p.IsRoot z⁻¹ :=
    (mul_eq_zero.mp ((reciprocal ha hz0).trans hz)).resolve_left (pow_ne_zero _ hz0)
  have hu := lower z⁻¹ hi
  rw [norm_inv] at hu
  have hp : p ≠ 0 := by
    intro he
    have h0 := lower 0 (by simp [he, Polynomial.IsRoot])
    rw [norm_zero] at h0
    exact hr.asymm h0
  exact ⟨hl, (lt_inv_comm₀ (hr.trans hl) hr).mpr hu, hi,
    multiplicity p hp (2*n) (fun _ hw => reciprocal ha hw) hz0⟩

end FourVolumeAnalysis.AN04.C02_05
