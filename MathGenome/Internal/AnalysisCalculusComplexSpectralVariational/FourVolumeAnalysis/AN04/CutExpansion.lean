import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CutExpansion
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C01_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C01_05
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Filter Metric Set D12Complex Asymptotics
open scoped Topology
open Specs.FourVolumeAnalysis.AN04.CutExpansion
namespace FourVolumeAnalysis.AN04.CutExpansion
noncomputable section

private lemma remove {E : Set ℂ} {G : ℂ → ℂ} (hc : IsCompact E)
    (hg : HolomorphicOn Eᶜ G)
    (ho : (fun z => G z - z⁻¹) =O[cocompact ℂ] (fun z : ℂ => (z⁻¹)^2)) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ s ≠ 0, H s = (G s⁻¹ - s) / s^2 := by
  let f := fun s : ℂ => (G s⁻¹ - s) / s^2
  have ht : Tendsto (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  have hd : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f s := by
    filter_upwards [ht.eventually (show ∀ᶠ z in cocompact ℂ, z ∈ Eᶜ from hc.compl_mem_cocompact),
      self_mem_nhdsWithin] with s hs hn
    change s ≠ 0 at hn
    have h := (hg.2 _ hs).comp s (differentiableAt_id.inv hn)
    exact (h.sub differentiableAt_id).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hn)
  obtain ⟨K, _, hk⟩ := ho.exists_pos
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) (fun s => ‖f s - f 0‖) := by
    refine ⟨K, ?_⟩
    change ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖f s - f 0‖ ≤ K
    filter_upwards [ht.eventually hk.bound, self_mem_nhdsWithin] with s hs hn
    change s ≠ 0 at hn
    simp [f]
    simp only [inv_inv] at hs
    exact (div_le_iff₀ (by positivity : 0 < ‖s‖ ^ 2)).mpr (by simpa using hs)
  have hl := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd hb
  refine ⟨Function.update f 0 (limUnder (𝓝[≠] 0) f),
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.mpr hl), fun s hs => Function.update_of_ne hs _ _⟩
  filter_upwards [hd, self_mem_nhdsWithin] with s hs hn
  apply hs.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds (show s ≠ 0 from hn)] with t ht
  exact Function.update_of_ne ht _ _

private lemma jet {f H : ℂ → ℂ} (h : AnalyticAt ℂ H 0)
    (he : f =ᶠ[𝓝 0] (fun s => s + s^2 * H s)) :
    AnalyticAt ℂ f 0 ∧ Taylor.coefficients f 0 1 = 1 ∧ Taylor.coefficients f 0 2 = H 0 := by
  have hp : AnalyticAt ℂ (fun s : ℂ => s^2) 0 := analyticAt_id.pow 2
  change f =ᶠ[𝓝 0] id + (fun s : ℂ => s^2) * H at he
  refine ⟨(analyticAt_id.add (hp.mul h)).congr he.symm, ?_, ?_⟩ <;>
    unfold Taylor.coefficients <;>
    rw [he.iteratedDeriv_eq, iteratedDeriv_add contDiffAt_id (hp.mul h).contDiffAt,
      iteratedDeriv_mul hp.contDiffAt h.contDiffAt] <;>
    norm_num [Finset.sum_range_succ, iteratedDeriv_fun_pow_zero, iteratedDeriv_id, Nat.factorial]

private lemma shift {G H : ℂ → ℂ} (h : AnalyticAt ℂ H 0)
    (he : ∀ s ≠ 0, H s = (G s⁻¹ - s) / s^2) (w : ℂ) :
    AnalyticAt ℂ (chart G w) 0 ∧ Taylor.coefficients (chart G w) 0 1 = 1 ∧
    Taylor.coefficients (chart G w) 0 2 = H 0 - w := by
  let d := fun s : ℂ => 1 + w * s
  have hd : AnalyticAt ℂ d 0 := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hn : d 0 ≠ 0 := by simp [d]
  have ht : AnalyticAt ℂ (fun s => s / d s) 0 := analyticAt_id.div hd hn
  have hh : AnalyticAt ℂ (fun s => H (s / d s)) 0 :=
    (show AnalyticAt ℂ H ((0 : ℂ) / d 0) by simpa using h).comp (f := fun s => s / d s) ht
  let J := fun s => H (s / d s) / d s ^ 2 - w / d s
  have hj : AnalyticAt ℂ J 0 :=
    (hh.div (hd.pow 2) (pow_ne_zero 2 hn)).sub (analyticAt_const.div hd hn)
  have hj0 : J 0 = H 0 - w := by simp [J, d]
  rw [← hj0]
  apply jet hj
  filter_upwards [hd.continuousAt.eventually_ne hn] with s hs
  by_cases hz : s = 0
  · simp [chart, hz]
  have hi : (s / d s)⁻¹ = w + s⁻¹ := by
    rw [inv_div]
    unfold d
    field_simp
    ring
  simp only [chart, hz, ↓reduceIte, J, he _ (div_ne_zero hz hs), hi]
  field_simp
  unfold d
  ring

private lemma outside {δ : ℝ} {a w s : ℂ} (hδ : 0 < δ)
    (hw : w ∈ ball a (2 * δ)) (hs : s ∈ ball (0 : ℂ) (1 / (5 * δ))) (hn : s ≠ 0) :
    w + s⁻¹ ∉ closedBall a (2 * δ) := by
  rw [mem_ball, dist_zero_right] at hs
  have hi : 5 * δ < ‖s⁻¹‖ := by
    rw [norm_inv, ← one_div, lt_div_iff₀ (norm_pos_iff.mpr hn), mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hs
  intro h
  have ht := dist_triangle (w + s⁻¹) a w
  rw [dist_eq_norm, add_sub_cancel_left, dist_comm a w] at ht
  linarith [mem_closedBall.mp h, mem_ball.mp hw]

private lemma tail {c : ℕ → ℂ} {s v : ℂ} {B D : ℝ}
    (h : HasSum (fun n => c n * s^n) v)
    (hc : ∀ n, ‖c n‖ ≤ B * D^n) (hd : 0 ≤ D)
    (hq : D * ‖s‖ ≤ 1/2) (k : ℕ) :
    ‖v - ∑ i ∈ Finset.range k, c i * s^i‖ ≤ B * (D * ‖s‖)^k * 2 := by
  have hb : 0 ≤ B := le_trans (norm_nonneg _) (by simpa using hc 0)
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).mul_left (B * (D * ‖s‖)^k)
  norm_num at hg
  apply ((hasSum_nat_add_iff' k).mpr h).norm_le_of_bounded hg
  intro i
  rw [norm_mul, norm_pow]
  calc
    _ ≤ B * D^(i+k) * ‖s‖^(i+k) := mul_le_mul_of_nonneg_right (hc _) (by positivity)
    _ = B * (D * ‖s‖)^k * (D * ‖s‖)^i := by rw [mul_assoc B, ← mul_pow, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) (by positivity)

private lemma errors {c : ℕ → ℂ} {s v : ℂ} {B δ R C : ℝ}
    (hδ : 0 < δ) (hr : 20 * δ ≤ R) (hs : ‖s‖ = R⁻¹)
    (h : HasSum (fun n => c n * s^n) v)
    (hc : ∀ n, ‖c n‖ ≤ B / δ * (10 * δ)^n)
    (h0 : c 0 = 0) (h1 : c 1 = 1)
    (ha : 2000 * B ≤ C) (hb : 200 * B * (20 * B + 1) ≤ C) :
    ‖v - s - c 2 * s^2‖ ≤ C * δ^2 / R^3 ∧
    ‖v ^ 2 - s^2‖ ≤ C * δ / R^3 := by
  have hp : 0 < R := by linarith
  have hq : 10 * δ * ‖s‖ ≤ 1/2 := by
    rw [hs, ← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  have ht := tail h hc (by positivity) hq
  have ht1 := ht 1
  have ht2 := ht 2
  have ht3 := ht 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h0, h1,
    zero_mul, zero_add, pow_one, one_mul, sub_zero, hs] at ht1 ht2 ht3
  constructor
  · rw [sub_sub]
    refine ht3.trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (sq_nonneg δ)) (by positivity : 0 ≤ R^3)))
    field_simp
    ring
  · rw [sq_sub_sq, norm_mul, mul_comm ‖v + s‖]
    have hplus := (norm_add_le v s).trans (add_le_add ht1 (le_of_eq hs))
    refine (mul_le_mul ht2 hplus (norm_nonneg _) ((norm_nonneg _).trans ht2)).trans ?_
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb hδ.le) (by positivity : 0 ≤ R^3))
    field_simp
    ring

private lemma series {δ B : ℝ} {f : ℂ → ℂ} (hδ : 0 < δ)
    (hf : HolomorphicOn (ball 0 (1 / (5 * δ))) f)
    (hb : ∀ s ∈ sphere (0 : ℂ) (1 / (10 * δ)), ‖f s‖ ≤ B / δ) :
    (∀ s ∈ ball (0 : ℂ) (1 / (10 * δ)),
      HasSum (fun n => Taylor.coefficients f 0 n * s^n) (f s)) ∧
    (∀ n : ℕ, ‖Taylor.coefficients f 0 n‖ ≤ B / δ * (10 * δ)^n) := by
  have hp : 0 < 1 / (10 * δ) := by positivity
  have hlt : 1 / (10 * δ) < 1 / (5 * δ) := by
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  constructor
  · intro s hs
    have he : ENNReal.ofReal (1 / (10 * δ)) ≤
        infEDist (0 : ℂ) (ball 0 (1 / (5 * δ)))ᶜ := by
      apply le_infEDist.mpr
      intro y hy
      rw [edist_dist, dist_comm]
      exact ENNReal.ofReal_le_ofReal (hlt.le.trans (le_of_not_gt fun h => hy (mem_ball.mpr h)))
    rw [← eball_ofReal] at hs
    simpa using (C01_05.taylor _ f 0 hf (mem_ball_self (hp.trans hlt))).2.2 s
      (eball_subset_eball he hs)
  · obtain ⟨b, hbs, _, h⟩ := C01_03.cauchyEstimate _ _ _ f hp hf
      (closedBall_subset_ball hlt)
    intro n
    have hn : 0 < (n.factorial : ℝ) := by positivity
    rw [Taylor.coefficients, norm_div, Complex.norm_natCast, div_le_iff₀ hn]
    refine (h n).trans ?_
    refine (mul_le_mul_of_nonneg_left (hb b hbs) (by positivity :
      0 ≤ (n.factorial : ℝ) / (1 / (10 * δ))^n)).trans ?_
    rw [one_div, inv_pow, div_inv_eq_mul]
    exact le_of_eq (by ring)

theorem expansion : Specs.FourVolumeAnalysis.AN04.CutExpansion.expansion := by
  intro B
  let C := max 1 (max (2000 * B) (200 * B * (20 * B + 1)))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro δ a E G hδ hc hsub hg hb ho
  obtain ⟨H, hh, he⟩ := remove hc hg ho
  obtain ⟨ha, h1, h2⟩ := shift hh he 0
  dsimp only
  refine ⟨⟨ha, h1⟩, ?_⟩
  intro w hw
  obtain ⟨hw0, hw1, hw2⟩ := shift hh he w
  have hf : HolomorphicOn (ball 0 (1 / (5 * δ))) (chart G w) := by
    refine ⟨isOpen_ball, ?_⟩
    intro s hs
    by_cases hn : s = 0
    · subst s
      exact hw0.differentiableAt
    have hd : DifferentiableAt ℂ (fun t : ℂ => w + t⁻¹) s :=
      (differentiableAt_id.inv hn).const_add w
    have hmem : w + s⁻¹ ∈ Eᶜ := fun h => outside hδ hw hs hn (hsub h)
    apply ((hg.2 _ hmem).comp (f := fun t : ℂ => w + t⁻¹) s hd).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hn] with t ht
    simp [chart, ht]
  have hlt : 1 / (10 * δ) < 1 / (5 * δ) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hbound : ∀ s ∈ sphere (0 : ℂ) (1 / (10 * δ)), ‖chart G w s‖ ≤ B / δ := by
    intro s hs
    have hs' := mem_sphere.mp hs
    have hn : s ≠ 0 := by
      intro h
      rw [h, dist_self] at hs'
      exact (by positivity : 0 < 1 / (10 * δ)).ne hs'
    have hd := outside hδ hw (mem_ball.mpr (hs'.trans_lt hlt)) hn
    simpa [chart, hn] using hb (w + s⁻¹) (fun h => hd (hsub h))
  obtain ⟨hsum, hcoeff⟩ := series hδ hf hbound
  refine ⟨hf, hw1, hsum, hcoeff, by rw [hw2, h2, sub_zero], ?_, ?_⟩
  · refine (hcoeff 2).trans (le_of_eq ?_)
    field_simp
    ring
  intro z hz
  have hp : 0 < ‖z - w‖ := by linarith
  have hn := norm_pos_iff.mp hp
  have hs : (z - w)⁻¹ ∈ ball (0 : ℂ) (1 / (10 * δ)) := by
    rw [mem_ball, dist_zero_right, norm_inv, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have ht := hsum _ hs
  have hv : chart G w (z - w)⁻¹ = G z := by simp [chart, hn]
  rw [hv] at ht
  exact errors hδ hz (norm_inv _) ht hcoeff (by simp [Taylor.coefficients, chart]) hw1
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))

end
end FourVolumeAnalysis.AN04.CutExpansion
