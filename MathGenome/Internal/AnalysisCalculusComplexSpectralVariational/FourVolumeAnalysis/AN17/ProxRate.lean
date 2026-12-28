import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ProxRate
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D04_01

open Filter Topology
open VariationalNotes.ConvexAnalysis (proximalMap_characterization)
namespace FourVolumeAnalysis.AN17
universe u

private lemma secant_limit (r s d c : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → r + (d + (1-t)*c) ≤ s) :
    r + (d + c) ≤ s := by
  have ht : Continuous (fun t : ℝ => r + (d + (1-t)*c)) := by fun_prop
  have hu := ht.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have hl : r + (d + (1-(0:ℝ))*c) ≤ s := by
    apply le_of_tendsto hu
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with t ht ht' using h t ht (le_of_lt ht')
  simpa using hl

private lemma segment_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (t : ℝ) :
    ‖(1-t) • u + t • v‖ ^ 2 =
      (1-t)*‖u‖^2 + t*‖v‖^2 - t*(1-t)*‖u-v‖^2 := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v u]
  simp only [real_inner_self_eq_norm_sq]
  ring

theorem strong_support : Specs.strong_support.{u} := by
  intro H _ _ _ f μ _ hc u a ha v
  obtain ⟨r, hr, hs⟩ := ha
  change f u = (r : WithTop ℝ) at hr
  change ∀ z, ((r + inner ℝ a (z-u) : ℝ) : WithTop ℝ) ≤ f z at hs
  by_cases hv : f v = ⊤
  · rw [hv]; exact le_top
  obtain ⟨s, es⟩ := WithTop.ne_top_iff_exists.mp hv
  rw [hr, ← es, ← WithTop.coe_add, WithTop.coe_le_coe]
  apply secant_limit
  intro t ht ht'
  let z := (1-t) • u + t • v
  have he := hc (x := (u, r + -(μ/2 * ‖u‖^2))) (y := (v, s + -(μ/2 * ‖v‖^2)))
    (by change f u + _ ≤ _; rw [hr]; exact le_of_eq (WithTop.coe_add ..).symm)
    (by change f v + _ ≤ _; rw [← es]; exact le_of_eq (WithTop.coe_add ..).symm)
    (sub_nonneg.mpr ht') ht.le (by ring)
  change f z + ((-(μ/2 * ‖z‖^2) : ℝ) : WithTop ℝ) ≤
    (((1-t)*(r + -(μ/2 * ‖u‖^2)) + t*(s + -(μ/2 * ‖v‖^2)) : ℝ) : WithTop ℝ) at he
  have hb := (add_le_add_left (hs z) _).trans he
  rw [← WithTop.coe_add, WithTop.coe_le_coe] at hb
  have hz : z - u = t • (v-u) := by
    dsimp [z]
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hz, real_inner_smul_right, show ‖z‖^2 = _ from segment_norm u v t] at hb
  apply le_of_mul_le_mul_left _ ht
  linarith only [hb]

theorem strong_support_monotone : Specs.strong_support_monotone.{u} := by
  intro H _ _ _ f μ hμ hc u a v b ha hb
  have h₁ := strong_support f μ hμ hc u a ha v
  have h₂ := strong_support f μ hμ hc v b hb u
  obtain ⟨r, hr, _⟩ := ha
  obtain ⟨s, hs, _⟩ := hb
  change f u = (r : WithTop ℝ) at hr
  change f v = (s : WithTop ℝ) at hs
  rw [hr, hs, ← WithTop.coe_add, WithTop.coe_le_coe, ← neg_sub u v, inner_neg_right] at h₁
  rw [hr, hs, ← WithTop.coe_add, WithTop.coe_le_coe, norm_sub_rev] at h₂
  rw [inner_sub_left]
  linarith

theorem proximal_contraction : Specs.proximal_contraction.{u} := by
  intro H _ _ _ f hp hc hl μ hμ hsc h hh x y
  let p := proximalMap f h x
  let q := proximalMap f h y
  have hm := strong_support_monotone f μ hμ hsc p (h⁻¹ • (x-p)) q (h⁻¹ • (y-q))
    ((proximalMap_characterization f hp hc hl h hh x p).mp rfl)
    ((proximalMap_characterization f hp hc hl h hh y q).mp rfl)
  rw [← smul_sub, show (x-p)-(y-q) = (x-y)-(p-q) by abel,
    real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
    le_inv_mul_iff₀ hh] at hm
  change ‖p-q‖ ≤ (1+h*μ)⁻¹ * ‖x-y‖
  rw [le_inv_mul_iff₀ (by positivity : 0 < 1+h*μ)]
  rcases (norm_nonneg (p-q)).eq_or_lt with hz | hz
  · rw [← hz, mul_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_right _ hz
  linarith only [hm, real_inner_le_norm (x-y) (p-q)]

theorem proximal_rate : Specs.proximal_rate.{u} := by
  intro H _ _ _ f hp hc hl μ hμ hsc h hh s hs
  have fixed : ∀ t, (∀ z, f t ≤ f z) → proximalMap f h t = t := by
    intro t ht
    apply Eq.symm
    apply (proximalMap_characterization f hp hc hl h hh t t).mpr
    obtain ⟨w, hw⟩ := hp
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (lt_of_le_of_lt (ht w) hw).ne
    refine ⟨r, hr.symm, fun z => ?_⟩
    simpa only [sub_self, smul_zero, map_zero, zero_apply, add_zero, hr]
      using (show f t ≤ f z from ht z)
  have step (y : H) : ‖proximalMap f h y - s‖ ≤ (1+h*μ)⁻¹ * ‖y-s‖ := by
    simpa only [fixed s hs] using proximal_contraction f hp hc hl μ hμ hsc h hh y s
  constructor
  · intro t ht
    have hle := step t
    rw [fixed t ht, le_inv_mul_iff₀ (by positivity : 0 < 1+h*μ)] at hle
    by_contra hne
    have hd : 0 < ‖t-s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith only [hle, mul_pos (mul_pos hh hμ) hd]
  · intro x hx n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hx, pow_succ', mul_assoc]
      exact (step _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

end FourVolumeAnalysis.AN17
