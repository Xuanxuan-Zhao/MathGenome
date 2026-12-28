import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.LimitingClarke
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

open Filter Topology
open scoped RealInnerProductSpace

noncomputable section
namespace FourVolumeAnalysis.AN17.LimitingClarke

local notation "V" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}
variable (U : Set (V n)) (hU : IsOpen U) (f : (V n) → ℝ)
  (hf : LocallyLipschitzOn U f) (x : (V n)) (hx : x ∈ U) (d : (V n))

private def steps (U : Set (V n)) (d : (V n)) :=
  {z : (V n) × ℝ | 0 < z.2 ∧ z.1 ∈ U ∧ z.1 + z.2 • d ∈ U}

private def slope (f : (V n) → ℝ) (d : (V n)) (z : (V n) × ℝ) :=
  (f (z.1 + z.2 • d) - f z.1) / z.2

private theorem ray :
    Tendsto (fun t : ℝ => t • d) (𝓝[>] 0) (𝓝 (0 : (V n))) := by
  simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).smul
    (tendsto_const_nhds (x := d))

include hU hx in
private theorem raySteps :
    Tendsto (fun t : ℝ => (x,t)) (𝓝[>] 0) (𝓝[steps U d] (x, (0 : ℝ))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
  have h : Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (ray d)
  filter_upwards [self_mem_nhdsWithin, h (hU.mem_nhds hx)] with t ht hu
  exact ⟨ht, hx, hu⟩

include hU hf hx in
private theorem bounds :
    (𝓝[steps U d] (x, (0 : ℝ))).IsBoundedUnder (· ≤ ·) (slope f d) ∧
    (𝓝[steps U d] (x, (0 : ℝ))).IsCoboundedUnder (· ≤ ·) (slope f d) := by
  have := (raySteps U hU x hx d).neBot
  obtain ⟨K, s, hs, hK⟩ := hf hx
  rw [hU.nhdsWithin_eq hx] at hs
  have h₁ : Tendsto Prod.fst (𝓝 (x, (0 : ℝ))) (𝓝 x) := continuous_fst.tendsto _
  have h₂ : Tendsto (fun z : (V n) × ℝ => z.1 + z.2 • d) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
    simpa [Pi.add_def, Pi.smul_def] using (continuous_fst.add (continuous_snd.smul (continuous_const (y := d)))).tendsto (x, (0 : ℝ))
  have ev : ∀ᶠ z in 𝓝[steps U d] (x, (0 : ℝ)), |slope f d z| ≤ K * ‖d‖ := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h₁ hs, h₂ hs] with z hz hw hz'
    have ht : 0 < z.2 := hz'.1
    have h := hK.dist_le_mul _ hw _ hz
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht] at h
    rw [slope, abs_div, abs_of_pos ht, div_le_iff₀ ht]
    exact h.trans_eq (by ac_rfl)
  refine ⟨⟨(K : ℝ) * ‖d‖, ?_⟩, IsBoundedUnder.isCoboundedUnder_le ⟨-((K : ℝ) * ‖d‖), ?_⟩⟩
  · exact ev.mono fun _ h => (abs_le.mp h).2
  · exact ev.mono fun _ h => (abs_le.mp h).1

theorem upperSemicontinuous_clarkeDerivative :
    UpperSemicontinuous (fun y : U => clarkeDerivative U hU f hf y y.property d) := by
  intro y b hb
  obtain ⟨c, hc, hcb⟩ := exists_between hb
  have ev := eventually_lt_of_limsup_lt
    (show limsup (slope f d) (𝓝[steps U d] (y.val, (0 : ℝ))) < c from hc)
    (bounds U hU f hf y y.property d).1
  have ht : Tendsto (fun z : U => (z.val, (0 : ℝ))) (𝓝 y) (𝓝 (y.val, (0 : ℝ))) :=
    (continuous_subtype_val.tendsto y).prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (eventually_nhds_nhdsWithin.mpr ev)] with z hz
  exact lt_of_le_of_lt (limsup_le_of_le (bounds U hU f hf z z.property d).2
    (hz.mono fun _ h => h.le)) hcb

theorem regular_subset_clarke :
    regularSubdiff U hU (fun y => (f y : EReal)) x ⊆ clarkeSubdiff U hU f hf x hx := by
  intro p hp d
  apply le_limsup_of_le (bounds U hU f hf x hx d).1
  intro b hb
  have hev := (raySteps U hU x hx d).eventually hb
  by_cases hd : d = 0
  · obtain ⟨t, ht⟩ := hev.exists
    simpa [hd, slope] using ht
  have hn := norm_pos_iff.mpr hd
  by_contra! h
  let r := (b - ⟪p, d⟫) / ‖d‖
  have hr : (r : EReal) < 0 := by
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact div_neg_of_neg_of_pos (sub_neg.mpr h) hn
  have low := eventually_lt_of_lt_liminf (hr.trans_le hp.2.2.2)
  have hs := (ray d).eventually (eventually_nhdsWithin_iff.mp low)
  have hu := (raySteps U hU x hx d).eventually self_mem_nhdsWithin
  obtain ⟨t, ht, hl, hz⟩ := (hev.and (hs.and hu)).exists
  have ht' : 0 < t := hz.1
  specialize hl ⟨smul_ne_zero ht'.ne' hd, hz.2.2⟩
  rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_lt_coe_iff,
    inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht',
    lt_div_iff₀ (mul_pos ht' hn)] at hl
  have he : r * (t * ‖d‖) = t * (b - ⟪p, d⟫) := by
    rw [mul_left_comm, show r * ‖d‖ = _ from div_mul_cancel₀ _ hn.ne']
  rw [he] at hl
  unfold slope at ht
  have hh := (div_le_iff₀ ht').mp ht
  linarith

theorem limiting_subset_clarke :
    limitingSubdiff U hU (fun y => (f y : EReal)) x ⊆ clarkeSubdiff U hU f hf x hx := by
  rintro p ⟨_, _, _, a, q, hq, ha, _, hqp⟩ d
  let y : ℕ → U := fun j => ⟨a j, (hq j).1⟩
  have hy : Tendsto y atTop (𝓝 (⟨x,hx⟩ : U)) := tendsto_subtype_rng.mpr ha
  by_contra! h
  obtain ⟨c, hc, hcp⟩ := exists_between h
  have hu := hy.eventually (upperSemicontinuous_clarkeDerivative U hU f hf d ⟨x,hx⟩ c hc)
  have hl := (hqp.inner (tendsto_const_nhds (x := d))).eventually (lt_mem_nhds hcp)
  obtain ⟨j, hj, hj'⟩ := (hu.and hl).exists
  exact (not_lt_of_ge (regular_subset_clarke U hU f hf (a j) (hq j).1 (hq j) d))
    (lt_trans hj hj')

end FourVolumeAnalysis.AN17.LimitingClarke
