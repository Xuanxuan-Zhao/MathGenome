import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CutRoot
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C01_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C03_02
import Mathlib.Analysis.Asymptotics.Lemmas

open Filter Topology Asymptotics Bornology D12Complex
namespace FourVolumeAnalysis.AN04.CutRoot
noncomputable section
variable {a b z : ℂ} {E : Set ℂ} {δ : ℝ}

private lemma period (hc : IsConnected E) (ha : a ∈ E) (hb : b ∈ E)
    (γ : PiecewiseC1Path) (ht : γ.trace ⊆ Eᶜ) (hγ : γ.IsClosed) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    γ.integral (fun z => deriv (fun t => (t-a)/(t-b)) z / ((z-a)/(z-b))) = 0 := by
  classical
  let Γ : IntegralCycle := ⟨Finsupp.single γ 1, by
    simpa [IntegralChain.IsCycle, Finsupp.support_single] using hγ⟩
  have ht' : Γ.chain.trace = γ.trace := by
    ext
    simp [Γ, IntegralCycle.chain, IntegralChain.trace, Finsupp.support_single]
  have he : E ⊆ Γ.traceᶜ := fun x hx h => ht (ht' ▸ (show x ∈ Γ.chain.trace from h)) hx
  have hi := IndexProperties.cycle_index_constant_on_component Γ a (he ha)
    (hc.2.subset_connectedComponentIn ha he hb)
  rw [C01_04.index_eq_integral Γ b (he hb), C01_04.index_eq_integral Γ a (he ha)] at hi
  have hs (f : ℂ → ℂ) : γ.integral f = Γ.chain.integral f := by
    simp [Γ, IntegralCycle.chain, IntegralChain.integral, Finsupp.sum_single_index]
  rw [hs, FiniteCycleCauchy.chain_integral_congr Γ.chain (g := fun z => 1/(z-a) - 1/(z-b)) ?_,
    FiniteCycleCauchy.chain_integral_sub Γ.chain _ _
      (Γ.chain.reciprocal_continuousOn_trace a (he ha))
      (Γ.chain.reciprocal_continuousOn_trace b (he hb)), mul_sub]
  · exact sub_eq_zero.mpr hi.symm
  intro x hx
  have xa : x - a ≠ 0 := sub_ne_zero.mpr (fun h => he ha (h ▸ hx))
  have xb : x - b ≠ 0 := sub_ne_zero.mpr (fun h => he hb (h ▸ hx))
  dsimp
  erw [(((hasDerivAt_id' x).sub_const a).div ((hasDerivAt_id' x).sub_const b) xb).deriv]
  field_simp

private lemma roots (hk : IsCompact E) (hc : IsConnected E) (ha : a ∈ E) (hb : b ∈ E) :
    ∃ w : ℂ → ℂ, DifferentiableOn ℂ w Eᶜ ∧
      ∀ z ∈ Eᶜ, w z ^ 2 = (z-a)/(z-b) := by
  classical
  let P (U : Set ℂ) (w : ℂ → ℂ) := HolomorphicOn U w ∧ ∀ z ∈ U, w z ^ 2 = (z-a)/(z-b)
  have aux (U : Set ℂ) : ∃ w, IsDomain U → U ⊆ Eᶜ → P U w := by
    by_cases hu : IsDomain U ∧ U ⊆ Eᶜ
    · have hn {x : ℂ} (hx : x ∈ U) {c : ℂ} (h : c ∈ E) : x-c ≠ 0 :=
        sub_ne_zero.mpr fun e => hu.2 hx (e.symm ▸ h)
      obtain ⟨w, hw⟩ := (C03_02.root_criterion U (fun z => (z-a)/(z-b)) 2 hu.1
        ⟨hu.1.2.1, fun x hx => (differentiableAt_id.sub_const a).div
          (differentiableAt_id.sub_const b) (hn hx hb)⟩
        (fun x hx => div_ne_zero (hn hx ha) (hn hx hb)) (by decide)).mpr
        (fun γ ht hγ => ⟨0, by simpa using period hc ha hb γ (ht.trans hu.2) hγ⟩)
      exact ⟨w, fun _ _ => hw⟩
    exact ⟨0, fun h s => (hu ⟨h,s⟩).elim⟩
  choose f hf using aux
  have h (x : ℂ) (hx : x ∈ Eᶜ) : P (connectedComponentIn Eᶜ x) (f (connectedComponentIn Eᶜ x)) :=
    hf _ ⟨⟨x, mem_connectedComponentIn hx⟩, hk.isClosed.isOpen_compl.connectedComponentIn,
      isPreconnected_connectedComponentIn⟩ (connectedComponentIn_subset _ _)
  refine ⟨fun z => f (connectedComponentIn Eᶜ z) z, fun x hx => ?_,
    fun x hx => (h x hx).2 x (mem_connectedComponentIn hx)⟩
  apply DifferentiableAt.differentiableWithinAt
  apply ((h x hx).1.2 x (mem_connectedComponentIn hx)).congr_of_eventuallyEq
  filter_upwards [(h x hx).1.1.mem_nhds (mem_connectedComponentIn hx)] with y hy
  simp only [connectedComponentIn_eq hy]

private lemma exterior (a : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected {z : ℂ | r < ‖z - a‖} := by
  let H : Set ℂ := {z | Real.log r < z.re}
  have hc : Convex ℝ H := (convex_Ioi (Real.log r)).linear_preimage Complex.reLm
  have he : (fun z => Complex.exp z + a) '' H = {z : ℂ | r < ‖z - a‖} := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [Set.mem_ofPred_eq, add_sub_cancel_right, Complex.norm_exp]
      exact (Real.log_lt_iff_lt_exp hr).mp hu
    · intro hz
      refine ⟨Complex.log (z-a), ?_, by dsimp; rw [Complex.exp_log (norm_pos_iff.mp (hr.trans hz)), sub_add_cancel]⟩
      change Real.log r < (Complex.log (z-a)).re
      rw [Complex.log_re]
      exact Real.log_lt_log hr hz
  rw [← he]
  exact hc.isPreconnected.image _ (Complex.continuous_exp.add continuous_const).continuousOn

private lemma product {u : ℂ} (h : u^2 = (z-a)/(z-b)) (hz : z-b ≠ 0) :
    (u-1)*(u+1) = (b-a)/(z-b) := by
  rw [show (u-1)*(u+1) = u^2-1 by ring, h]
  field_simp
  ring

private lemma far_mem (hd : 0 < δ) (he : E ⊆ Metric.closedBall a (2*δ))
    (hz : 6*δ < ‖z-a‖) : z ∈ Eᶜ := by
  intro h
  have := Metric.mem_closedBall.mp (he h)
  rw [dist_eq_norm] at this
  linarith

private lemma normalize (hd : 0 < δ) (hk : IsCompact E) (hc : IsConnected E)
    (he : E ⊆ Metric.closedBall a (2*δ)) (ha : a ∈ E) (hb : b ∈ E) (hab : ‖b-a‖ = 2*δ) :
    ∃ w : ℂ → ℂ, DifferentiableOn ℂ w Eᶜ ∧
      (∀ z ∈ Eᶜ, w z ^ 2 = (z-a)/(z-b)) ∧ ∀ z, 6*δ < ‖z-a‖ → 0 < (w z).re := by
  obtain ⟨w,hw,hs⟩ := roots hk hc ha hb
  let S := {z : ℂ | 6*δ < ‖z-a‖}
  have hn (z : ℂ) (hz : z ∈ S) : (w z).re ≠ 0 := by
    change 6*δ < ‖z-a‖ at hz
    have ht := norm_sub_le_norm_sub_add_norm_sub z b a
    have hl : ‖b-a‖ < ‖z-b‖ := by linarith
    have hp := product (hs z (far_mem hd he hz)) (norm_pos_iff.mp ((norm_nonneg _).trans_lt hl))
    have hlt : ‖(w z-1)*(w z+1)‖ < 1 := by
      rw [hp,norm_div]
      exact (div_lt_one ((norm_nonneg _).trans_lt hl)).mpr hl
    intro h
    have hh := (Complex.abs_re_le_norm ((w z-1)*(w z+1))).trans_lt hlt
    simp [Complex.mul_re,h] at hh
    nlinarith [neg_le_abs (-1 - (w z).im * (w z).im)]
  by_cases hp : ∃ z ∈ S, 0 < (w z).re
  · obtain ⟨x,hx,hp⟩ := hp
    refine ⟨w,hw,hs,fun z hz => ?_⟩
    by_contra! hnz
    have hcon : ContinuousOn (fun z => (w z).re) S :=
      Complex.continuous_re.comp_continuousOn (hw.continuousOn.mono (fun _ h => far_mem hd he h))
    obtain ⟨u,hu,hu0⟩ := (exterior a (show 0 < 6*δ by positivity)).intermediate_value
      (show z ∈ S from hz) hx hcon (show (0 : ℝ) ∈ Set.Icc (w z).re (w x).re from ⟨hnz,hp.le⟩)
    exact hn u hu hu0
  refine ⟨-w,hw.neg,fun z hz => by simpa using hs z hz,fun z hz => ?_⟩
  have hl := lt_of_le_of_ne (le_of_not_gt (fun h => hp ⟨z,hz,h⟩)) (hn z hz)
  simpa using hl

private lemma far_eventually (a : ℂ) (δ : ℝ) :
    ∀ᶠ z in cobounded ℂ, 6*δ < ‖z-a‖ := by
  simpa only [dist_eq_norm] using
    (Metric.tendsto_dist_right_cobounded_atTop a).eventually (eventually_gt_atTop (6*δ))

private lemma plus_far {u : ℂ} (hu : 0 < u.re) : 1 ≤ ‖u+1‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  simp [hu.le]

private lemma root_limit {w : ℂ → ℂ} (hd : 0 < δ) (he : E ⊆ Metric.closedBall a (2*δ))
    (hb : b ∈ E) (hs : ∀ z ∈ Eᶜ, w z ^ 2 = (z-a)/(z-b))
    (hp : ∀ z, 6*δ < ‖z-a‖ → 0 < (w z).re) :
    Tendsto w (cobounded ℂ) (𝓝 1) := by
  have ht : Tendsto (fun z => (b-a)/(z-b)) (cobounded ℂ) (𝓝 0) := by
    simpa [Function.comp_def,div_eq_mul_inv] using
      (tendsto_const_nhds (x := b-a)).mul (tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded b))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa only [norm_zero] using ht.norm : Tendsto (fun z => ‖(b-a)/(z-b)‖) _ _)
  filter_upwards [far_eventually a δ] with z hz
  have h := far_mem hd he hz
  rw [← product (hs z h) (sub_ne_zero.mpr fun e => h (e.symm ▸ hb)), norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (plus_far (hp z hz))

private def coeff (a b u : ℂ) :=
  ((b*u^2-a)/(u+1)) * (((3*b+a)*u + (b+3*a))/((b-a)*(u+1)^2))

private lemma remainder {u : ℂ} (hs : u^2 = (z-a)/(z-b))
    (hab : b-a ≠ 0) (hz : z-b ≠ 0) (hz0 : z ≠ 0) (hu : u+1 ≠ 0) :
    (4*(u-1)/((b-a)*(u+1)) - 1/z) / (1/z^2) = coeff a b u := by
  have h : z*(u-1) = (b*u^2-a)/(u+1) := by
    apply (eq_div_iff hu).mpr
    linear_combination (div_eq_iff hz |>.mp hs.symm) * (-1)
  have hg : z*(4*(u-1)/((b-a)*(u+1))) - 1 =
      (u-1)*(((3*b+a)*u + (b+3*a))/((b-a)*(u+1)^2)) := by
    rw [← mul_div_assoc, show z*(4*(u-1)) = 4*(z*(u-1)) by ring, h]
    field_simp
    ring
  unfold coeff
  rw [← h, mul_assoc, ← hg]
  field_simp

private lemma expansion {w : ℂ → ℂ} (hab : b-a ≠ 0)
    (hs : ∀ᶠ z in cobounded ℂ, w z ^ 2 = (z-a)/(z-b) ∧ z-b ≠ 0 ∧ w z+1 ≠ 0)
    (ht : Tendsto w (cobounded ℂ) (𝓝 1)) :
    (fun z => 4*(w z-1)/((b-a)*(w z+1)) - 1/z) =O[cobounded ℂ] (fun z : ℂ => 1/z^2) := by
  have hn : ∀ᶠ z in cobounded ℂ, z ≠ 0 :=
    (tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)).mono fun _ h => norm_pos_iff.mp h
  apply isBigO_of_div_tendsto_nhds _ (coeff a b 1)
  · have hu : ContinuousAt (coeff a b) 1 := by
      unfold coeff
      have : (1 : ℂ) + 1 ≠ 0 := by norm_num
      fun_prop (disch := simp [*])
    apply (hu.tendsto.comp ht).congr'
    filter_upwards [hn,hs] with z hz h
    exact (remainder h.1 hab h.2.1 hz h.2.2).symm
  · filter_upwards [hn] with z hz
    simp [hz]

private lemma minus_bound (u : ℂ) : ‖u-1‖ ≤ ‖u+1‖ + 2 := by
  simpa [sub_neg_eq_add, show (-1 : ℂ) - 1 = -2 by norm_num] using
    norm_sub_le_norm_sub_add_norm_sub u (-1) 1

private lemma plus_near {u : ℂ} (h : 1/4 ≤ ‖u^2-1‖) : 1/12 ≤ ‖u+1‖ := by
  rw [show u^2-1 = (u-1)*(u+1) by ring, norm_mul] at h
  by_contra! hl
  have h' : ‖u-1‖ ≤ 3 := by linarith [minus_bound u]
  linarith [mul_le_mul_of_nonneg_right h' (norm_nonneg (u+1))]

private lemma bound {u : ℂ} (hd : 0 < δ) (hab : ‖b-a‖ = 2*δ) (hu : 1/12 ≤ ‖u+1‖) :
    ‖4*(u-1)/((b-a)*(u+1))‖ ≤ 50/δ := by
  have hp : 0 < ‖u+1‖ := by linarith
  rw [norm_div,norm_mul,norm_mul,hab]
  norm_num
  field_simp
  linarith [minus_bound u]

theorem cutRoot :
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (δ : ℝ) (a b : ℂ) (E : Set ℂ),
    0 < δ → IsCompact E → IsConnected E → E ⊆ Metric.closedBall a (2 * δ) →
    a ∈ E → b ∈ E → ‖b - a‖ = 2 * δ →
    ∃ w G : ℂ → ℂ, DifferentiableOn ℂ w Eᶜ ∧
      (∀ z ∈ Eᶜ, w z ^ 2 = (z - a) / (z - b)) ∧
      Tendsto w (cobounded ℂ) (𝓝 1) ∧
      (∀ z, 6 * δ < ‖z - a‖ → 0 < (w z).re) ∧
      (∀ z ∈ Eᶜ, ‖z - a‖ ≤ 6 * δ → 1 / 4 ≤ ‖w z ^ 2 - 1‖) ∧
      (∀ z ∈ Eᶜ, 1 / 12 ≤ ‖w z + 1‖) ∧
      (∀ z, G z = 4 * (w z - 1) / ((b - a) * (w z + 1))) ∧
      DifferentiableOn ℂ G Eᶜ ∧ (∀ z ∈ Eᶜ, ‖G z‖ ≤ C₀ / δ) ∧
      (fun z => G z - 1 / z) =O[cobounded ℂ] (fun z : ℂ => 1 / z ^ 2)
    := by
  refine ⟨50, by norm_num, ?_⟩
  intro δ a b E hd hk hc he ha hb hab
  obtain ⟨w,hw,hs,hp⟩ := normalize hd hk hc he ha hb hab
  have ht := root_limit hd he hb hs hp
  have hn : b-a ≠ 0 := norm_pos_iff.mp (by rw [hab]; positivity)
  have hz (z : ℂ) (h : z ∈ Eᶜ) : z-b ≠ 0 := sub_ne_zero.mpr fun e => h (e.symm ▸ hb)
  have near (z : ℂ) (h : z ∈ Eᶜ) (hl : ‖z-a‖ ≤ 6*δ) : 1/4 ≤ ‖w z ^ 2 - 1‖ := by
    rw [show w z ^ 2 - 1 = (w z-1)*(w z+1) by ring, product (hs z h) (hz z h), norm_div, hab]
    apply (le_div_iff₀ (norm_pos_iff.mpr (hz z h))).mpr
    have htri := norm_sub_le_norm_sub_add_norm_sub z a b
    rw [norm_sub_rev a b] at htri
    linarith
  have low (z : ℂ) (h : z ∈ Eᶜ) : 1/12 ≤ ‖w z+1‖ := by
    rcases le_or_gt ‖z-a‖ (6*δ) with hl|hl
    · exact plus_near (near z h hl)
    · exact le_trans (by norm_num) (plus_far (hp z hl))
  have hne (z : ℂ) (h : z ∈ Eᶜ) : w z + 1 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (low z h))
  refine ⟨w, fun z => 4*(w z-1)/((b-a)*(w z+1)), hw, hs, ht, hp, near, low,
    fun _ => rfl, ?_, fun z h => bound hd hab (low z h), expansion hn ?_ ht⟩
  · exact ((differentiableOn_const (4 : ℂ)).mul (hw.sub (differentiableOn_const 1))).div
      ((differentiableOn_const (b-a)).mul (hw.add (differentiableOn_const 1)))
      (fun z h => mul_ne_zero hn (hne z h))
  · filter_upwards [far_eventually a δ] with z h
    have hh := far_mem hd he h
    exact ⟨hs z hh, hz z hh, hne z hh⟩

end
end FourVolumeAnalysis.AN04.CutRoot
