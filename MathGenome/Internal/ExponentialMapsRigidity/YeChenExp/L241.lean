import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L241
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRecordChart
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTest
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.COverlap
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping

noncomputable section

open Filter Set Metric
open scoped Function Topology
open Specs.YeChenExp.CTest
open Specs.YeChenExp.COverlap (affineReturn vertical)
open Specs.YeChenExp.CReturnDef (ReturnData ReturnConverges)

namespace YeChenExp

private theorem planeConverges_iff_locallyUniformly {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → ℂ} {G : ℂ → ℂ} :
    PlaneConverges l F G ↔ TendstoLocallyUniformly F G l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  constructor
  · exact fun h K hK => (h hK (subset_univ K)).2
  · exact fun h K hK _ => ⟨Eventually.of_forall fun _ => subset_univ K, h K hK⟩

private theorem affine_planeReturn {g : ℂ → ℂ} {d u : ℂ} (hu : u ≠ 0) (k : ℕ) :
    returnMap g (fun z => d + u * z) univ k = affineReturn g d u k := by
  funext z
  apply returnMap_eq_of_eq
  · intro x _ y _ h
    exact mul_left_cancel₀ hu (add_left_cancel h)
  · exact mem_univ _
  · change d + u * (((g^[k]) (d + u * z) - d) / u) = _
    rw [mul_div_left_comm, div_self hu, mul_one, add_sub_cancel]

private theorem returnData_congr_chart {ι : Type*} {U : Ultrafilter ι}
    {g : ℂ → ℂ} {J : Set ℝ} {chart chart' : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}
    (he : chart =ᶠ[U.toFilter] chart') (h : ReturnData U g J chart p q a b) :
    ReturnData U g J chart' p q a b := by
  obtain ⟨hf, hn, ho, hne, hord, ha, hb, ht, hch, hp, hq, hov⟩ := h
  have hconv {t : ι → ℕ} {d : ℝ}
      (hc : ReturnConverges U.toFilter (returnStrip J) g chart t d) :
      ReturnConverges U.toFilter (returnStrip J) g chart' t d := by
    intro K hK hs
    obtain ⟨x₀, x₁, y₀, y₁, hR, hKR, hm, hdom, hlim⟩ := hc hK hs
    refine ⟨x₀, x₁, y₀, y₁, hR, hKR, hm, ?_, ?_⟩
    · filter_upwards [hdom, he] with i hi hei
      simpa only [← hei] using hi
    · apply hlim.congr
      filter_upwards [he] with i hi z _
      rw [hi]
  refine ⟨hf, hn, ho, hne, hord, ha, hb, ht, ?_, hconv hp, hconv hq, ?_⟩
  · intro x₀ x₁ y₀ y₁ hs
    filter_upwards [hch x₀ x₁ y₀ y₁ hs, he] with i hi hei
    simpa only [← hei] using hi
  · intro K hK hs
    obtain ⟨B, hB⟩ := hov hK hs
    refine ⟨B, fun ε hε => ?_⟩
    filter_upwards [hB ε hε, he] with i hi hei
    simpa only [← hei] using hi

/-- First-order consequence of a one-sided modulus bound at a moving center. -/
private theorem radial_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {α ε : ℝ} {s : ι → ℝ} {w ξ Z : ι → ℂ} {z : ℂ}
    (hα : 0 < α) (hε : ε = 1 ∨ ε = -1) (hs : Tendsto s l (𝓝 0))
    (hcoord : ∀ᶠ i in l, 0 < s i ∧ ‖ξ i‖ = 1 ∧ w i = (↑(ε * α) : ℂ) * ξ i)
    (hZ : Tendsto Z l (𝓝 z))
    (hb : ∀ δ > (0 : ℝ), ∀ᶠ i in l, α - δ * s i ≤ ‖w i + (s i : ℂ) * ξ i * Z i‖) :
    0 ≤ ε * z.re := by
  have hεsq : ε ^ 2 = 1 := by rcases hε with h | h <;> norm_num [h]
  have hlim : Tendsto (fun i => 2 * α * (ε * (Z i).re) + s i * ‖Z i‖ ^ 2)
      l (𝓝 (2 * α * (ε * z.re))) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hZ
    simpa only [Function.comp_apply, zero_mul, add_zero] using
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul hre)).add (hs.mul (hZ.norm.pow 2))
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hsmall : ∀ᶠ i in l, 0 ≤ α - δ * s i := by
    have hlim' : Tendsto (fun i => α - δ * s i) l (𝓝 α) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hs)
    exact (hlim'.eventually (lt_mem_nhds hα)).mono fun _ hi => hi.le
  have hevent : ∀ᶠ i in l, -(2 * α * δ) ≤
      2 * α * (ε * (Z i).re) + s i * ‖Z i‖ ^ 2 := by
    filter_upwards [hcoord, hb δ hδ, hsmall] with i hi hbi hsi
    have heq : ‖w i + (s i : ℂ) * ξ i * Z i‖ ^ 2 =
        α ^ 2 + s i * (2 * α * (ε * (Z i).re) + s i * ‖Z i‖ ^ 2) := by
      rw [hi.2.2, show (↑(ε * α) : ℂ) * ξ i + (s i : ℂ) * ξ i * Z i =
        ξ i * ((↑(ε * α) : ℂ) + (s i : ℂ) * Z i) by ring, norm_mul, hi.2.1, one_mul]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination α ^ 2 * hεsq
    have hsq := pow_le_pow_left₀ hsi hbi 2
    rw [heq] at hsq
    apply le_of_mul_le_mul_left _ hi.1
    nlinarith [sq_nonneg (δ * s i)]
  have hbound := ge_of_tendsto hlim hevent
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * α by positivity)
  nlinarith

theorem recordScaleOverlap : Specs.YeChenExp.L241.recordScaleOverlap_type := by
  intro ι U c α β r s w ξ βrow p T yT hc hrep h
  obtain ⟨hα, hβ, _, _, hs, hrow, hp, hT, hYT, hbounds⟩ := h
  let l := U.toFilter
  let rawChart i := recordChart (r i) (s i) (w i) (ξ i)
  let rawInv i := recordChartInv (r i) (s i) (w i) (ξ i)
  let M (k : ι → ℕ) i := recordChartIterate c (r i) (s i) (w i) (ξ i) (k i)
  let base i : ℂ := (r i : ℂ) * w i
  let scale i : ℂ := (r i : ℂ) * (s i : ℂ) * ξ i
  -- The overlap test uses globally invertible charts at every index.
  let unit i : ℂ := if scale i = 0 then 1 else scale i
  let chart i (z : ℂ) := base i + unit i * z
  let A (k : ι → ℕ) i := affineReturn (f c) (base i) (unit i) (k i)
  have hunit i : unit i ≠ 0 := by
    dsimp [unit]
    split <;> simp_all
  have hnorm : ∀ᶠ i in l, ‖ξ i‖ = 1 := by
    filter_upwards [hrow] with i hi
    rcases hi.2.2.2.1 with hξ | hξ <;>
      rw [hξ] <;>
      simp [hi.2.2.1, abs_of_pos hα, hα.ne']
  have hgood : ∀ᶠ i in l, 0 < r i ∧ 0 < s i ∧ ‖ξ i‖ = 1 := by
    filter_upwards [hrow, hnorm] with i hi hn
    exact ⟨hi.1, hi.2.1, hn⟩
  have hcoord : ∀ᶠ i in l, chart i = rawChart i ∧ Function.RightInverse (rawInv i) (rawChart i) := by
    filter_upwards [hgood] with i hi
    have hξ : ξ i ≠ 0 := norm_pos_iff.mp (by rw [hi.2.2]; exact zero_lt_one)
    have hscale : scale i ≠ 0 := mul_ne_zero
      (mul_ne_zero (by exact_mod_cast hi.1.ne') (by exact_mod_cast hi.2.1.ne')) hξ
    refine ⟨?_, recordChart_rightInverse _ _ _ _ hi.1.ne' hi.2.1.ne' hξ⟩
    funext z
    simp only [chart, unit, ite_eq_right hscale, base, scale, rawChart, Specs.YeChenExp.LRecordChart.recordChart]
    ring
  have hchart : chart =ᶠ[l] rawChart := hcoord.mono fun _ hi => hi.1
  have hA (k : ι → ℕ) : A k =ᶠ[l] M k := by
    filter_upwards [hcoord] with i hi
    funext z
    apply (show Function.Injective (chart i) from fun _ _ he =>
      mul_left_cancel₀ (hunit i) (add_left_cancel he))
    have hl : chart i (A k i z) = (f c)^[k i] (chart i z) := by
      change base i + unit i * (((f c)^[k i] (chart i z) - base i) / unit i) = _
      rw [mul_div_left_comm, div_self (hunit i), mul_one, add_sub_cancel]
    rw [hl, hi.1]
    exact (hi.2 ((f c)^[k i] (rawChart i z))).symm
  have hplane (k : ι → ℕ) : planeReturn (f c) chart k = A k :=
    funext fun i => affine_planeReturn (hunit i) (k i)
  have htransfer (k : ι → ℕ) {G : ℂ → ℂ}
      (hk : TendstoLocallyUniformly (M k) G l) : TendstoLocallyUniformly (A k) G l :=
    hk.congr_inseparable ((hA k).mono fun i hi z => .of_eq (congrFun hi.symm z))
  have hpA : TendstoLocallyUniformly (A p) (vertical 1) l := by
    change TendstoLocallyUniformly (A p) (fun z => z + (↑(1 : ℝ) : ℂ) * Complex.I) l
    simpa only [Complex.ofReal_one, one_mul] using htransfer p hp
  have hTA : TendstoLocallyUniformly (A T) (vertical (-β)) l := by
    convert htransfer T hT using 1
    funext z
    simp only [vertical, Complex.ofReal_neg]
    ring
  have htime : ∀ᶠ i in l, 0 < p i ∧ p i < T i :=
    hrow.mono fun _ hi => ⟨hi.2.2.2.2.2.1, hi.2.2.2.2.2.2⟩
  have hf : Differentiable ℂ (f c) := Complex.differentiable_exp.const_mul c
  have hnc : ∃ z z', f c z ≠ f c z' := by
    refine ⟨0, 1, fun he => ?_⟩
    change c * Complex.exp 0 = c * Complex.exp 1 at he
    have hh := congrArg Complex.re (mul_left_cancel₀ hc he)
    have hone : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hexp : (Complex.exp 1).re = Real.exp 1 := Complex.exp_ofReal_re 1
    rw [Complex.exp_zero, Complex.one_re, hexp] at hh
    linarith
  have htrap := not_hyperbolic_of_all_repelling (c := ⟨c, hc⟩) hrep
  have haff : AffineReturnHypotheses l (f c) chart p T β := by
    refine ⟨hf, hnc, fun i => ⟨base i, unit i, hunit i, fun _ => rfl⟩, htime, hβ.1, hβ.2,
      planeConverges_iff_locallyUniformly.mpr ?_, planeConverges_iff_locallyUniformly.mpr ?_,
      1, fun R hR => Eventually.of_forall ?_⟩
    · rw [hplane]
      exact htransfer p hp
    · rw [hplane]
      convert hTA using 1
      funext z
      simp only [vertical, Complex.ofReal_neg]
      ring
    · intro i k hk _
      change ¬ MapsTo (returnMap (f c) (chart i) univ k) _ _
      rw [affine_planeReturn (hunit i)]
      exact no_trapping_affine htrap hk (hunit i) (zero_lt_one.trans_le hR)
  obtain ⟨ε, hε, horient⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ᶠ i in l, w i = (↑(ε * α) : ℂ) * ξ i := by
    have hem : ∀ᶠ i in U.toFilter, ξ i = w i / (α : ℂ) ∨ ξ i = -(w i / (α : ℂ)) :=
      hrow.mono fun _ hi => hi.2.2.2.1
    have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    rcases Ultrafilter.eventually_or.mp hem with hpos | hneg
    · refine ⟨1, Or.inl rfl, hpos.mono fun i hi => ?_⟩
      rw [one_mul, hi, mul_div_cancel₀ _ hαc]
    · refine ⟨-1, Or.inr rfl, hneg.mono fun i hi => ?_⟩
      simp [hi, mul_div_cancel₀ _ hαc]
  have hrad : ∀ᶠ i in l, 0 < s i ∧ ‖ξ i‖ = 1 ∧ w i = (↑(ε * α) : ℂ) * ξ i := by
    filter_upwards [hgood, horient] with i hi he
    exact ⟨hi.2.1, hi.2.2, he⟩
  apply returnData_congr_chart hchart
  apply consecutiveReturnOverlap U (f c) base unit p T β hf hnc hunit htime hβ.1 hβ.2
    hpA hTA _ univ isOpen_univ univ_nonempty ordConnected_univ
  intro t Z ht hbounded
  have hmid : BoundedIntermediateReturn l (f c) chart T t Z := by
    refine ⟨ht, ?_⟩
    rw [hplane t]
    exact hbounded
  obtain ⟨v, hF, hG⟩ := intermediate_return_limits U (f c) chart p T t β Z haff hmid
  have hFlim : TendstoLocallyUniformly (A t) (fun z => z + v) l := by
    simpa only [hplane] using planeConverges_iff_locallyUniformly.mp hF
  have hGlim : TendstoLocallyUniformly (A fun i => T i - t i)
      (fun z => z - (β : ℂ) * Complex.I - v) l := by
    simpa only [hplane] using planeConverges_iff_locallyUniformly.mp hG
  let YT i := rawInv i (yT i)
  let past i := recordPastPoint c (T i) (yT i) (t i)
  let Y i := rawInv i (past i)
  have hY' : Tendsto (fun i => A (fun j => T j - t j) i (YT i)) l (𝓝 (-v)) := by
    rw [mul_comm Complex.I] at hYT
    simpa only [sub_self, zero_sub] using hGlim.tendsto_comp (by fun_prop) hYT
  have hY : Tendsto Y l (𝓝 (-v)) := by
    apply hY'.congr'
    filter_upwards [hA (fun i => T i - t i), hcoord] with i hi hco
    rw [hi]
    change rawInv i ((f c)^[T i - t i] (rawChart i (rawInv i (yT i)))) = _
    rw [hco.2 (yT i)]
    rfl
  have hF₀ : Tendsto (fun i => M t i 0) l (𝓝 v) := by
    have he := hFlim.tendsto_comp (x := (0 : ℂ)) (g := fun _ => (0 : ℂ))
      (by fun_prop) tendsto_const_nhds
    simpa only [zero_add] using he.congr' ((hA t).mono fun _ hi => congrFun hi 0)
  have hYform : ∀ᶠ i in l, past i / (r i : ℂ) = w i + (s i : ℂ) * ξ i * Y i := by
    filter_upwards [hcoord, hgood] with i hi hg
    have hr : (r i : ℂ) ≠ 0 := by exact_mod_cast hg.1.ne'
    have he := hi.2 (past i)
    change (r i : ℂ) * (w i + (s i : ℂ) * ξ i * Y i) = past i at he
    rw [← he, mul_div_cancel_left₀ _ hr]
  have hFform : ∀ᶠ i in l,
      Specs.YeChenExp.Scales.rescaledIterate c (fun _ => r i) (fun _ => t i) 0 (w i) =
        w i + (s i : ℂ) * ξ i * M t i 0 := by
    filter_upwards [hcoord, hgood] with i hi hg
    have hr : (r i : ℂ) ≠ 0 := by exact_mod_cast hg.1.ne'
    have he := hi.2 ((f c)^[t i] (rawChart i 0))
    change (r i : ℂ) * (w i + (s i : ℂ) * ξ i * M t i 0) = _ at he
    have hzero : rawChart i 0 = (r i : ℂ) * w i := by simp [rawChart, Specs.YeChenExp.LRecordChart.recordChart]
    rw [hzero] at he
    change (f c)^[t i] ((r i : ℂ) * w i) / (r i : ℂ) = _
    rw [← he, mul_div_cancel_left₀ _ hr]
  have hradY := radial_limit hα hε hs hrad hY (fun δ hδ => by
    filter_upwards [hbounds δ hδ, ht, hYform, hgood] with i hb hi hy hg
    have hbi := (hb.2 (t i) hi.2.le).1
    rwa [← hy, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg.1])
  have hradF := radial_limit hα hε hs hrad hF₀ (fun δ hδ => by
    filter_upwards [hbounds δ hδ, ht, hFform] with i hb hi hf'
    rw [← hf']
    exact (hb.2 (t i) hi.2.le).2)
  have hvre : v.re = 0 := by
    rw [Complex.neg_re] at hradY
    rcases hε with he | he <;> rw [he] at hradY hradF <;> linarith
  have hvnorm : 1 ≤ ‖v‖ := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have he : ∀ᶠ i in l, 1 - δ ≤ ‖Y i‖ := by
      filter_upwards [hbounds δ hδ, ht, hYform, hgood] with i hb hi hy hg
      have hbi := hb.1 (t i) hi.1 hi.2
      change s i - δ * s i ≤ ‖past i / (r i : ℂ) - w i‖ at hbi
      rw [hy, add_sub_cancel_left, norm_mul, norm_mul, hg.2.2, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg.2.1] at hbi
      apply le_of_mul_le_mul_left _ hg.2.1
      linarith
    have hh := ge_of_tendsto hY.norm he
    rw [norm_neg] at hh
    linarith
  have hv : v = (v.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hvre]
  refine ⟨v.im, ?_, ?_⟩
  · rw [hv] at hvnorm
    simpa [norm_mul, Real.norm_eq_abs] using hvnorm
  · change TendstoLocallyUniformly (A t) (fun z => z + (v.im : ℂ) * Complex.I) l
    rw [← hv]
    exact hFlim

end YeChenExp
