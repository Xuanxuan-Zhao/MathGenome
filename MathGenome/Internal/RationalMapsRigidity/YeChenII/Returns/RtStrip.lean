import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtStrip
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEndChart
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.Laurent
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Set Filter Complex MeasureTheory Metric
open scoped Topology NNReal ENNReal

noncomputable section

namespace YeChenII

open RtStripSpec

private theorem mem_strip_iff {lo hi : ℝ} {z : ℂ} :
    z ∈ strip lo hi ↔ lo < z.im ∧ z.im < hi := by
  simp [strip, RtEndChartSpec.strip, RtEndChartSpec.height]

private theorem mem_rectangle_iff {l r lo hi : ℝ} {z : ℂ} :
    z ∈ rectangle l r lo hi ↔ (lo < z.im ∧ z.im < hi) ∧ l < z.re ∧ z.re < r := by
  simp [rectangle, mem_strip_iff]

private theorem open_strip (lo hi : ℝ) : IsOpen (strip lo hi) := by
  convert (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const) using 1
  ext z
  exact mem_strip_iff

private theorem open_rectangle (l r lo hi : ℝ) : IsOpen (rectangle l r lo hi) :=
  (open_strip lo hi).inter <| (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)

private theorem rectangle_int_period {a l r lo hi : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (hp : PeriodicOn a (rectangle l r lo hi) f)
    {z : ℂ} {j k : ℤ}
    (hj : z + (j : ℂ) * (a : ℂ) ∈ rectangle l r lo hi)
    (hk : z + (k : ℂ) * (a : ℂ) ∈ rectangle l r lo hi) :
    f (z + (j : ℂ) * (a : ℂ)) = f (z + (k : ℂ) * (a : ℂ)) := by
  wlog hjk : j ≤ k generalizing j k
  · exact (this hk hj (le_of_not_ge hjk)).symm
  have hmem (i : ℤ) (hji : j ≤ i) (hik : i ≤ k) :
      z + (i : ℂ) * (a : ℂ) ∈ rectangle l r lo hi := by
    rw [mem_rectangle_iff] at hj hk ⊢
    simp only [add_im, mul_im, intCast_re, ofReal_im, intCast_im, ofReal_re, mul_zero,
      zero_mul, add_zero, add_re, mul_re, sub_zero] at hj hk ⊢
    exact ⟨hj.1, hj.2.1.trans_le (by gcongr), lt_of_le_of_lt (by gcongr) hk.2.2⟩
  have hstep (i : ℤ) (hji : j ≤ i) (hik : i < k) :
      f (z + (i : ℂ) * (a : ℂ)) = f (z + ((i + 1 : ℤ) : ℂ) * (a : ℂ)) := by
    have he : z + ((i + 1 : ℤ) : ℂ) * (a : ℂ) = z + (i : ℂ) * (a : ℂ) + (a : ℂ) := by
      push_cast
      ring
    rw [he]
    exact (hp _ (hmem i hji hik.le) (he ▸ hmem (i + 1) (by omega) (by omega))).symm
  apply Int.leInduction (motive := fun i _ => i ≤ k →
    f (z + (j : ℂ) * (a : ℂ)) = f (z + (i : ℂ) * (a : ℂ))) ?_ ?_ k hjk le_rfl
  · intro _
    rfl
  · intro i hji ih hik
    exact (ih (by omega)).trans (hstep i hji (by omega))

/-- A rectangle wider than one period extends by gluing its integer translates. -/
theorem periodicRectangleExtension : periodicRectangleExtension_type := by
  intro a l r lo hi f ha hw hf hp
  classical
  have exists_shift (z : ℂ) (hz : z ∈ strip lo hi) :
      ∃ j : ℤ, z + (j : ℂ) * (a : ℂ) ∈ rectangle l r lo hi := by
    let x := (z.re - l) / a
    refine ⟨1 - ⌈x⌉, mem_rectangle_iff.mpr ⟨by simpa using mem_strip_iff.mp hz, ?_, ?_⟩⟩
    · simp
      have h : (⌈x⌉ : ℝ) < x + 1 := Int.ceil_lt_add_one x
      have hh := (lt_div_iff₀ ha).1 (show (⌈x⌉ : ℝ) - 1 < (z.re - l) / a by
        dsimp [x] at h
        linarith)
      linarith
    · simp
      have hh := (div_le_iff₀ ha).1 (Int.le_ceil x)
      linarith
  let F (z : ℂ) := if h : z ∈ strip lo hi then
      f (z + ((exists_shift z h).choose : ℂ) * (a : ℂ)) else 0
  have eq_shift {z : ℂ} (hz : z ∈ strip lo hi) {j : ℤ}
      (hj : z + (j : ℂ) * (a : ℂ) ∈ rectangle l r lo hi) :
      F z = f (z + (j : ℂ) * (a : ℂ)) := by
    simp only [F, dite_eq_left hz]
    exact rectangle_int_period ha hp (exists_shift z hz).choose_spec hj
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, hj⟩ := exists_shift z hz
    let t (w : ℂ) := w + (j : ℂ) * (a : ℂ)
    have ht : Differentiable ℂ t := differentiable_id.add_const _
    have he : F =ᶠ[𝓝 z] f ∘ t := by
      filter_upwards [(open_strip lo hi).mem_nhds hz,
        ((open_rectangle l r lo hi).preimage ht.continuous).mem_nhds (show t z ∈ _ from hj)]
        with w hw hw'
      exact eq_shift hw hw'
    exact ((hf.differentiableAt ((open_rectangle l r lo hi).mem_nhds hj)).comp z
      (ht z) |>.congr_of_eventuallyEq he).differentiableWithinAt
  · intro z hz hz'
    obtain ⟨j, hj⟩ := exists_shift z hz
    have he : z + (a : ℂ) + ((j - 1 : ℤ) : ℂ) * (a : ℂ) = z + (j : ℂ) * (a : ℂ) := by
      push_cast
      ring
    rw [eq_shift hz' (he.symm ▸ hj), he, eq_shift hz hj]
  · intro z hz
    simpa using eq_shift hz.1 (j := 0) (by simpa using hz)
  · intro z hz
    obtain ⟨j, hj⟩ := exists_shift z hz
    exact ⟨j, hj, eq_shift hz hj⟩

private theorem im_div_real (z : ℂ) (a : ℝ) : (z / (a : ℂ)).im = z.im / a := by
  rw [div_eq_mul_inv, ← ofReal_inv, mul_im, ofReal_im, ofReal_re, mul_zero, zero_add,
    ← div_eq_mul_inv]

open RtEndChartSpec in
private theorem scaled_descent {a lo hi : ℝ} {f : ℂ → ℂ} (ha : 0 < a)
    (hf : DifferentiableOn ℂ f (RtStripSpec.strip lo hi))
    (hp : PeriodicOn a (RtStripSpec.strip lo hi) f) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (chartDomain (lo / a) (some (hi / a))) ∧
      ∀ z ∈ RtStripSpec.strip lo hi, g (chart true (z / (a : ℂ))) = f z := by
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hmul {u : ℂ} (hu : u ∈ RtStripSpec.strip (lo / a) (hi / a)) :
      u * (a : ℂ) ∈ RtStripSpec.strip lo hi := by
    rw [mem_strip_iff] at hu ⊢
    simpa using ⟨(div_lt_iff₀ ha).mp hu.1, (lt_div_iff₀ ha).mp hu.2⟩
  have hdiv {z : ℂ} (hz : z ∈ RtStripSpec.strip lo hi) :
      z / (a : ℂ) ∈ RtStripSpec.strip (lo / a) (hi / a) := by
    rw [mem_strip_iff] at hz ⊢
    simpa only [im_div_real] using
      ⟨(div_lt_div_iff_of_pos_right ha).2 hz.1, (div_lt_div_iff_of_pos_right ha).2 hz.2⟩
  have hm : MapsTo (fun u : ℂ => u * (a : ℂ)) (RtStripSpec.strip (lo / a) (hi / a))
      (RtStripSpec.strip lo hi) := fun _ => hmul
  obtain ⟨g, hg, he, _⟩ := periodicStripDescent true (lo / a) (some (hi / a))
    (fun u => f (u * (a : ℂ))) (hf.comp (differentiable_id.mul_const _).differentiableOn hm)
    (by
      intro u hu
      have hu' : u + 1 ∈ RtStripSpec.strip (lo / a) (hi / a) := by
        simpa [mem_strip_iff] using hu
      simpa [add_mul] using hp _ (hmul hu) (by simpa [add_mul] using hmul hu'))
  refine ⟨g, hg, fun z hz => ?_⟩
  simpa [Function.comp_def, haC] using he (hdiv hz)

open RtEndChartSpec in
private theorem radius_strictAnti : StrictAnti radius := by
  intro x y h
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (by linarith [Real.pi_pos]))

open RtEndChartSpec in
private theorem norm_chart_true (z : ℂ) : ‖chart true z‖ = radius z.im := by
  simp [chart, scale, radius, norm_exp, mul_re, mul_im]

open RtEndChartSpec in
/-- Bounds on two entire horizontal lines bound the strip between them. -/
theorem periodicStripMaximum : periodicStripMaximum_type := by
  intro a lo hi y₁ y₂ M f ha hl hy hh hf hp hb z hz₁ hz₂
  have hz : z ∈ RtStripSpec.strip lo hi :=
    mem_strip_iff.mpr ⟨hl.trans_le hz₁, hz₂.trans_lt hh⟩
  rcases hz₁.eq_or_lt with h | h
  · exact hb z (Or.inl h.symm)
  rcases hz₂.eq_or_lt with h' | h'
  · exact hb z (Or.inr h')
  obtain ⟨g, hg, he⟩ := scaled_descent ha hf hp
  let r := radius (y₂ / a)
  let R := radius (y₁ / a)
  let U : Set ℂ := {w | r < ‖w‖ ∧ ‖w‖ < R}
  let K : Set ℂ := {w | r ≤ ‖w‖ ∧ ‖w‖ ≤ R}
  have hcl : closure U ⊆ K :=
    closure_minimal (fun _ hw => ⟨hw.1.le, hw.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hKl : K ⊆ chartDomain (lo / a) (some (hi / a)) := by
    intro w hw
    exact ⟨(radius_strictAnti (div_lt_div_of_pos_right hh ha)).trans_le hw.1,
      hw.2.trans_lt (radius_strictAnti (div_lt_div_of_pos_right hl ha))⟩
  have hop : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hB : Bornology.IsBounded U :=
    (isBounded_ball (x := (0 : ℂ)) (r := R)).subset
      (fun w hw => mem_ball_zero_iff.mpr hw.2)
  have hfront (w : ℂ) (hw : w ∈ frontier U) : ‖g w‖ ≤ M := by
    have hwK := hcl hw.1
    have hrad : ‖w‖ = r ∨ ‖w‖ = R := by
      by_contra! hn
      exact hw.2 (hop.interior_eq.symm ▸ (show w ∈ U from
        ⟨lt_of_le_of_ne hwK.1 hn.1.symm, lt_of_le_of_ne hwK.2 hn.2⟩))
    obtain ⟨u, hu, rfl⟩ := (stripExponential true (lo / a) (some (hi / a))).2.1 (hKl hwK)
    have hu' := mem_strip_iff.mp hu
    let v := u * (a : ℂ)
    have hvi : v.im = u.im * a := by simp [v, mul_im]
    have hv : v ∈ RtStripSpec.strip lo hi := mem_strip_iff.mpr
      (hvi ▸ ⟨(div_lt_iff₀ ha).mp hu'.1, (lt_div_iff₀ ha).mp hu'.2⟩)
    have haa : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    have hge : g (chart true u) = f v := by simpa [v, haa] using he v hv
    rw [hge]
    apply hb v
    simp only [norm_chart_true, r, R] at hrad
    rcases hrad with hrad | hrad
    · right
      rw [hvi, radius_strictAnti.injective hrad, div_mul_cancel₀ _ ha.ne']
    · left
      rw [hvi, radius_strictAnti.injective hrad, div_mul_cancel₀ _ ha.ne']
  rw [← he z hz]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hB
    ((hg.mono (hcl.trans hKl)).diffContOnCl) hfront (subset_closure ?_)
  rw [show chart true (z / (a : ℂ)) ∈ U ↔
    r < ‖chart true (z / (a : ℂ))‖ ∧ ‖chart true (z / (a : ℂ))‖ < R from Iff.rfl,
    norm_chart_true, im_div_real]
  exact ⟨radius_strictAnti (div_lt_div_of_pos_right h' ha),
    radius_strictAnti (div_lt_div_of_pos_right h ha)⟩

open D12Complex.Laurent

open RtEndChartSpec in
private theorem annulus_eq_chartDomain (lo hi : ℝ) :
    annulus 0 (radius hi) (ENNReal.ofReal (radius lo)) = chartDomain lo (some hi) := by
  ext w
  change (radius hi < ‖w - 0‖ ∧ (‖w - 0‖₊ : ℝ≥0∞) < ENNReal.ofReal (radius lo)) ↔
    radius hi < ‖w‖ ∧ ‖w‖ < radius lo
  rw [sub_zero, ← ENNReal.ofReal_coe_nnreal]
  change (radius hi < ‖w‖ ∧ ENNReal.ofReal ‖w‖ < ENNReal.ofReal (radius lo)) ↔ _
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg w)]

open RtEndChartSpec in
private theorem annulus_holomorphic {lo hi : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (chartDomain lo (some hi))) :
    D12Complex.HolomorphicOn (annulus 0 (radius hi) (ENNReal.ofReal (radius lo))) g := by
  rw [annulus_eq_chartDomain]
  have hop : IsOpen (chartDomain lo (some hi)) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  exact ⟨hop, fun w hw => hg.differentiableAt (hop.mem_nhds hw)⟩

private theorem mean_eq_vertical {a lo hi : ℝ} {f : ℂ → ℂ}
    (hp : PeriodicOn a (strip lo hi) f) {z : ℂ} (hz : z ∈ strip lo hi) :
    mean a f z = mean a f ((z.im : ℂ) * I) := by
  let F (x : ℝ) := f ((z.im : ℂ) * I + (x : ℂ))
  have hF : Function.Periodic F a := by
    intro t
    have hm (x : ℝ) : (z.im : ℂ) * I + (x : ℂ) ∈ strip lo hi := by
      simpa [mem_strip_iff, mul_im] using hz
    simpa only [F, ofReal_add, ← add_assoc] using
      hp _ (hm t) (by simpa only [ofReal_add, ← add_assoc] using hm (t + a))
  rw [mean, mean]
  congr 1
  have hz' : (z.im : ℂ) * I + (z.re : ℂ) = z := by
    rw [add_comm, re_add_im]
  calc
    (∫ t in (0 : ℝ)..a, f (z + (t : ℂ))) = ∫ t in (0 : ℝ)..a, F (z.re + t) := by
      simp only [F, ofReal_add, ← add_assoc, hz']
    _ = ∫ t in z.re..z.re + a, F t := by rw [intervalIntegral.integral_comp_add_left, add_zero]
    _ = ∫ t in (0 : ℝ)..a, F t := by simpa only [zero_add] using hF.intervalIntegral_add_eq z.re 0
    _ = _ := rfl

open RtEndChartSpec in
private theorem coefficient_zero_eq_mean {a lo hi : ℝ} {f g : ℂ → ℂ}
    (ha : 0 < a) (hg : ∀ z ∈ RtStripSpec.strip lo hi, g (chart true (z / (a : ℂ))) = f z)
    {y : ℝ} (hl : lo < y) (hh : y < hi) :
    coefficientIntegral g 0 (radius (y / a)) 0 = mean a f ((y : ℂ) * I) := by
  let b : ℝ := 2 * Real.pi
  let k : ℝ := a / b
  let ρ := radius (y / a)
  have hb : 0 < b := Real.two_pi_pos
  have hk : 0 < k := div_pos ha hb
  have hρ : 0 < ρ := Real.exp_pos _
  have hka : k * b = a := div_mul_cancel₀ _ hb.ne'
  have hbcast : (b : ℂ) = 2 * (Real.pi : ℂ) := by simp [b]
  have hbC : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hbk : (b : ℂ) * (k : ℂ) = (a : ℂ) := by
    exact_mod_cast (mul_comm b k).trans hka
  have hI : I ≠ 0 := I_ne_zero
  have hchart (θ : ℝ) :
      circleMap 0 ρ θ = chart true (((y : ℂ) * I + ((k * θ : ℝ) : ℂ)) / (a : ℂ)) := by
    rw [circleMap, zero_add, chart, show scale true = (b : ℂ) * I by simp [scale, b]]
    have hρC : (ρ : ℂ) = exp (-(b : ℂ) * ((y : ℂ) / (a : ℂ))) := by
      simp only [ρ, radius, ofReal_exp, ofReal_mul, ofReal_neg, ofReal_div,
        ofReal_ofNat, hbcast]
    rw [hρC, ← exp_add]
    congr 1
    rw [ofReal_mul k θ, ← mul_div_assoc ((b : ℂ) * I), eq_div_iff haC, add_mul,
      mul_assoc (-(b : ℂ)), div_mul_cancel₀ _ haC]
    linear_combination -(b : ℂ) * (y : ℂ) * I_sq + (θ : ℂ) * I * hbk.symm
  have hval (θ : ℝ) : g (circleMap 0 ρ θ) = f ((y : ℂ) * I + ((k * θ : ℝ) : ℂ)) := by
    rw [hchart]
    exact hg _ (mem_strip_iff.mpr (by simpa [mul_im] using And.intro hl hh))
  have hint (θ : ℝ) :
      deriv (circleMap 0 ρ) θ • (g (circleMap 0 ρ θ) / (circleMap 0 ρ θ - 0) ^ ((0 : ℤ) + 1)) =
      I * f ((y : ℂ) * I + ((k * θ : ℝ) : ℂ)) := by
    have hne : circleMap 0 ρ θ ≠ 0 := by
      rw [circleMap, zero_add]
      exact mul_ne_zero (ofReal_ne_zero.mpr hρ.ne') (exp_ne_zero _)
    rw [deriv_circleMap, smul_eq_mul, sub_zero, zero_add, zpow_one, ← hval]
    field_simp
  rw [coefficientIntegral, circleIntegral]
  rw [← hbcast]
  change ((b : ℂ) * I)⁻¹ * (∫ θ in (0 : ℝ)..b, deriv (circleMap 0 ρ) θ •
    (g (circleMap 0 ρ θ) / (circleMap 0 ρ θ - 0) ^ ((0 : ℤ) + 1))) = _
  simp_rw [hint]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ => f ((y : ℂ) * I + (t : ℂ))) hk.ne']
  rw [mul_zero, hka, mean, Complex.real_smul, ofReal_inv]
  have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hinv : ((b : ℂ) * I)⁻¹ * (I * (k : ℂ)⁻¹) = (a : ℂ)⁻¹ := by
    rw [← hbk]
    field_simp [hbC, hkC, hI]
  rw [← mul_assoc I, ← mul_assoc, hinv]

open RtEndChartSpec in
/-- The mean is the constant Laurent coefficient in the exponential coordinate. -/
theorem periodicStripMean : periodicStripMean_type := by
  intro a lo hi f ha hf hp z hz w hw
  obtain ⟨g, hg, he⟩ := scaled_descent ha hf hp
  have hlh := (mem_strip_iff.mp hz).1.trans (mem_strip_iff.mp hz).2
  have hr (y : ℝ) (hy : lo < y) :
      ENNReal.ofReal (radius (y / a)) < ENNReal.ofReal (radius (lo / a)) :=
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le |>.2
      (radius_strictAnti (div_lt_div_of_pos_right hy ha))
  obtain ⟨c, _, _, hc, _, _⟩ := laurent_expansion 0 (radius (hi / a))
    (ENNReal.ofReal (radius (lo / a))) g (Real.exp_pos _).le (hr hi hlh) (annulus_holomorphic hg)
  have hmean (v : ℂ) (hv : v ∈ RtStripSpec.strip lo hi) : mean a f v = c 0 := by
    obtain ⟨hlo, hhi⟩ := mem_strip_iff.mp hv
    rw [mean_eq_vertical hp hv, ← coefficient_zero_eq_mean ha he hlo hhi]
    exact (hc _ (radius_strictAnti (div_lt_div_of_pos_right hhi ha)) (hr _ hlo) 0).symm
  exact (hmean z hz).trans (hmean w hw).symm

private theorem limit_coefficient_bound {r R M : ℝ} (hr : 0 < r)
    (hrR : r < R) {c : ℤ → ℂ} {n : ℤ}
    (hc : ∀ ρ ∈ Ioo r R, ‖c n‖ ≤ M * ρ ^ (-n))
    {ρ : ℝ} (hρ : ρ ∈ Icc r R) : ‖c n‖ ≤ M * ρ ^ (-n) := by
  have hpos : 0 < ρ := hr.trans_le hρ.1
  have : NeBot (𝓝[Ioo r R] ρ) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rwa [closure_Ioo hrR.ne])
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    ((continuousAt_zpow₀ ρ (-n) (Or.inl hpos.ne')).const_mul M).continuousWithinAt
    (eventually_nhdsWithin_of_forall hc)

private theorem norm_tsum_geometric_bound {u : ℕ → ℂ} {M q : ℝ}
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hu : ∀ n, ‖u n‖ ≤ M * q ^ (n + 1)) :
    ‖∑' n, u n‖ ≤ 2 * M * q := by
  have hq1 : q < 1 := by linarith
  have hsum := (summable_geometric_of_lt_one hq hq1).mul_left (M * q)
  have hu' (n : ℕ) : ‖u n‖ ≤ (M * q) * q ^ n := by
    simpa only [pow_succ', ← mul_assoc] using hu n
  have hs := hsum.of_nonneg_of_le (fun n => norm_nonneg (u n)) hu'
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hu' hsum).trans ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1]
  have hi : (1 - q)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - q)).2
    linarith
  calc
    M * q * (1 - q)⁻¹ ≤ M * q * 2 := mul_le_mul_of_nonneg_left hi (mul_nonneg hM hq)
    _ = _ := by ring

open RtEndChartSpec in
/-- Each of the two nonconstant Laurent tails contributes at most twice the bound
times the exponential of the negative normalized margin. -/
theorem periodicStripDecay : periodicStripDecay_type := by
  intro a lo hi M f ha hf hp hM s z hs hl hh
  have hspos : 0 < s := ha.trans_le hs
  have hz : z ∈ RtStripSpec.strip lo hi := mem_strip_iff.mpr ⟨by linarith, by linarith⟩
  have hM0 := (norm_nonneg (f z)).trans (hM z hz)
  obtain ⟨g, hg, he⟩ := scaled_descent ha hf hp
  let r := radius (hi / a)
  let R := radius (lo / a)
  let w := chart true (z / (a : ℂ))
  let q := Real.exp (-(2 * Real.pi) * (s / a))
  have hr : 0 < r := Real.exp_pos _
  have hR : 0 < R := Real.exp_pos _
  have hnw : ‖w‖ = radius (z.im / a) := by simp only [w, norm_chart_true, im_div_real]
  have hrw : r < ‖w‖ := by
    rw [hnw]
    exact radius_strictAnti (div_lt_div_of_pos_right (mem_strip_iff.mp hz).2 ha)
  have hwR : ‖w‖ < R := by
    rw [hnw]
    exact radius_strictAnti (div_lt_div_of_pos_right (mem_strip_iff.mp hz).1 ha)
  have hrR := hrw.trans hwR
  have hR' (ρ : ℝ) (hρ : 0 ≤ ρ) (h : ρ < R) :
      ENNReal.ofReal ρ < ENNReal.ofReal R :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ).2 h
  obtain ⟨c, hseries, _, hc, _, _⟩ := laurent_expansion 0 r (ENNReal.ofReal R) g hr.le
    (hR' r hr.le hrR) (annulus_holomorphic hg)
  have hw : w ∈ annulus 0 r (ENNReal.ofReal R) := by
    rw [annulus_eq_chartDomain]
    exact ⟨hrw, hwR⟩
  obtain ⟨hPos, _, hrepr⟩ := hseries w hw
  have hbound (n : ℤ) (ρ : ℝ) (hρ : ρ ∈ Icc r R) : ‖c n‖ ≤ M * ρ ^ (-n) := by
    apply limit_coefficient_bound hr hrR _ hρ
    intro τ hτ
    rw [hc τ hτ.1 (hR' τ (hr.trans hτ.1).le hτ.2)]
    apply coefficientIntegral_bound g 0 τ M (hr.trans hτ.1) _ n
    intro v hv
    have hnorm : ‖v‖ = τ := mem_sphere_zero_iff_norm.mp hv
    have hv' : v ∈ chartDomain (lo / a) (some (hi / a)) :=
      ⟨hnorm.symm ▸ hτ.1, hnorm.symm ▸ hτ.2⟩
    obtain ⟨u, hu, rfl⟩ := (stripExponential true (lo / a) (some (hi / a))).2.1 hv'
    have hu' := mem_strip_iff.mp hu
    have huv : u * (a : ℂ) ∈ RtStripSpec.strip lo hi := by
      apply mem_strip_iff.mpr
      simpa [mul_im] using ⟨(div_lt_iff₀ ha).mp hu'.1, (lt_div_iff₀ ha).mp hu'.2⟩
    have hh := he _ huv
    rw [mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr ha.ne')] at hh
    exact hh.symm ▸ hM _ huv
  have hm : mean a f z = c 0 := by
    obtain ⟨hzlo, hzhi⟩ := mem_strip_iff.mp hz
    rw [mean_eq_vertical hp hz, ← coefficient_zero_eq_mean ha he hzlo hzhi]
    have hrad : radius (z.im / a) = ‖w‖ := hnw.symm
    rw [hrad]
    exact (hc _ hrw (hR' _ (norm_nonneg _) hwR) 0).symm
  have hsa : 1 ≤ s / a := (le_div_iff₀ ha).2 (by simpa)
  have hπ : 1 ≤ 2 * Real.pi * (s / a) := by
    have hπ' : 1 ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
    nlinarith
  have hq : q ≤ 1 / 2 := by
    dsimp only [q]
    rw [neg_mul, Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).2
    linarith [Real.add_one_le_exp (2 * Real.pi * (s / a))]
  have ratio (x y : ℝ) (hxy : x + s ≤ y) :
      radius (y / a) / radius (x / a) ≤ q := by
    dsimp only [q]
    rw [radius, radius, ← Real.exp_sub, Real.exp_le_exp]
    have hxy' : s / a ≤ y / a - x / a := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) ha.le
    nlinarith [mul_le_mul_of_nonpos_left hxy' (neg_nonpos.mpr (show 0 ≤ 2 * Real.pi by positivity))]
  have hout : ‖w‖ / R ≤ q := by rw [hnw]; exact ratio lo z.im hl
  have hin : r / ‖w‖ ≤ q := by rw [hnw]; exact ratio z.im hi hh
  have hpos (n : ℕ) : ‖positiveTerm c 0 (n + 1) w‖ ≤ M * q ^ (n + 1) := by
    simp only [positiveTerm, sub_zero, norm_mul, norm_pow]
    calc
      _ ≤ (M * R ^ (-((n + 1 : ℕ) : ℤ))) * ‖w‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (hbound _ R ⟨hrR.le, le_rfl⟩) (by positivity)
      _ = M * (‖w‖ / R) ^ (n + 1) := by rw [zpow_neg, zpow_natCast, div_pow]; ring
      _ ≤ _ := by gcongr
  have hneg (n : ℕ) : ‖negativeTerm c 0 n w‖ ≤ M * q ^ (n + 1) := by
    have heq : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by omega
    rw [negativeTerm, sub_zero, norm_mul, norm_zpow, heq, zpow_neg, zpow_natCast]
    calc
      _ ≤ (M * r ^ (n + 1)) * (‖w‖ ^ (n + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right (by
          simpa only [neg_neg, zpow_natCast] using hbound (-((n + 1 : ℕ) : ℤ)) r
            ⟨le_rfl, hrR.le⟩) (by positivity)
      _ = M * (r / ‖w‖) ^ (n + 1) := by rw [div_pow]; ring
      _ ≤ _ := by gcongr
  have hsplit : positivePart c 0 w = c 0 + ∑' n, positiveTerm c 0 (n + 1) w := by
    simpa [positivePart, positiveTerm] using (hPos.sum_add_tsum_nat_add 1).symm
  rw [← he z hz, hm, hrepr, hsplit]
  rw [show c 0 + (∑' n, positiveTerm c 0 (n + 1) w) + negativePart c 0 w - c 0 =
    (∑' n, positiveTerm c 0 (n + 1) w) + negativePart c 0 w by abel]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ 2 * M * q + 2 * M * q :=
      add_le_add (norm_tsum_geometric_bound hM0 (Real.exp_pos _).le hq hpos)
        (norm_tsum_geometric_bound hM0 (Real.exp_pos _).le hq hneg)
    _ = _ := by change _ = 4 * M * q; ring

end YeChenII
