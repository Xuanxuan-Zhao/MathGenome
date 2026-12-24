import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLogStep
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CInfiniteStep

noncomputable section

open Filter Set
open scoped ENNReal Topology YeChenExp

namespace YeChenExp

open Specs.YeChenExp.CLogStep Specs.YeChenExp.CInfiniteStep

private def vertical (σ : ℤ) (t : ℝ) : ℂ :=
  Complex.I * ((σ : ℝ) * t : ℝ)

private theorem vertical_add (σ : ℤ) (x y : ℝ) :
    vertical σ (x + y) = vertical σ x + vertical σ y := by
  simp [vertical, mul_add]

private theorem vertical_norm (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    ‖vertical σ t‖ = |t| := by
  rcases hσ with rfl | rfl <;> simp [vertical, Complex.norm_real]

/-- The compact vertical sweep of a compact set admits a fixed closed margin
inside the half-plane. -/
private theorem compact_vertical_margin {K : Set ℂ} (hK : IsCompact K)
    (hKP : K ⊆ depthHalfPlane) (σ : ℤ) {u : ℝ} :
    ∃ K' : Set ℂ, IsCompact K' ∧ K' ⊆ depthHalfPlane ∧
      ∃ r > 0, ∀ V ∈ K, ∀ t ∈ Icc 0 u,
        Metric.closedBall (V + vertical σ t) r ⊆ K' := by
  let sweep := (fun q : ℂ × ℝ => q.1 + vertical σ q.2) '' (K ×ˢ Icc 0 u)
  have hs : IsCompact sweep :=
    (hK.prod isCompact_Icc).image (by
      dsimp [vertical]
      fun_prop)
  have hsP : sweep ⊆ depthHalfPlane := by
    rintro _ ⟨⟨V, t⟩, h, rfl⟩
    change 0 < (V + vertical σ t).re
    have hV : 0 < V.re := hKP h.1
    simpa [vertical, Complex.add_re, Complex.mul_re] using hV
  have hopen : IsOpen depthHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨r, hr, hsub⟩ := hs.exists_cthickening_subset_open hopen hsP
  refine ⟨Metric.cthickening r sweep, hs.cthickening, hsub, r, hr, ?_⟩
  intro V hV t ht
  have htube : V + vertical σ t ∈ sweep := ⟨(V, t), ⟨hV, ht⟩, rfl⟩
  exact Metric.closedBall_subset_cthickening htube r

private theorem floor_displacement {u a k : ℝ} (hu : 0 < u) (ha : 0 < a) (hk : 0 < k) :
    let m := ⌊u * k / a⌋₊
    (m : ℝ) * (a / k) ≤ u ∧ u - (m : ℝ) * (a / k) < a / k := by
  dsimp
  have hlo := Nat.floor_le (show 0 ≤ u * k / a by positivity)
  have hhi := Nat.lt_floor_add_one (u * k / a)
  have hscale : (u * k / a) * (a / k) = u := by field_simp
  have hs : 0 < a / k := div_pos ha hk
  constructor
  · exact (mul_le_mul_of_nonneg_right hlo hs.le).trans_eq hscale
  · have hh := mul_lt_mul_of_pos_right hhi hs
    rw [add_mul, one_mul, hscale] at hh
    linarith

/-- Sum the one-step errors while all preceding points stay in the compact margin. -/
private theorem follow_vertical_path {g f Λ : ℂ → ℂ} {p m : ℕ} {K' : Set ℂ}
    {V : ℂ} {σ : ℤ} {s u r e : ℝ} (hs : 0 ≤ s)
    (hm : (m : ℝ) * s ≤ u) (he : 0 ≤ e) (her : (m : ℝ) * e ≤ r)
    (hball : ∀ t ∈ Icc 0 u, Metric.closedBall (V + vertical σ t) r ⊆ K')
    (hstep : ∀ W ∈ K', DifferentiableAt ℂ g W ∧
      (f^[p]) (Λ W) = Λ (g W) ∧ ‖g W - (W + vertical σ s)‖ ≤ e) :
    ∀ j ≤ m, (g^[j]) V ∈ K' ∧ DifferentiableAt ℂ (g^[j]) V ∧
      (f^[j * p]) (Λ V) = Λ ((g^[j]) V) ∧
      ‖(g^[j]) V - (V + vertical σ ((j : ℝ) * s))‖ ≤ (j : ℝ) * e := by
  have enter (j : ℕ) (hj : j ≤ m)
      (herr : ‖(g^[j]) V - (V + vertical σ ((j : ℝ) * s))‖ ≤ (j : ℝ) * e) :
      (g^[j]) V ∈ K' := by
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    apply hball ((j : ℝ) * s) ⟨by positivity, (mul_le_mul_of_nonneg_right hj' hs).trans hm⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact herr.trans ((mul_le_mul_of_nonneg_right hj' he).trans her)
  intro j
  induction j with
  | zero =>
      intro hj
      have herr : ‖(g^[0]) V - (V + vertical σ ((0 : ℕ) * s))‖ ≤ (0 : ℕ) * e := by
        simp [vertical]
      exact ⟨enter 0 hj herr, differentiableAt_id, by simp, by simp [vertical]⟩
  | succ j ih =>
      intro hj
      obtain ⟨hmem, hdiff, hconj, herr⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨hgd, hfg, herror⟩ := hstep _ hmem
      have herr' : ‖(g^[j.succ]) V - (V + vertical σ ((j.succ : ℝ) * s))‖ ≤
          (j.succ : ℝ) * e := by
        rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, vertical_add, ← add_assoc]
        calc
          _ ≤ ‖g ((g^[j]) V) - ((g^[j]) V + vertical σ s)‖ +
              ‖((g^[j]) V + vertical σ s) - ((V + vertical σ ((j : ℝ) * s)) + vertical σ s)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ e + (j : ℝ) * e := by
            rw [add_sub_add_right_eq_sub]
            exact add_le_add herror herr
          _ = ((j : ℝ) + 1) * e := by ring
      refine ⟨enter j.succ hj herr', ?_, ?_, herr'⟩
      · simpa only [Function.iterate_succ'] using hgd.comp V hdiff
      · rw [Nat.succ_mul, add_comm (j * p) p, Function.iterate_add_apply, hconj, hfg,
          Function.iterate_succ_apply']

theorem logarithmic_infinite_iterates : logarithmic_infinite_iterates_type := by
  intro l D φ inv H z f σ p a hD hz hρ hlim hparameters hrot u hu
  let k := depthScale φ H z
  let Λ n := depthLogChart (φ n) (inv n) (z n)
  let m n : ℕ := ⌊u * k n / a n⌋₊
  obtain ⟨hf, hσ, _, A, hA, ha⟩ := hparameters
  have hk : Tendsto k l atTop := by
    have h := hlim.congr' ((logarithmic_normalization hD hz hρ).1.mono fun _ h => h.2.1)
    apply tendsto_atTop.2
    intro b
    filter_upwards [h.eventually (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := b)))] with n hn
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1.le
  obtain ⟨g, hg, herr⟩ := logarithmic_return hD hz hρ (by simp : (0 : ℝ≥0∞) < ∞)
    hlim hf (by simpa [LogRotation] using hrot)
  let L n := (g n)^[m n]
  have control {K : Set ℂ} (hK : IsCompact K) (hKP : K ⊆ depthHalfPlane)
      {η : ℝ} (hη : 0 < η) :
      ∀ᶠ n in l, ∀ V ∈ K, L n V ∈ depthHalfPlane ∧
        DifferentiableAt ℂ (L n) V ∧ (f^[m n * p n]) (Λ n V) = Λ n (L n V) ∧
        ‖L n V - (V + vertical σ ((m n : ℝ) * (a n / k n)))‖ ≤ η := by
    obtain ⟨K', hK', hK'P, r, hr, hball⟩ := compact_vertical_margin hK hKP σ (u := u)
    let ε := min η r * (A / 2) / u
    have hε : 0 < ε := by dsimp [ε]; positivity
    filter_upwards [ha.eventually (Ioi_mem_nhds (half_lt_self hA)),
      hk.eventually_gt_atTop 0, hg hK' hK'P, herr hK' hK'P ε hε] with n han hkn hgn hen V hV
    have han' : 0 < a n := (half_pos hA).trans han
    have hm := (floor_displacement hu han' hkn).1
    have hbudget : (m n : ℝ) * (ε / k n) ≤ min η r := by
      have hrange : ε / a n ≤ min η r / u := by
        calc
          ε / a n = (min η r / u) * (A / 2 / a n) := by
            dsimp [ε]
            ring
          _ ≤ (min η r / u) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one han').mpr han.le) (by positivity)
          _ = min η r / u := mul_one _
      calc
        (m n : ℝ) * (ε / k n) = ((m n : ℝ) * (a n / k n)) * (ε / a n) := by
          field_simp
        _ ≤ u * (ε / a n) := mul_le_mul_of_nonneg_right hm (by positivity)
        _ ≤ u * (min η r / u) := mul_le_mul_of_nonneg_left hrange hu.le
        _ = min η r := by field_simp
    obtain ⟨hmem, hd, heq, hb⟩ := follow_vertical_path
      (g := g n) (f := f) (Λ := Λ n) (p := p n) (m := m n)
      (s := a n / k n) (e := ε / k n) (σ := σ) (by positivity) hm (by positivity)
      (hbudget.trans (min_le_right _ _)) (hball V hV)
      (fun W hW => ⟨(hgn W hW).2.1, (hgn W hW).2.2, by
        apply (le_div_iff₀ hkn).mpr
        simpa only [vertical, mul_div_assoc, mul_comm (‖_‖) (k n)] using hen W hW⟩)
      (m n) le_rfl
    exact ⟨hK'P hmem, hd, heq, hb.trans (hbudget.trans (min_le_left _ _))⟩
  refine ⟨L, ?_, ?_⟩
  · intro K hK hKP
    exact (control hK hKP zero_lt_one).mono fun n hn V hV =>
      ⟨(hn V hV).1, (hn V hV).2.1, (hn V hV).2.2.1⟩
  · intro K hK hKP
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hs : Tendsto (fun n => a n / k n) l (𝓝 0) := by
      simpa [div_eq_mul_inv] using ha.mul (tendsto_inv_atTop_zero.comp hk)
    filter_upwards [ha.eventually (Ioi_mem_nhds (half_lt_self hA)),
      hk.eventually_gt_atTop 0, hs.eventually (Iio_mem_nhds (half_pos hε)),
      control hK hKP (half_pos hε)] with n han hkn hsmall hn V hV
    obtain ⟨hm, hfloor⟩ := floor_displacement hu ((half_pos hA).trans han) hkn
    have hshift : dist (V + vertical σ u)
        (V + vertical σ ((m n : ℝ) * (a n / k n))) < ε / 2 := by
      have hid : vertical σ u - vertical σ ((m n : ℝ) * (a n / k n)) =
          vertical σ (u - (m n : ℝ) * (a n / k n)) := by
        apply sub_eq_of_eq_add
        rw [← vertical_add, sub_add_cancel]
      rw [dist_add_left, dist_eq_norm, hid, vertical_norm σ hσ, abs_of_nonneg (sub_nonneg.mpr hm)]
      exact hfloor.trans hsmall
    have hclose : dist (V + vertical σ ((m n : ℝ) * (a n / k n))) (L n V) ≤ ε / 2 := by
      rw [dist_comm, dist_eq_norm]
      exact (hn V hV).2.2.2
    change dist (V + vertical σ u) (L n V) < ε
    exact (dist_triangle (V + vertical σ u)
      (V + vertical σ ((m n : ℝ) * (a n / k n))) (L n V)).trans_lt
      ((add_lt_add_of_lt_of_le hshift hclose).trans_eq (add_halves ε))

end YeChenExp
