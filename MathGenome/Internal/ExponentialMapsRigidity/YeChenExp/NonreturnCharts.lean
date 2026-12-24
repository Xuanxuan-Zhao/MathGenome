import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NonreturnCharts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHorizontal
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

noncomputable section

open Set Function Filter MeasureTheory Complex
open scoped ENNReal Topology

namespace YeChenExp

open private leftHalfPlane_density_le from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHorizontal

theorem nonreturn_re_bound : Specs.YeChenExp.NonreturnCharts.nonreturn_re_bound_type := by
  intro c δ hδ horbit j
  change Real.log (δ / ‖(c : ℂ)‖) ≤ (a c j).re
  rw [orbit_re_log c.property, norm_div]
  exact Real.log_le_log (div_pos hδ (norm_pos_iff.mpr c.property))
    (div_le_div_of_nonneg_right (horbit (j + 1) (Nat.succ_pos j)) (norm_nonneg _))

theorem exists_nonreturn_inverse :
    Specs.YeChenExp.NonreturnCharts.exists_nonreturn_inverse_type := by
  intro c δ hδ horbit k x U w hw
  change w ∈ U at hw
  let H := Real.log (δ / ‖(c : ℂ)‖)
  have hconv : Convex ℝ U := convex_halfSpace_lt Complex.reLm.isLinear H
  have hne : U.Nonempty := ⟨w, hw⟩
  have hU : D12Complex.IsDomain U :=
    ⟨hne, isOpen_lt Complex.continuous_re continuous_const, (hconv.isConnected hne).2⟩
  let : ContractibleSpace U := hconv.contractibleSpace hne
  have havoid (j : ℕ) : a c j ∉ U :=
    not_lt_of_ge (nonreturn_re_bound c δ hδ horbit j)
  obtain ⟨g, hg, _, _⟩ := MarkedLog.exists_markedInverseBranch c.property hU
    (inferInstance : SimplyConnectedSpace U) (fun j _ => havoid j) hw
    (rfl : (f c)^[k] x = w)
  refine ⟨g, hg, ?_⟩
  intro j hj
  have hright (z : ℂ) (hz : z ∈ U) : (f c)^[k - j] ((f c)^[j] (g z)) = z := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hj]
    exact hg.2.2.2 hz
  refine ⟨⟨⟨hU.2.1, ?_⟩, ?_⟩, ?_⟩
  · intro z hz
    exact (hasDerivAt_iterate c j _).differentiableAt.comp z (hg.2.2.1.1.2 z hz)
  · intro y hy z hz he
    exact (hright y hy).symm.trans ((congrArg ((f c)^[k - j]) he).trans (hright z hz))
  · intro z hz hzero
    apply havoid (k - j)
    change (f c)^[j] (g z) = 0 at hzero
    have ha := hright z hz
    rw [hzero] at ha
    change a c (k - j) = z at ha
    exact ha.symm ▸ hz

theorem horizontalChartDomain_top :
    Specs.YeChenExp.NonreturnCharts.horizontalChartDomain_top_type := by
  change horizontalChartDomain ⊤ = leftHalfPlane
  ext z
  change hyperbolicDistance leftHalfPlane (-1) z < ⊤ ↔ z ∈ leftHalfPlane
  constructor
  · intro h
    by_contra hz
    let paths := {p : Path (-1 : ℂ) z // PiecewiseC1 p ∧ range p ⊆ leftHalfPlane}
    have : IsEmpty paths := ⟨fun p => hz (p.2.2 ⟨1, p.1.target⟩)⟩
    change (⨅ p : paths, hyperbolicLength leftHalfPlane p.val) < ⊤ at h
    simp at h
  · intro hz
    let m := max (-1 : ℝ) z.re
    have hm : m < 0 := max_lt (by norm_num) hz
    let γ := Path.segment (-1 : ℂ) z
    let L : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (-1 : ℂ) z
    have heq : EqOn γ.extend L (Icc (0 : ℝ) 1) := Path.eqOn_extend_segment _ _
    have hL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (L t).re ≤ m := by
      simp only [L, AffineMap.lineMap_apply_module, add_re,
        Complex.smul_re, smul_eq_mul, neg_re, one_re]
      calc
        _ ≤ (1 - t) * m + t * m := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
        _ = m := by ring
    have hγ : PiecewiseC1 γ := by
      refine ⟨1, (fun i => (i.val : ℝ)), ?_, by simp, by simp, ?_⟩
      · intro i j hij
        exact Nat.cast_lt.mpr (Fin.lt_def.mp hij)
      · intro i
        fin_cases i
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.zero_add, Nat.cast_zero, Nat.cast_one]
        rw [contDiffOn_congr heq]
        exact (AffineMap.contDiff_lineMap (𝕜 := ℝ) (-1 : ℂ) z).contDiffOn
    have hrange : range γ ⊆ leftHalfPlane := by
      rintro y ⟨t, rfl⟩
      change (L t).re < 0
      exact (hL t t.property).trans_lt hm
    let C := ENNReal.ofReal ((1 / -m) * ‖z - (-1 : ℂ)‖)
    have hlen : hyperbolicLength leftHalfPlane γ ≤ C := by
      change (∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal (hyperbolicDensity leftHalfPlane (γ.extend t) * ‖deriv γ.extend t‖)) ≤ C
      have hconst : (∫⁻ _ in Icc (0 : ℝ) 1, C) = C := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
        simp
      rw [← hconst, ← restrict_Ioo_eq_restrict_Icc]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht' := Ioo_subset_Icc_self ht
      have he : γ.extend =ᶠ[𝓝 t] L := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using heq (Ioo_subset_Icc_self hu)
      have hd : deriv L t = z - (-1 : ℂ) := AffineMap.hasDerivAt_lineMap.deriv
      rw [heq ht', he.deriv_eq, hd]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (leftHalfPlane_density_le ((hL t ht').trans_lt hm)).trans
        (one_div_le_one_div_of_le (neg_pos.mpr hm) (neg_le_neg (hL t ht')))
    have hdist : hyperbolicDistance leftHalfPlane (-1) z ≤ hyperbolicLength leftHalfPlane γ := by
      let paths := {p : Path (-1 : ℂ) z // PiecewiseC1 p ∧ range p ⊆ leftHalfPlane}
      exact iInf_le (fun p : paths => hyperbolicLength leftHalfPlane p.val) ⟨γ, hγ, hrange⟩
    exact (hdist.trans hlen).trans_lt ENNReal.ofReal_lt_top

private theorem log_iterate_succ_norm (c : Parameter) (k : ℕ) (x : ℂ) :
    Real.log ‖(f c)^[k + 1] x‖ = Real.log ‖(c : ℂ)‖ + ((f c)^[k] x).re := by
  rw [iterate_succ_apply', f, norm_mul, Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr c.property) (Real.exp_ne_zero _), Real.log_exp]

open Specs.YeChenExp.MHorizontal.HorizontalChart (B w) in
private theorem exists_entry_chart (c : Parameter) (δ : ℝ) (hδ : 0 < δ)
    (horbit : ∀ j : ℕ, 0 < j → δ ≤ ‖a c j‖)
    (κ k : ℕ) (x : ℂ)
    (hh : -(κ : ℝ) - Real.log ‖(c : ℂ)‖ < Real.log (δ / ‖(c : ℂ)‖))
    (hentry : ‖(f c)^[k + 1] x‖ < Real.exp (-2 * (κ : ℝ))) :
    ∃ C : HorizontalChart c x,
      C.k = k ∧ C.S = ⊤ ∧ C.h = -(κ : ℝ) - Real.log ‖(c : ℂ)‖ ∧
      (κ : ℝ) < B C ∧
      ∃ g : ℂ → ℂ,
        let U : Set ℂ := {z | z.re < Real.log (δ / ‖(c : ℂ)‖)}
        MarkedLog.IsMarkedInverseBranch c U C.k (w C) x g ∧
        (∀ j ≤ C.k, UnivalentOn U ((f c)^[j] ∘ g) ∧
          ∀ z ∈ U, (f c)^[j] (g z) ≠ 0) ∧
        ∀ ζ ∈ leftHalfPlane,
          C.P ζ = g ((C.h : ℂ) + (B C : ℂ) * ζ + Complex.I * ((w C).im : ℂ)) := by
  let h := -(κ : ℝ) - Real.log ‖(c : ℂ)‖
  let w := (f c)^[k] x
  let B := h - w.re
  have hB : (κ : ℝ) < B := by
    have hlog := Real.log_lt_log (norm_pos_iff.mpr (iterate_ne_zero c.property
      (Nat.succ_pos k) x)) hentry
    rw [log_iterate_succ_norm, Real.log_exp] at hlog
    dsimp [B, h, w]
    linarith
  have hBpos : 0 < B := (Nat.cast_nonneg κ).trans_lt hB
  let U : Set ℂ := {z | z.re < Real.log (δ / ‖(c : ℂ)‖)}
  have hw : w ∈ U := by
    change w.re < _
    dsimp [B] at hBpos
    exact (sub_pos.mp hBpos).trans hh
  obtain ⟨g, hg, hlifts⟩ := exists_nonreturn_inverse c δ hδ horbit k x hw
  let T : ℂ → ℂ := fun ζ => (h : ℂ) + (B : ℂ) * ζ + Complex.I * (w.im : ℂ)
  have hT : MapsTo T leftHalfPlane U := by
    intro ζ hζ
    change ζ.re < 0 at hζ
    change (T ζ).re < _
    have ht : (T ζ).re = h + B * ζ.re := by
      simp [T, Complex.mul_re]
    rw [ht]
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hBpos hζ)).trans hh
  have hTd : Differentiable ℂ T := by dsimp [T]; fun_prop
  have hTi : Injective T := by
    intro y z he
    change (h : ℂ) + (B : ℂ) * y + Complex.I * (w.im : ℂ) =
      (h : ℂ) + (B : ℂ) * z + Complex.I * (w.im : ℂ) at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hBpos.ne')
      (add_left_cancel (add_right_cancel he))
  have hTm : T (-1) = w := by
    apply Complex.ext <;> simp [T, Complex.mul_re, Complex.mul_im, B]
  let C : HorizontalChart c x :=
    { k := k
      h := h
      S := ⊤
      P := g ∘ T
      radius_pos := by simp
      univalent := by
        rw [horizontalChartDomain_top]
        exact ⟨⟨isOpen_lt Complex.continuous_re continuous_const, fun ζ hζ =>
          (hg.2.2.1.1.2 _ (hT hζ)).comp ζ (hTd ζ)⟩, hg.2.2.1.2.comp hTi.injOn hT⟩
      mark := by simp only [comp_apply, hTm]; exact hg.2.1
      lift_eq := by
        intro ζ hζ
        rw [horizontalChartDomain_top] at hζ
        exact hg.2.2.2 (hT hζ) }
  exact ⟨C, rfl, rfl, rfl, hB, g, hg, hlifts, fun _ _ => rfl⟩

theorem exists_nonreturn_charts :
    Specs.YeChenExp.NonreturnCharts.exists_nonreturn_charts_type := by
  classical
  intro c δ R E hδ horbit _ _ hsep hacc
  obtain ⟨ε, hε, hεE⟩ := hsep
  obtain ⟨K, hK⟩ := exists_nat_gt (max (-Real.log δ) (-Real.log ε / 2))
  let r (κ : ℕ) := Real.exp (-2 * (κ : ℝ))
  have hscale (κ : ℕ) (hκ : K ≤ κ) :
      -(κ : ℝ) - Real.log ‖(c : ℂ)‖ < Real.log (δ / ‖(c : ℂ)‖) ∧ r κ ≤ ε := by
    have hk : (K : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr hκ
    have h1 := (le_max_left (-Real.log δ) (-Real.log ε / 2)).trans_lt hK
    have h2 := (le_max_right (-Real.log δ) (-Real.log ε / 2)).trans_lt hK
    constructor
    · rw [Real.log_div hδ.ne' (norm_ne_zero_iff.mpr c.property)]
      linarith
    · change Real.exp (-2 * (κ : ℝ)) ≤ ε
      rw [← Real.exp_log hε, Real.exp_le_exp]
      linarith
  have hhit (κ : ℕ) (x : E) : ∃ k : ℕ, ‖(f c)^[k + 1] x‖ < r κ := by
    have hx := hacc x x.property
    rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently] at hx
    specialize hx (r κ) (Real.exp_pos _)
    simp only [Metric.mem_ball, dist_zero_right, frequently_atTop] at hx
    obtain ⟨j, hj, hjr⟩ := hx 1
    exact ⟨j - 1, by rwa [Nat.sub_add_cancel hj]⟩
  let k (κ : ℕ) (x : E) := Nat.find (hhit κ x)
  have hkMeas (κ : ℕ) : Measurable (k κ) := by
    apply measurable_find
    intro j
    have hcont : Continuous (f c) := continuous_const.mul Complex.continuous_exp
    exact measurableSet_lt ((hcont.iterate (j + 1)).comp continuous_subtype_val).norm.measurable
      measurable_const
  have hex (κ : ℕ) (hκ : K ≤ κ) (x : E) :=
    exists_entry_chart c δ hδ horbit κ (k κ x) x (hscale κ hκ).1 (Nat.find_spec (hhit κ x))
  choose G hG using hex
  let A (κ : ℕ) (x : E) := G (max κ K) (le_max_right κ K) x
  have hA (κ : ℕ) (hκ : K ≤ κ) (x : E) : A κ x = G κ hκ x := by
    simp [A, max_eq_left hκ]
  refine ⟨K, A, ?_, ?_⟩
  · intro κ hκ
    have hlabel : (fun x : E => ((A κ x).k, (A κ x).h)) =
        (fun x : E => (k κ x, -(κ : ℝ) - Real.log ‖(c : ℂ)‖)) :=
      funext fun x => by
        rw [hA κ hκ x]
        exact Prod.ext (hG κ hκ x).1 (hG κ hκ x).2.2.1
    refine ⟨?_, ?_, ?_⟩
    · rw [hlabel]
      exact (hkMeas κ).prodMk measurable_const
    · rw [hlabel]
      exact (countable_range (fun j : ℕ => (j, -(κ : ℝ) - Real.log ‖(c : ℂ)‖))).mono (by
        rintro _ ⟨x, rfl⟩
        exact ⟨k κ x, rfl⟩)
    · intro x
      dsimp only
      rw [hA κ hκ x]
      obtain ⟨hk, hS, hh, hB, hg⟩ := hG κ hκ x
      refine ⟨hS, hh, hh.trans_lt (hscale κ hκ).1, hB, ?_, ?_, hg⟩
      · rw [hk]
        exact Nat.find_spec (hhit κ x)
      · intro j hj
        rw [hk] at hj
        cases j with
        | zero =>
            simpa only [iterate_zero_apply] using (hscale κ hκ).2.trans (hεE x x.property)
        | succ j =>
            exact le_of_not_gt (Nat.find_min (hhit κ x) (Nat.lt_of_succ_le hj))
  · intro x
    constructor
    · apply Tendsto.congr' (f₁ := fun κ : ℕ => -(κ : ℝ) - Real.log ‖(c : ℂ)‖)
      · filter_upwards [eventually_ge_atTop K] with κ hκ
        rw [hA κ hκ x]
        exact (hG κ hκ x).2.2.1.symm
      · exact (tendsto_atBot_add_const_right _ _ (tendsto_neg_atTop_atBot.comp
          tendsto_natCast_atTop_atTop))
    · apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ))
      filter_upwards [eventually_ge_atTop K] with κ hκ
      rw [hA κ hκ x]
      exact (hG κ hκ x).2.2.2.1.le

end YeChenExp
