import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PeetreIntegral
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ScaledKernels
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open P102.Specs.U3 (Euclidean WeakTempered Test)
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.ScaledKernels
open Specs.JointAnalysis.AN11.Peetre
open AN06.Fourier.Tempered (regularFunction regularFunction_apply)
namespace JointAnalysis.AN11.Peetre
variable {d : ℕ} [NeZero d] {a : Axis d}

omit [NeZero d] in
private lemma unique {u : WeakTempered d} {f g : Euclidean d → ℂ}
    (hf : Represents u f) (hg : Represents u g) : f = g := by
  obtain ⟨hf,ef⟩ := hf
  obtain ⟨hg,eg⟩ := hg
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hf.1.continuous hg.1.continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    hf.1.continuous.locallyIntegrable hg.1.continuous.locallyIntegrable
  intro k hk hc
  let ψ : Test d := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hk)
  exact (regularFunction_apply hf ψ).symm.trans
    ((congrArg (fun v : WeakTempered d => v ψ) (ef.trans eg.symm)).trans
      (regularFunction_apply hg ψ))

private lemma rhoNN (a : Axis d) (x : Euclidean d) : 0 ≤ rho a x :=
  (Real.rpow_nonneg (abs_nonneg _) _).trans
    (le_ciSup (Set.finite_range (fun i => |x i| ^ (1 / a i))).bddAbove (0 : Fin d))

private lemma wp (a : Axis d) (j : ℕ) (b : ℝ) (x : Euclidean d) :
    0 < weight a j b x := by
  have := rhoNN a x
  unfold weight
  positivity

private lemma wsub (ha : Valid a) (j : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (x y u : Euclidean d) :
    weight a j b (x-u) ≤ weight a j b y * weight a j b (x-y-u) := by
  have h := Diagonal.subadditive ha y (x-y-u)
  rw [show y + (x-y-u) = x-u by abel] at h
  have h₁ := rhoNN a y
  have h₂ := rhoNN a (x-y-u)
  have h₃ := rhoNN a (x-u)
  unfold weight
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hb
  have he := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ)^j)
  nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ (2 : ℝ)^j) h₁)
    (mul_nonneg (by positivity : 0 ≤ (2 : ℝ)^j) h₂)]

private lemma decay (ha : Valid a) {b : ℝ} (K : Test d) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖K z‖ * (1 + rho a z)^b ≤ C := by
  obtain ⟨n,hn⟩ := exists_nat_ge b
  let A := ((Finset.Iic (n, (0 : ℕ))).sup fun m => SchwartzMap.seminorm ℂ m.1 m.2) K
  refine ⟨2^n * (2^n * A) + 1, by have : 0 ≤ A := apply_nonneg _ _; positivity, fun z => ?_⟩
  have hρ : rho a z ≤ 1 + ‖z‖ := by
    apply ciSup_le
    intro i
    have hi := ha i
    have hi' : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    refine (Real.rpow_le_rpow (abs_nonneg _) (show |z i| ≤ 1 + ‖z‖ by linarith)
      (by exact div_nonneg zero_le_one (by linarith : 0 ≤ a i))).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + ‖z‖ by simp)
      (show 1 / a i ≤ 1 by rw [div_le_iff₀ (by linarith : 0 < a i)]; simpa)
  have H : (1 + ‖z‖)^n * ‖K z‖ ≤ 2^n * A := by
    simpa [A] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
      (m := (n,0)) (k := n) (n := 0) le_rfl le_rfl K z
  have hz := rhoNN a z
  have h := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + rho a z by linarith) hn
  rw [Real.rpow_natCast] at h
  refine (mul_le_mul_of_nonneg_left (h.trans (pow_le_pow_left₀ (by positivity)
    (show 1 + rho a z ≤ 2 * (1 + ‖z‖) by linarith [norm_nonneg z]) n)) (norm_nonneg _)).trans ?_
  rw [mul_pow]
  linarith [mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (2 : ℝ)^n)]

private lemma splitBound {G K W Y Z C T P r : ℝ} (hG : 0 ≤ G) (hK : 0 ≤ K)
    (hW : 0 < W) (hY : 0 < Y) (hZ : 0 < Z) (hr : 0 < r) (hr' : r < 1)
    (hs : W ≤ Y * Z) (hk : K * Z ≤ T * C) (hp : G / W ≤ P) :
    Y⁻¹ * (K * G) ≤ P^(1-r) * (C * (T * (G/W)^r)) := by
  have h : 0 ≤ G / W := by positivity
  have he : (G/W)^(1-r) * (G/W)^r = G/W := by
    rw [← Real.rpow_add_of_nonneg h (by linarith) hr.le, sub_add_cancel, Real.rpow_one]
  have hw : Y⁻¹ * W ≤ Z := (inv_mul_le_iff₀ hY).mpr hs
  calc
    _ = (K * (Y⁻¹ * W)) * (G/W) := by field_simp
    _ ≤ (T*C) * (G/W) := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hw hK).trans hk) h
    _ = (T*C) * ((G/W)^(1-r) * (G/W)^r) := by rw [he]
    _ ≤ (T*C) * (P^(1-r) * (G/W)^r) := by
      have ht := (mul_nonneg hK hZ.le).trans hk
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow h hp (by linarith)) (by positivity)) ht
    _ = _ := by ring

private lemma first (ha : Valid a) {b r C : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (hr' : r < 1) (hc : 0 < C) (m : Symbol d)
    (hK : ∀ z, ‖kernel m z‖ * (1 + rho a z)^b ≤ C)
    (j : ℕ) (g : Euclidean d → ℂ)
    (hre : ∀ z, g z = ∫ u, kernel (rescale a j m) (z-u) * g u)
    (x : Euclidean d) (hf : maximalRatio a j b g x < ∞) :
    maximalRatio a j b g x ^ r ≤ ENNReal.ofReal C * potential a j b r g x := by
  let P := maximalRatio a j b g x
  change P < ∞ at hf
  change P ^ r ≤ _
  by_cases hp : P = 0
  · rw [hp, ENNReal.zero_rpow_of_pos hr]
    exact bot_le
  have hpr : P ^ (1-r) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hf.ne
  have hpz : P ^ (1-r) ≠ 0 := by
    exact (ENNReal.rpow_pos (pos_of_ne_zero hp) hf.ne).ne'
  apply (ENNReal.mul_le_mul_iff_right hpz hpr).mp
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hr.le, sub_add_cancel, ENNReal.rpow_one]
  refine iSup_le fun y => ?_
  have hy := wp a j b y
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ofReal_norm, hre (x-y)]
  refine (mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _).trans ?_
  unfold potential
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ hpr]
  apply lintegral_mono
  intro u
  have hw := wp a j b (x-u)
  have hpu : ‖g u‖ / weight a j b (x-u) ≤ P.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp
    simpa only [P, maximalRatio, sub_sub_cancel] using (le_iSup (fun y => ENNReal.ofReal (‖g (x-y)‖ / weight a j b y)) (x-u))
  have hk : ‖kernel (rescale a j m) (x-y-u)‖ * weight a j b (x-y-u) ≤
      ((2 : ℝ)^j)^Q a * C := by
    rw [ScaledKernels.scaling, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Diagonal.homogeneous ha (by positivity : 0 < (2 : ℝ)^j), weight] using
      hK (dilation a (2^j) (x-y-u))
  have he := splitBound (norm_nonneg _) (norm_nonneg _) hw hy (wp a j b (x-y-u))
    hr hr' (wsub ha j hb x y u) hk hpu
  dsimp only
  rw [← ofReal_norm, norm_mul, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hc.le]
  have e : P ^ (1-r) = ENNReal.ofReal (P.toReal ^ (1-r)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
      ENNReal.ofReal_toReal hf.ne]
  rw [e, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal he

private lemma shellScalar {T L A G V b r q : ℝ} (ht : 0 < T) (hl : 0 < L)
    (ha : 0 < A) (hg : 0 ≤ G) (hv : 0 < V) (hb : 0 ≤ b) (hr : 0 < r)
    (hle : L ≤ 2*A) :
    T^q * (G / A^b)^r ≤
      (V * (2:ℝ)^(b*r) * L^(q-b*r) / (V * (L/T)^q)) * G^r := by
  have hh := Real.rpow_le_rpow hl.le hle (mul_nonneg hb hr.le)
  rw [Real.mul_rpow (by norm_num) ha.le] at hh
  rw [Real.div_rpow hg (by positivity), ← Real.rpow_mul ha.le,
    Real.rpow_sub hl, Real.div_rpow hl.le ht.le]
  have htq : 0 < T^q := by positivity
  have hlq : 0 < L^q := by positivity
  have hlb : 0 < L^(b*r) := by positivity
  have hab : 0 < A^(b*r) := by positivity
  field_simp
  all_goals nlinarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ G^r)]

omit [NeZero d] in
private lemma measurableBox (a : Axis d) (x : Euclidean d) (s : ℝ) :
    MeasurableSet (box a x s) := by
  simp only [box, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_Ioo.preimage (by fun_prop : Measurable (fun y : Euclidean d => y i)))

private lemma second (ha : Valid a) {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (j : ℕ) (g : Euclidean d → ℂ) (hg : Continuous g) (x : Euclidean d) :
    potential a j b r g x ≤ ENNReal.ofReal ((2:ℝ)^d * 2^(b*r)) * shells a j b r g x := by
  let T := (2:ℝ)^j
  let L := fun l : ℕ => (2:ℝ)^l
  let D := (2:ℝ)^d * 2^(b*r)
  let B := fun l => box a x (L l / T)
  let c := fun l => D * L l ^ (Q a - b*r) / ((2:ℝ)^d * (L l / T)^Q a)
  let F := fun u => ENNReal.ofReal (‖g u‖ ^ r)
  let H := fun l => (B l).indicator (fun u => ENNReal.ofReal (c l) * F u)
  have ht : 0 < T := by unfold T; positivity
  have hl (l) : 0 < L l := by unfold L; positivity
  have hm (l) : MeasurableSet (B l) := measurableBox _ _ _
  have hF : Measurable F := by unfold F; fun_prop
  have hH (l) : AEMeasurable (H l) volume :=
    ((measurable_const.mul hF).indicator (hm l)).aemeasurable
  refine le_trans (b := ∫⁻ u, ∑' l, H l u) ?_ ?_
  · apply lintegral_mono
    intro u
    have hn := rhoNN a (x-u)
    have h1 : 1 ≤ 1 + T * rho a (x-u) := le_add_of_nonneg_right (by positivity)
    obtain ⟨n,hn₁,hn₂⟩ := exists_nat_pow_near h1 (by norm_num : (1:ℝ) < 2)
    have hu : u ∈ B (n+1) := by
      unfold B
      rw [← Diagonal.ball ha x (div_pos (hl _) ht)]
      change rho a (u-x) < L (n+1) / T
      have he : rho a (u-x) = rho a (x-u) := by
        rw [← neg_sub x u]
        simp only [rho, PiLp.neg_apply, abs_neg]
      rw [he, lt_div_iff₀ ht]
      unfold L
      linarith
    refine le_trans ?_ (ENNReal.le_tsum (f := fun l => H l u) (n+1))
    unfold H
    rw [Set.indicator_of_mem hu]
    have hc : 0 ≤ c (n+1) := by unfold c D L; positivity
    unfold F
    rw [← ENNReal.ofReal_mul hc]
    apply ENNReal.ofReal_le_ofReal
    exact shellScalar ht (hl (n+1)) (show 0 < 1 + T * rho a (x-u) by positivity)
      (norm_nonneg _) (by positivity : 0 < (2:ℝ)^d) hb hr
      (by unfold L; rw [pow_succ]; linarith)
  · rw [lintegral_tsum hH, shells, ← ENNReal.tsum_mul_left]
    apply le_of_eq
    apply tsum_congr
    intro l
    have hL := hl l
    change (∫⁻ u, H l u) = ENNReal.ofReal D *
      (ENNReal.ofReal (L l ^ (Q a - b*r)) * ∫⁻ u, F u ∂cond volume (B l))
    have hv : volume (B l) = ENNReal.ofReal ((2:ℝ)^d * (L l / T)^Q a) :=
      Diagonal.volumeBox a x (div_pos hL ht)
    have hd : 0 < D := by unfold D; positivity
    unfold H ProbabilityTheory.cond c
    rw [lintegral_indicator (hm l), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_smul_measure, smul_eq_mul, hv, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_mul hd.le, div_eq_mul_inv, mul_assoc, mul_assoc]

theorem estimate : estimateType := by
  intro d hd a ha C₀ b r hr hr' hbr
  have hq : 0 ≤ Q a := Finset.sum_nonneg fun i _ => zero_le_one.trans (ha i)
  have hb := (div_nonneg hq hr.le).trans hbr.le
  obtain ⟨m,hm⟩ := ScaledKernels.cutoff ha C₀
  obtain ⟨C,hc,hK⟩ := decay (b := b) ha (kernel m)
  refine ⟨C,(2:ℝ)^d * 2^(b*r),hc,by positivity,?_⟩
  intro j u hu
  let φ := fun _ : ℕ => rescale a j m
  have hu' : block φ j u = u := ScaledKernels.reproduce ha C₀ j m hm u hu
  obtain ⟨⟨h,hf⟩,_,hev⟩ := ScaledKernels.action φ u j
  have hrep : Represents u (blockFun φ u j) := ⟨h,hf.trans hu'⟩
  refine ⟨⟨_,hrep⟩,?_⟩
  intro g hg x hx
  have e := unique hg hrep
  obtain ⟨hg,eg⟩ := hg
  refine ⟨first ha hb hr hr' hc m hK j g ?_ x hx, second ha hb hr j g hg.1.continuous x⟩
  intro z
  obtain ⟨ψ,hψ,he⟩ := hev z
  rw [congrFun e z, he, ← eg, regularFunction_apply]
  apply integral_congr_ae
  filter_upwards with v
  rw [hψ]

end JointAnalysis.AN11.Peetre
