import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatTraceFailure
import MathGenome.Internal.FourierSobolev.P102.Fractional.LocalizationMultiplier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open MeasureTheory Filter Set Metric P102.Fractional P102.Fractional.LocalizationMultiplier
open scoped ENNReal NNReal Topology ContDiff
namespace JointAnalysis.AN11
namespace Thin
variable {n d : ℕ} {p : ℝ≥0∞} {s : ℝ}

set_option maxHeartbeats 800000

/- Dilating all coordinates by r makes the layers uniformly Lipschitz.
The kernel then costs r^(sp) per row, which is at most r. -/
lemma row {r : ℝ} (hr : 1 ≤ r) {L : ℝ≥0} {f : Domain d → ℂ}
    (hl : LipschitzWith L (fun z : Domain d => f (r⁻¹ • z)))
    (hb : ∀ x, ‖f x‖ ≤ 1) (x : Domain d) {q : ℝ} (hq : 0 < q)
    (hs : 0 < s) (hsp : s*q ≤ 1) :
    (∫⁻ y, density s q f x y) ≤ ENNReal.ofReal r *
      (((L + 2*1 : ℝ≥0) : ℝ≥0∞)^q * radialMass d s q) := by
  have hr0 : 0 < r := by linarith
  let R := ENNReal.ofReal r
  have hR : R ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have ht : R ≠ ⊤ := ENNReal.ofReal_ne_top
  let A := ((L + 2*1 : ℝ≥0) : ℝ≥0∞)^q
  let k := fun z : Domain d => ENNReal.ofReal (radialMajorant d s q (r • x - z))
  have hk : Measurable k :=
    (radialMajorant_measurable d s q).ennreal_ofReal.comp (measurable_const.sub measurable_id)
  have hpow : 0 ≤ (d : ℝ) + s*q := by positivity
  calc
    _ ≤ ∫⁻ y : Domain d, R^((d : ℝ)+s*q) * (A * k (r • y)) := by
      apply lintegral_mono
      intro y
      simp only [density]
      split
      · exact bot_le
      next h =>
        have hn : r • x ≠ r • y := fun e => h (smul_right_injective _ hr0.ne' e)
        have H := multiplier_difference_le (s := s) (M := 1)
          (hl.lipschitzOnWith (s := univ)) (fun z _ => by simpa using hb (r⁻¹ • z))
          hq.le (mem_univ (r • x)) (mem_univ (r • y)) hn
        simp only [inv_smul_smul₀ hr0.ne'] at H
        apply le_trans _ (mul_le_mul_right H (R ^ ((d : ℝ)+s*q)))
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr0.le, ENNReal.ofReal_mul hr0.le,
          ENNReal.mul_rpow_of_nonneg _ _ hpow, div_eq_mul_inv, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (pos_of_ne_zero hR) ht).ne')
            (Or.inl (ENNReal.rpow_ne_top_of_nonneg hpow ht))]
        change _ ≤ R ^ _ * (_ * ((R ^ _)⁻¹ * _))
        rw [← mul_assoc, mul_comm (R ^ _) _, mul_assoc, ← mul_assoc (R ^ _),
          ENNReal.mul_inv_cancel ((ENNReal.rpow_pos (pos_of_ne_zero hR) ht).ne')
            (ENNReal.rpow_ne_top_of_nonneg hpow ht), one_mul]
    _ = R^(s*q) * (A * radialMass d s q) := by
      have hm : Measurable (fun y : Domain d => r • y) := by fun_prop
      have hm2 : Measurable (fun y : Domain d => k (r • y)) := hk.comp hm
      rw [lintegral_const_mul _ (hm2.const_mul A), lintegral_const_mul _ hm2,
        ← lintegral_map hk hm,
        Measure.map_addHaar_smul volume hr0.ne', lintegral_smul_measure, smul_eq_mul,
        show Module.finrank ℝ (Domain d) = d by simp [Domain],
        abs_of_pos (by positivity : 0 < (r ^ d)⁻¹), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow hr0.le, ENNReal.rpow_add _ _ hR ht, ENNReal.rpow_natCast,
        show (∫⁻ z, k z) = radialMass d s q from lintegral_sub_left_eq_self
          (μ := volume) (fun z => ENNReal.ofReal (radialMajorant d s q z)) (r • x)]
      change R^d * R^(s*q) * (A * ((R^d)⁻¹ * _)) = _
      rw [mul_left_comm A, ← mul_assoc, mul_comm (R^d), mul_assoc _ (R^d),
        ENNReal.mul_inv_cancel (pow_ne_zero _ hR) (ENNReal.pow_ne_top ht), mul_one]
    _ ≤ _ := by
      gcongr 1
      simpa using ENNReal.rpow_le_rpow_of_exponent_le
        (show 1 ≤ R by simpa [R] using ENNReal.ofReal_le_ofReal hr) hsp

lemma slab {r : ℝ} (hr : 1 ≤ r) {f : Domain (n+1) → ℂ}
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 2 ∧ |r * x 0| ≤ 2) :
    volume (Function.support f) * ENNReal.ofReal r ≤ 4 * 4^n := by
  have h : 0 < r := by linarith
  let b : Fin (n+1) → ℝ := fun i => if i = 0 then 2/r else 2
  have sub : Function.support f ⊆ WithLp.ofLp ⁻¹' Icc (-b) b := by
    intro x hx
    obtain ⟨hu,hv⟩ := hf x hx
    have aux (i : Fin (n+1)) : |x i| ≤ b i := by
      by_cases hi : i = 0
      · rw [abs_mul, abs_of_pos h, mul_comm] at hv
        simpa [b, hi] using (le_div_iff₀ h).mpr hv
      · simpa [b, hi, Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hu
    exact ⟨fun i => (abs_le.mp (aux i)).1, fun i => (abs_le.mp (aux i)).2⟩
  apply le_trans (mul_le_mul_left (measure_mono sub) _)
  rw [(PiLp.volume_preserving_ofLp _).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, Fin.prod_univ_succ]
  simp [b, show 2/r - -(2/r) = 4/r by ring, show (2:ℝ) - -2 = 4 by norm_num,
    ENNReal.ofReal_div_of_pos h]
  rw [mul_right_comm, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top]

/- Charge each nonzero difference to an endpoint in the slab. Its
volume compensates for the row estimate even when sp = 1. -/
lemma bounds {r : ℝ} (hr : 1 ≤ r) {L : ℝ≥0} {f : Domain (n+1) → ℂ}
    (hm : Measurable f)
    (hl : LipschitzWith L (fun z : Domain (n+1) => f (r⁻¹ • z)))
    (hb : ∀ x, ‖f x‖ ≤ 1)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 2 ∧ |r * x 0| ≤ 2)
    (hq : 0 < p.toReal) (hs : 0 < s) (hsp : s*p.toReal ≤ 1) :
    lpMass (upperHalfSpace n) p f ≤ 4 * 4^n ∧
    energy (upperHalfSpace n) s p f ≤
      2 * (4 * 4^n * (((L + 2*1 : ℝ≥0) : ℝ≥0∞)^p.toReal * radialMass (n+1) s p.toReal)) := by
  classical
  let S := Function.support f
  have hS : MeasurableSet S := hm (measurableSet_singleton (0 : ℂ)).compl
  have hv := slab hr hf
  constructor
  · apply le_trans (b := ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x ∂volume)
    · apply lintegral_mono' Measure.restrict_le_self
      intro x
      by_cases hx : f x = 0
      · simp [hx, ENNReal.zero_rpow_of_pos hq]
      rw [indicator_of_mem (show x ∈ S from hx)]
      exact ENNReal.rpow_le_one (by simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hb x)) hq.le
    rw [lintegral_indicator hS, setLIntegral_const, one_mul]
    exact le_trans (le_mul_of_one_le_right' (by simpa using ENNReal.ofReal_le_ofReal hr)) hv
  let D := density s p.toReal f
  let F := fun x y => S.indicator (fun z => D z y) x
  have hF : Measurable (Function.uncurry F) := by
    change Measurable ((Prod.fst ⁻¹' S).indicator (fun z => D z.1 z.2))
    apply Measurable.indicator _ (measurable_fst hS)
    unfold D density
    apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
    fun_prop
  have hI : (∫⁻ x, ∫⁻ y, F x y) ≤
      4 * 4^n * (((L + 2*1 : ℝ≥0) : ℝ≥0∞)^p.toReal * radialMass (n+1) s p.toReal) := by
    let B := ((L + 2*1 : ℝ≥0) : ℝ≥0∞)^p.toReal * radialMass (n+1) s p.toReal
    apply le_trans (b := ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal r * B) x)
    · apply lintegral_mono
      intro x
      by_cases hx : x ∈ S
      · simp only [F, indicator_of_mem hx]
        exact row hr hl hb x hq hs hsp
      simp [F, hx]
    rw [lintegral_indicator hS, setLIntegral_const, mul_comm, ← mul_assoc]
    exact mul_le_mul_left hv _
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, F x y + F y x := by
      apply lintegral_mono' Measure.restrict_le_self
      intro x
      apply lintegral_mono' Measure.restrict_le_self
      intro y
      change D x y ≤ _
      by_cases hx : x ∈ S
      · exact le_add_right (by simp [F, hx])
      by_cases hy : y ∈ S
      · apply le_add_left
        simp only [F, indicator_of_mem hy, D, density, enorm_sub_rev (f y),
          norm_sub_rev y, eq_comm (a := y)]
        exact le_rfl
      have hx' : f x = 0 := not_ne_iff.mp hx
      have hy' : f y = 0 := not_ne_iff.mp hy
      simp [D, density, hx', hy', ENNReal.zero_rpow_of_pos hq]
    _ ≤ _ := by
      rw [two_mul]
      apply le_trans _ (add_le_add hI hI)
      have eq (x) : (∫⁻ y, F x y + F y x) = (∫⁻ y, F x y) + ∫⁻ y, F y x :=
        lintegral_add_left (hF.comp (measurable_const.prodMk measurable_id) :
          Measurable (F x)) _
      simp_rw [eq]
      rw [lintegral_add_left hF.lintegral_prod_right,
        ← lintegral_lintegral_swap (μ := volume) (ν := volume) hF.aemeasurable]


def bump (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ContDiffBump (0 : E) :=
  ⟨1, 2, by norm_num, by norm_num⟩

def layer (r : ℝ) (x : Domain (n+1)) : ℂ :=
  (bump (Domain (n+1)) x : ℂ) * (bump ℝ (r*x 0) : ℂ)

lemma smooth (r : ℝ) :
    ContDiff ℝ ∞ (layer (n := n) r) ∧ HasCompactSupport (layer (n := n) r) := by
  have hc : ContDiff ℝ ∞ (fun x : Domain (n+1) => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1))).contDiff
  constructor
  · exact (Complex.ofRealCLM.contDiff.comp (bump (Domain (n+1))).contDiff).mul
      (Complex.ofRealCLM.contDiff.comp ((bump ℝ).contDiff.comp (contDiff_const.mul hc)))
  exact ((bump (Domain (n+1))).hasCompactSupport.comp_left
    (show Complex.ofReal 0 = 0 by simp)).mul_right

lemma basic {r : ℝ} (x : Domain (n+1)) : ‖layer r x‖ ≤ 1 ∧
    (layer r x ≠ 0 → ‖x‖ ≤ 2 ∧ |r*x 0| ≤ 2) := by
  unfold layer
  constructor
  · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (bump _).nonneg,
      Real.norm_of_nonneg (bump _).nonneg]
    exact (mul_le_of_le_one_left (bump _).nonneg (bump _).le_one).trans (bump _).le_one
  intro h
  constructor
  · by_contra! hh
    exact h (by rw [(bump _).zero_of_le_dist (x := x) (by rw [dist_zero_right]; exact hh.le)]
                simp)
  by_contra! hh
  exact h (by rw [(bump ℝ).zero_of_le_dist (x := r*x 0)
                    (by rw [dist_zero_right, Real.norm_eq_abs]; exact hh.le)]
              simp)

lemma lip (n : ℕ) : ∃ L : ℝ≥0, ∀ r : ℝ, 1 ≤ r →
    LipschitzWith L (fun z : Domain (n+1) => layer r (r⁻¹ • z)) := by
  let a := bump (Domain (n+1))
  let b := bump ℝ
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport a.hasCompactSupport
    (a.contDiff (n := ⊤)) (by simp)
  obtain ⟨J,hJ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport
    (b.contDiff (n := ⊤)) (by simp)
  refine ⟨K + J, fun r hr => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h : 0 < r := by linarith
  have H (z : Domain (n+1)) : layer r (r⁻¹ • z) = ↑(a (r⁻¹ • z) * b (z 0)) := by
    simp [layer, a, b, PiLp.smul_apply, mul_inv_cancel_left₀ h.ne']
  rw [H,H, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm, NNReal.coe_add, add_mul]
  let X := r⁻¹ • x
  let Y := r⁻¹ • y
  have hxy : dist X Y ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, show X-Y = r⁻¹ • (x-y) from (smul_sub ..).symm,
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr)
  have h0 : dist (x 0) (y 0) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    exact PiLp.norm_apply_le (x-y) 0
  apply le_trans (dist_triangle _ (a Y * b (x 0)) _)
  apply add_le_add
  · rw [dist_eq_norm, ← sub_mul, norm_mul, Real.norm_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_right (norm_nonneg _) b.le_one).trans
      ((hK.dist_le_mul X Y).trans (by gcongr))
  rw [dist_eq_norm, ← mul_sub, norm_mul, Real.norm_of_nonneg a.nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) a.le_one).trans
    ((hJ.dist_le_mul (x 0) (y 0)).trans (by gcongr))

/- On the support of the new summand the old mass tends to zero by
dominated convergence. Off that support the old integrand is unchanged. -/
lemma mass_step {α : Type} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℂ} {g : ℕ → α → ℂ} (hf : Measurable f) (hg : ∀ k, Measurable (g k))
    (hz : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, g k x = 0)
    {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞}
    (hfin : (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ≠ ⊤)
    (hB : ∀ k, (∫⁻ x, ‖g k x‖ₑ ^ q ∂μ) ≤ B) :
    ∀ᶠ k in atTop, (∫⁻ x, ‖f x + g k x‖ₑ ^ q ∂μ) ≤
      (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) + 2^q * (1+B) := by
  classical
  let F := fun x => ‖f x‖ₑ ^ q
  let H := fun k => (Function.support (g k)).indicator F
  have hm : Measurable F := hf.enorm.pow_const _
  have hm' (k) : Measurable (H k) := hm.indicator ((hg k) (measurableSet_singleton (0 : ℂ)).compl)
  have ht : Tendsto (fun k => ∫⁻ x, H k x ∂μ) atTop (𝓝 0) := by
    have t := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0) F hm'
      (fun k => ae_of_all μ fun x => indicator_le_self _ _ x ) hfin (by
        filter_upwards [hz] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [hx] with k hk
        simp [H,hk])
    simpa using t
  filter_upwards [ENNReal.tendsto_nhds_zero.mp ht 1 zero_lt_one] with k hk
  calc
    _ ≤ ∫⁻ x, F x + 2^q * (H k x + ‖g k x‖ₑ ^ q) ∂μ := by
      apply lintegral_mono
      intro x
      by_cases h : g k x = 0
      · simp [h,F]
      apply le_add_left
      rw [show H k x = F x from indicator_of_mem (show x ∈ Function.support (g k) from h) _]
      exact (ENNReal.rpow_le_rpow (enorm_add_le _ _) hq.le).trans
        (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hq.le)
    _ ≤ _ := by
      rw [lintegral_add_left hm, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le (by norm_num)),
        lintegral_add_left (hm' k)]
      exact add_le_add le_rfl (mul_le_mul_right (add_le_add hk (hB k)) _)

def seq (k : ℕ) : Domain (n+1) → ℂ := layer (k+1 : ℝ)

lemma vanishes (n : ℕ) : ∀ᵐ x ∂domainMeasure (upperHalfSpace n),
    ∀ᶠ k in atTop, seq k x = 0 := by
  have h : MeasurableSet (upperHalfSpace n) :=
    measurableSet_lt measurable_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1))).continuous.measurable
  filter_upwards [ae_restrict_mem (μ := volume) h] with x hx
  change 0 < x 0 at hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / x 0))] with k hk
  by_contra e
  have hb := ((basic (r := (k+1 : ℝ)) x).2 e).2
  have := (div_lt_iff₀ hx).mp hk
  nlinarith [le_abs_self (((k:ℝ)+1)*x 0)]

lemma pairVanishes (n : ℕ) : ∀ᵐ z ∂pairMeasure (upperHalfSpace n) s p,
    ∀ᶠ k in atTop, increment (seq k) z = 0 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (vanishes n),
    Measure.quasiMeasurePreserving_snd.ae (vanishes n)] with z hx hy
  filter_upwards [hx,hy] with k h1 h2
  simp [increment, h1,h2]


lemma onFace {x : Domain n} (hx : ‖x‖ ≤ 1) (k : ℕ) : seq k (flatFace x) = 1 := by
  have h : ‖flatFace x‖ = ‖x‖ := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ, flatFace]
  have ha := (bump (Domain (n+1))).one_of_mem_closedBall (x := flatFace x)
    (by rw [mem_closedBall, dist_zero_right,h]; exact hx)
  have hb := (bump ℝ).one_of_mem_closedBall (x := 0)
    (by rw [mem_closedBall,dist_self]; exact (bump ℝ).rIn_pos.le)
  unfold seq layer
  rw [ha, show flatFace x 0 = 0 by simp [flatFace], mul_zero, hb]
  simp

/- Choose the next scale simultaneously for the function and its increment.
This bounds both p-th powers by a constant times the number of layers. -/
lemma sums (n : ℕ) (hq : 1 < p.toReal) (hs : 0 < s) (hsp : s ≤ 1 / p.toReal) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ, ∃ f : Domain (n+1) → ℂ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x : Domain n, ‖x‖ ≤ 1 → f (flatFace x) = j) ∧
      lpMass (upperHalfSpace n) p f ≤ j*C ∧ energy (upperHalfSpace n) s p f ≤ j*C := by
  have hq0 : 0 < p.toReal := by linarith
  have hs1 : s < 1 := hsp.trans_lt ((div_lt_iff₀ hq0).mpr (by simpa using hq))
  obtain ⟨L,hL⟩ := lip n
  let A : ℝ≥0∞ := 4 * 4^n
  let B := 2 * (A * (((L + 2*1 : ℝ≥0) : ℝ≥0∞)^p.toReal * radialMass (n+1) s p.toReal))
  let C := (2:ℝ≥0∞)^p.toReal * (1+A) + (2:ℝ≥0∞)^p.toReal * (1+B)
  have hC : C ≠ ⊤ := by
    have hI := (radialMass_lt_top (d := n+1) (by omega) hs hs1 hq0).ne
    have ht := ENNReal.rpow_ne_top_of_nonneg hq0.le
      (show ((L + 2*1 : ℝ≥0) : ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top)
    have ht' := ENNReal.rpow_ne_top_of_nonneg hq0.le (show (2 : ℝ≥0∞) ≠ ⊤ by norm_num)
    unfold C B A
    finiteness
  have hm (k : ℕ) : Measurable (seq (n := n) k) := (smooth _).1.continuous.measurable
  have hi (k : ℕ) : Measurable (increment (seq (n := n) k)) :=
    ((hm k).comp measurable_fst).sub ((hm k).comp measurable_snd)
  have hbound (k : ℕ) : lpMass (upperHalfSpace n) p (seq k) ≤ A ∧
      energy (upperHalfSpace n) s p (seq k) ≤ B :=
    bounds (r := (k+1 : ℝ)) (by simp) (hm k) (hL _ (by simp)) (fun x => (basic x).1)
      (fun x => (basic x).2) hq0 hs ((le_div_iff₀ hq0).mp hsp)
  refine ⟨C,hC,fun j => ?_⟩
  induction j with
  | zero =>
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, ?_, ?_⟩ <;>
      simp [lpMass,energy,ENNReal.zero_rpow_of_pos hq0]
  | succ j ih =>
    obtain ⟨f,hf,hc,ht,hmass,he⟩ := ih
    have hj : (j : ℝ≥0∞)*C < ⊤ := ENNReal.mul_lt_top (by finiteness) (lt_top_iff_ne_top.mpr hC)
    have mf := hf.continuous.measurable
    have mi : Measurable (increment f) :=
      (mf.comp measurable_fst).sub (mf.comp measurable_snd)
    have t := mass_step (domainMeasure (upperHalfSpace n)) mf hm (vanishes n) hq0
      (hmass.trans_lt hj).ne (fun k => (hbound k).1)
    have u := mass_step (pairMeasure (upperHalfSpace n) s p) mi hi (pairVanishes n) hq0
      (B := B) (by rw [integral_increment_eq_energy mf.aestronglyMeasurable]; exact (he.trans_lt hj).ne)
      (fun k => by rw [integral_increment_eq_energy (hm k).aestronglyMeasurable]; exact (hbound k).2)
    obtain ⟨k,hk,hu⟩ := (t.and u).exists
    refine ⟨f + seq k,hf.add (smooth _).1,hc.add (smooth _).2,fun x hx => ?_,?_,?_⟩
    · simp [ht x hx,onFace hx]
    · rw [Nat.cast_succ,add_mul,one_mul]
      exact hk.trans (add_le_add hmass le_self_add)
    rw [Nat.cast_succ,add_mul,one_mul,
      ← integral_increment_eq_energy (mf.add (hm k)).aestronglyMeasurable]
    rw [integral_increment_eq_energy mf.aestronglyMeasurable] at hu
    have e (z) : increment (f + seq k) z = increment f z + increment (seq k) z := by
      simp [increment,add_sub_add_comm]
    simp_rw [e]
    exact hu.trans (add_le_add he le_add_self)

lemma graphs (n : ℕ) [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p < ⊤)
    (hq : 1 < p.toReal) (hs : 0 < s) (hsp : s ≤ 1 / p.toReal) :
    ∃ C : ℝ, ∀ j : ℕ, ∃ (f : Domain (n+1) → ℂ) (v : Space ℂ (upperHalfSpace n) s p),
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x : Domain n, ‖x‖ ≤ 1 → f (flatFace x) = j) ∧
      ⇑(firstProjection v) =ᵐ[domainMeasure (upperHalfSpace n)] f ∧
      ‖v‖ ≤ (j:ℝ)^(1/p.toReal) * C) := by
  obtain ⟨C,hC,H⟩ := sums n hq hs hsp
  let a := 1/p.toReal
  have ha : 0 ≤ a := hs.le.trans hsp
  refine ⟨C.toReal^a + C.toReal^a,fun j => ?_⟩
  obtain ⟨f,hf,hc,ht,hm,he⟩ := H j
  have hj : (j:ℝ≥0∞)*C < ⊤ := ENNReal.mul_lt_top (by finiteness) (lt_top_iff_ne_top.mpr hC)
  have hme : AEStronglyMeasurable f (domainMeasure (upperHalfSpace n)) :=
    hf.continuous.aestronglyMeasurable
  have eq : eLpNorm f p (domainMeasure (upperHalfSpace n)) =
      lpMass (upperHalfSpace n) p f ^ a :=
    eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans hp).ne' hpt.ne hme
  have hl : MemLp f p (domainMeasure (upperHalfSpace n)) := by
    unfold MemLp
    rw [eq]
    exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg ha (hm.trans_lt hj).ne)
  obtain ⟨v,hv,hn⟩ := exists_space_representative hpt.ne hl (he.trans_lt hj)
  refine ⟨f,v,hf,hc,ht,hv,?_⟩
  have aux (x : ℝ≥0∞) (hx : x ≤ (j:ℝ≥0∞)*C) : (x^a).toReal ≤ (j:ℝ)^a * C.toReal^a := by
    rw [← ENNReal.toReal_rpow, ← Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
    apply Real.rpow_le_rpow ENNReal.toReal_nonneg _ ha
    simpa using ENNReal.toReal_mono hj.ne hx
  rw [hn,eq,mul_add]
  exact add_le_add (aux _ hm) (aux _ he)

def testBump (n : ℕ) : ContDiffBump (0 : Domain n) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

def test (n : ℕ) : P102.U4.TestSpace ℂ (⊤ : TopologicalSpace.Opens (Domain n)) :=
  ⟨fun x => ↑(testBump n x), Complex.ofRealCLM.contDiff.comp (testBump n).contDiff,
    (testBump n).hasCompactSupport.comp_left (show Complex.ofReal 0 = 0 by simp),
    subset_univ _⟩

lemma pairing (n : ℕ) : ∃ I : ℝ, 0 < I ∧ ∀ (f : Domain (n+1) → ℂ) (c : ℂ),
    (∀ x : Domain n, ‖x‖ ≤ 1 → f (flatFace x) = c) →
    ‖∫ x : Domain n, f (flatFace x) * test n x‖ = ‖c‖ * I := by
  let b := testBump n
  have hi : 0 < ∫ x, b x :=
    b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero b.hasCompactSupport
      (fun _ => b.nonneg) (x := 0) (by rw [b.one_of_mem_closedBall
        (by rw [mem_closedBall,dist_self]; exact b.rIn_pos.le)]; norm_num)
  refine ⟨_, hi, fun f c h => ?_⟩
  have eq (x : Domain n) : f (flatFace x) * test n x = c * (b x : ℂ) := by
    change f (flatFace x) * (b x : ℂ) = _
    by_cases hx : ‖x‖ ≤ 1
    · rw [h x hx]
    rw [b.zero_of_le_dist (x := x) (by rw [dist_zero_right]; exact le_of_not_ge hx)]
    simp
  simp_rw [eq]
  rw [integral_const_mul,integral_complex_ofReal,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hi.le]

end Thin

open Thin in
theorem flatTraceFailure : Expected.flatTraceFailure := by
  intro n _ p inst hp hpt s hs hsp
  have hq : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt.ne).mpr hp
  obtain ⟨C,H⟩ := graphs n hp hpt hq hs hsp
  choose f v hv using H
  obtain ⟨I,hI,hpair⟩ := pairing n
  let a := 1 / p.toReal
  have ha : a < 1 := (div_lt_iff₀ (by linarith : 0 < p.toReal)).mpr (by simpa using hq)
  let b := (a+1)/2
  have hab : 0 < b-a := by unfold b; linarith
  have hb : 0 < 1-b := by unfold b; linarith
  let N := fun j : ℕ => j+1
  let r := fun j => (N j : ℝ)
  have hr (j) : 0 < r j := by unfold r N; positivity
  have ht : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  let c := fun j => ((r j ^ (-b) : ℝ) : ℂ)
  have hc (j) : ‖c j‖ = r j ^ (-b) := by
    rw [show c j = ↑(r j ^ (-b)) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (hr j).le _)]
  refine ⟨test n,fun j => c j • f (N j),fun j => c j • v (N j), ?_, ?_, ?_⟩
  · intro j
    obtain ⟨hd,hk,_,he,_⟩ := hv (N j)
    refine ⟨contDiff_const.smul hd, ?_, ?_⟩
    · exact hk.smul_left (f := fun _ => c j)
    rw [map_smul]
    exact (Lp.coeFn_smul _ _).trans (he.const_smul _)
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim : Tendsto (fun j => r j ^ (-(b-a)) * C) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hab).comp ht).mul_const C
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hlim
    rw [norm_smul,hc, show -(b-a) = -b+a by ring, Real.rpow_add (hr j), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv (N j)).2.2.2.2 (Real.rpow_nonneg (hr j).le _)
  · have hlim := ((tendsto_rpow_atTop hb).comp ht).atTop_mul_const hI
    apply hlim.congr'
    filter_upwards with j
    rw [hpair _ (c j * (N j : ℂ)) (fun x hx => by
      rw [Pi.smul_apply,smul_eq_mul,(hv (N j)).2.2.1 x hx]), norm_mul,hc,
      Complex.norm_natCast]
    change r j ^ (1-b) * I = r j ^ (-b) * r j * I
    rw [show 1-b = -b+1 by ring, Real.rpow_add (hr j), Real.rpow_one]

end JointAnalysis.AN11
