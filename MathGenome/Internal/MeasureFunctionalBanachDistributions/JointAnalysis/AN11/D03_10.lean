import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.DerivativePointwise
import MathGenome.Internal.FourierSobolev.P102.U4.WholeSpaceDensity
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.HardyLittlewood
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

noncomputable section
open P102.U4 MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff
namespace JointAnalysis.AN11

private lemma balance {m j : ℕ} (hj : 1 ≤ j) (hm : j < m)
    {A B X C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C)
    (h : ∀ t : ℝ, 0 < t → X ≤ C * (A / t^j + t^(m-j) * B)) :
    X ≤ 2 * C * A ^ (1 - (j : ℝ)/m) * B ^ ((j : ℝ)/m) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hm' : (j : ℝ) < m := by exact_mod_cast hm
  have hm0 := hj'.trans hm'
  let r := (j : ℝ)/m
  have hr : 0 < r := div_pos hj' hm0
  have hs : 0 < 1-r := sub_pos.mpr ((div_lt_one hm0).mpr hm')
  have aux (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : A ≤ a) (hb' : B ≤ b) :
      X ≤ 2*C*a^(1-r)*b^r := by
    let t := (a/b) ^ (1/(m : ℝ))
    have ht : 0 < t := by unfold t; positivity
    have pow (k : ℕ) : t^k = (a/b)^((k : ℝ)/m) := by
      unfold t
      rw [← Real.rpow_mul_natCast (by positivity)]
      congr 1
      ring
    have htm : t^m = a/b := by rw [pow, div_self hm0.ne', Real.rpow_one]
    have htb : t^(m-j)*b = a/t^j := by
      rw [eq_div_iff (by positivity : t^j ≠ 0), mul_right_comm, ← pow_add,
        Nat.sub_add_cancel hm.le, htm, div_mul_cancel₀ _ hb.ne']
    refine (h t ht).trans ((show C * (A / t^j + t^(m-j) * B) ≤
      C * (a / t^j + t^(m-j) * b) by gcongr).trans ?_)
    rw [htb, pow, Real.rpow_sub ha, Real.rpow_one, Real.div_rpow ha.le hb.le]
    unfold r
    apply le_of_eq
    field_simp
    ring
  have hc : Continuous (fun e : ℝ => 2*C*(A+e)^(1-r)*(B+e)^r) := by
    fun_prop (disch := positivity)
  have ht := hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  simpa using (ge_of_tendsto (show Tendsto _ (𝓝[>] (0:ℝ)) _ from ht)
    (show ∀ᶠ e : ℝ in 𝓝[>] 0, X ≤ 2*C*(A+e)^(1-r)*(B+e)^r from by
      filter_upwards [self_mem_nhdsWithin] with e he
      change 0 < e at he
      exact aux _ _ (by positivity) (by positivity) (by linarith) (by linarith)))

variable {d m j : ℕ} {𝕜 : Type} [RCLike 𝕜]

private lemma integrateBalance {p C A : ℝ} (hp : 1 < p) (hj : 1 ≤ j) (hm : j < m)
    (hC : 0 < C) (hA : 0 ≤ A) {f : Space d → 𝕜} (hf : AEStronglyMeasurable f volume)
    {M : Space d → ℝ≥0∞} (hM : ∀ᵐ x ∂volume, M x < ⊤)
    (hMm : MemLp (fun x => (M x).toReal) (ENNReal.ofReal p) volume)
    (h : ∀ x, ∀ t : ℝ, 0 < t → ‖f x‖ₑ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (A/t^j) + ENNReal.ofReal (t^(m-j)) * M x)) :
    eLpNorm f (ENNReal.ofReal (m*p/j)) volume ≤ ENNReal.ofReal (2*C) *
      ENNReal.ofReal A ^ (1-(j:ℝ)/m) *
      eLpNorm (fun x => (M x).toReal) (ENNReal.ofReal p) volume ^ ((j:ℝ)/m) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hm' : (j : ℝ) < m := by exact_mod_cast hm
  have hm0 := hj'.trans hm'
  have hr := div_pos hj' hm0
  have hs := sub_pos.mpr ((div_lt_one hm0).mpr hm')
  have hp0 := zero_lt_one.trans hp
  have he : ENNReal.ofReal (m*p/j) * ENNReal.ofReal ((j:ℝ)/m) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [ENNReal.ofReal_rpow_of_nonneg hA hs.le, ← ENNReal.ofReal_mul (by positivity)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x => ‖(M x).toReal‖ ^ ((j:ℝ)/m))
    (c := 2*C*A^(1-(j:ℝ)/m)) hf ?_ _).trans ?_
  swap
  · rw [eLpNorm_norm_rpow _ hMm.aestronglyMeasurable hr, he]
  filter_upwards [hM] with x hx
  simp only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg ((j:ℝ)/m))]
  apply balance hj hm hA ENNReal.toReal_nonneg hC
  intro t ht
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_norm, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hx.ne]
  exact h x t ht

private lemma mollifyBound {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hq : 1 ≤ q)
    (f : DomainLp 𝕜 (⊤ : Opens (Space d)) p) (hf : MemLp (f : Space d → 𝕜) q volume)
    (ε : ℝ) :
    let g := localConvolution (regularDistribution ⊤ f) (sobolevMollifierKernel d 𝕜 ε)
    MemLp g q volume ∧ eLpNorm g q volume ≤ eLpNorm (f : Space d → 𝕜) q volume := by
  let k := sobolevMollifierKernel d 𝕜 ε
  have hi : Integrable (k : Space d → 𝕜) volume :=
    k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport
  have hk : eLpNorm (k : Space d → 𝕜) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_enorm hi.1, ← ofReal_integral_norm_eq_lintegral_enorm hi]
    have hn (x : Space d) : ‖k x‖ = (sobolevMollifierBump d ε).normed volume x := by
      change ‖((sobolevMollifierBump d ε).normed volume x : 𝕜)‖ = _
      rw [RCLike.norm_ofReal, abs_of_nonneg (ContDiffBump.nonneg_normed _ _)]
    simp_rw [hn, ContDiffBump.integral_normed, ENNReal.ofReal_one]
  have hy := P102.U2.Young.young volume le_rfl hq hq (by simp)
    (memLp_one_iff_integrable.mpr hi) hf
  have hn := hy.2.2.1
  rw [hk, one_mul] at hn
  dsimp only
  rw [localConvolution_regular_whole (hf.locallyIntegrable hq)]
  exact ⟨hy.2.1, hn⟩

private def indices (d m : ℕ) := Finset.univ.filter (fun α : SobolevIndex d m => α.val.card = m)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
private def weakSum (u : Sobolev 𝕜 (⊤ : Opens (Space d)) m p) (x : Space d) :=
  ∑ α ∈ indices d m, ‖sobolevDerivative u α x‖

private def smoothAt (u : Sobolev 𝕜 (⊤ : Opens (Space d)) m p) (ε : ℝ) :=
  localConvolution (regularDistribution ⊤ (sobolevUnderlying u)) (sobolevMollifierKernel d 𝕜 ε)

private lemma derivativeBound (u : Sobolev 𝕜 (⊤ : Opens (Space d)) m p) (ε : ℝ)
    (α : SobolevIndex d m) :
    MemLp (multiPartial (smoothAt u ε) α.val) p volume ∧
    eLpNorm (multiPartial (smoothAt u ε) α.val) p volume ≤
      eLpNorm (sobolevDerivative u α : Space d → 𝕜) p volume := by
  unfold smoothAt
  rw [wholeSpace_weakMollification m p u _ α]
  exact mollifyBound Fact.out _ (by simpa using Lp.memLp (sobolevDerivative u α)) _

private lemma sumBound (u : Sobolev 𝕜 (⊤ : Opens (Space d)) m p) (ε : ℝ) :
    MemLp (topPartialSum m (smoothAt u ε)) p volume ∧
    eLpNorm (topPartialSum m (smoothAt u ε)) p volume ≤
      ((indices d m).card : ℝ≥0∞) * eLpNorm (weakSum u) p volume := by
  let D := fun α : SobolevIndex d m => multiPartial (smoothAt u ε) α.val
  let F := fun α x => ‖D α x‖
  have he : topPartialSum m (smoothAt u ε) = ∑ α ∈ indices d m, F α := by
    funext x
    rw [Finset.sum_apply]
    rfl
  constructor
  · exact memLp_finsetSum (indices d m) (f := F) fun i _ => (derivativeBound u ε i).1.norm
  rw [he]
  refine (eLpNorm_sum_le Fact.out).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  have hd := derivativeBound u ε i
  unfold F D
  rw [eLpNorm_norm _ hd.1.aestronglyMeasurable]
  refine hd.2.trans (eLpNorm_mono ?_ ?_)
  · have h : MemLp (sobolevDerivative u i : Space d → 𝕜) p volume := by
      simpa using Lp.memLp (sobolevDerivative u i)
    exact h.aestronglyMeasurable
  intro x
  unfold weakSum
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  exact Finset.single_le_sum (fun a _ => norm_nonneg (sobolevDerivative u a x)) hi

private lemma smoothBound (u : Sobolev 𝕜 (⊤ : Opens (Space d)) m p)
    (hu : MemLp (sobolevUnderlying u : Space d → 𝕜) ⊤ volume) (ε : ℝ) :
    ∀ᵐ x ∂volume, ‖smoothAt u ε x‖ ≤
      (eLpNorm (sobolevUnderlying u : Space d → 𝕜) ⊤ volume).toReal := by
  have hg := mollifyBound le_top (sobolevUnderlying u) hu ε
  have he : eLpNormEssSup (smoothAt u ε) volume ≤
      eLpNorm (sobolevUnderlying u : Space d → 𝕜) ⊤ volume := by
    exact (eLpNorm_exponent_top hg.1.aestronglyMeasurable).symm.le.trans hg.2
  filter_upwards [ae_le_eLpNormEssSup (f := smoothAt u ε) (μ := volume)] with x hx
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ofReal_norm, ENNReal.ofReal_toReal hu.ne]
  exact hx.trans he

private lemma passLimit (hp : p ≠ ⊤) (u : Sobolev 𝕜 (⊤ : Opens (Space d)) m p)
    (β : SobolevIndex d m) {q L : ℝ≥0∞}
    (h : ∀ ε : ℝ, eLpNorm (multiPartial (smoothAt u ε) β.val) q volume ≤ L) :
    eLpNorm (sobolevDerivative u β : Space d → 𝕜) q volume ≤ L := by
  let f := fun ε => multiPartial (smoothAt u ε) β.val
  let g : Space d → 𝕜 := sobolevDerivative u β
  have hg : MemLp g p volume := by simpa [g] using Lp.memLp (sobolevDerivative u β)
  have ht : TendstoInMeasure volume f (𝓝[>] (0 : ℝ)) g := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := p) (zero_lt_one.trans_le Fact.out).ne'
    have he (ε : ℝ) : f ε = localConvolution (regularDistribution ⊤ g)
        (sobolevMollifierKernel d 𝕜 ε) := wholeSpace_weakMollification m p u _ β
    simp_rw [he]
    exact localConvolution_lp_tendsto hp _ (sobolevMollifierKernel_conditions d 𝕜)
      (sobolevDerivative u β)
  obtain ⟨s, -, hs⟩ := ht.exists_seq_tendsto_ae'
  exact Lp.eLpNorm_le_of_ae_tendsto (f := fun n => f (s n))
    (Eventually.of_forall fun n => h (s n))
    (fun n => (derivativeBound u (s n) β).1.aestronglyMeasurable) hg.aestronglyMeasurable hs

theorem intermediateInterpolation : Expected.intermediateInterpolation := by
  intro d m j hj hm p hp
  by_cases hd : 0 < d
  · obtain ⟨C, hC, hc⟩ := derivativePointwise d m j hj hm
    obtain ⟨K, hk⟩ := AN06.Maximal.centeredBallMaximal_strong_finite.{0} d hd p hp
    let r := (j : ℝ)/m
    have hr : 0 < r := by
      have hj' : 0 < j := hj
      have hm' := hj'.trans hm
      unfold r
      positivity
    let T : ℝ≥0 := (2*C).toNNReal * (K * (indices d m).card)^r
    refine ⟨T+1, by positivity, ?_⟩
    intro 𝕜 _ _ u hu β hβ
    apply passLimit ENNReal.ofReal_ne_top u β
    intro ε
    have hs := sumBound u ε
    obtain ⟨-, hfin, hmem, hnorm⟩ := hk _ hs.1
    let A := eLpNorm (sobolevUnderlying u : Space d → 𝕜) ⊤ volume
    have h := integrateBalance hp hj hm hC (show 0 ≤ A.toReal from ENNReal.toReal_nonneg)
      (derivativeBound u ε β).1.aestronglyMeasurable hfin hmem
      (hc (smoothAt u ε) (localConvolution_contDiff _ _) _ (smoothBound u hu ε) β.val hβ)
    rw [ENNReal.ofReal_toReal hu.ne] at h
    refine h.trans ((mul_le_mul_right (ENNReal.rpow_le_rpow
      (hnorm.trans (mul_le_mul_right hs.2 _)) hr.le) _).trans ?_)
    change _ ≤ ((T+1 : ℝ≥0) : ℝ≥0∞) * A^(1-r) * eLpNorm (weakSum u) (ENNReal.ofReal p) volume ^ r
    have ht : (T : ℝ≥0∞) = ENNReal.ofReal (2*C) *
        ((K : ℝ≥0∞) * (indices d m).card)^r := by
      unfold T
      rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hr.le, ENNReal.coe_mul,
        ENNReal.coe_natCast]
      rfl
    refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left
      (show (T : ℝ≥0∞) ≤ ((T+1 : ℝ≥0) : ℝ≥0∞) by simp) _) _)
    rw [ht, ← mul_assoc (K : ℝ≥0∞), ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    apply le_of_eq
    unfold A r
    ac_rfl
  · refine ⟨1, one_pos, ?_⟩
    intro 𝕜 _ _ u hu β hβ
    obtain ⟨i, -⟩ := Multiset.exists_mem_of_ne_zero
      (show β.val ≠ 0 by intro h; rw [h, Multiset.card_zero] at hβ; omega)
    exact False.elim (hd (Nat.zero_lt_of_lt i.isLt))

end JointAnalysis.AN11
