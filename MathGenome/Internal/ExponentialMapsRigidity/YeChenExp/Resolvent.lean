import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Resolvent
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Beurling
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

open Specs.YeChenExp.Base (planeArea)

namespace YeChenExp.Resolvent

open Specs.YeChenExp.Beurling (L2 S)
open Specs.YeChenExp.Resolvent (Solves coefficientNorm)

private theorem coefficient_bound {β : ℂ → ℂ} (hβ : MemLp β ∞ planeArea) :
    ∀ᵐ z ∂planeArea, ‖β z‖ ≤ coefficientNorm β := by
  filter_upwards [ae_le_eLpNormEssSup (f := β) (μ := planeArea)] with z hz
  have hfinite : eLpNormEssSup β planeArea ≠ ∞ := by
    simpa only [eLpNorm_exponent_top hβ.aestronglyMeasurable] using hβ.eLpNorm_lt_top.ne
  simpa [coefficientNorm, eLpNorm_exponent_top hβ.aestronglyMeasurable] using
    ENNReal.toReal_mono hfinite hz

private theorem mul_memLp {β : ℂ → ℂ} (hβ : MemLp β ∞ planeArea) (f : L2) :
    MemLp (fun z => β z * f z) 2 planeArea :=
  (Lp.memLp f).of_le_mul
    (hβ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (by
      filter_upwards [coefficient_bound hβ] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))

private def mulLinear {β : ℂ → ℂ} (hβ : MemLp β ∞ planeArea) : L2 →ₗ[ℂ] L2 where
  toFun f := (mul_memLp hβ f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (mul_memLp hβ (f + g)),
      MemLp.coeFn_toLp (mul_memLp hβ f), MemLp.coeFn_toLp (mul_memLp hβ g),
      Lp.coeFn_add f g,
      Lp.coeFn_add ((mul_memLp hβ f).toLp _) ((mul_memLp hβ g).toLp _)]
      with z hfg hf hg ha hb
    rw [hfg, hb, Pi.add_apply, hf, hg, ha, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (mul_memLp hβ (c • f)),
      MemLp.coeFn_toLp (mul_memLp hβ f), Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((mul_memLp hβ f).toLp _)] with z hcf hf ha hb
    rw [RingHom.id_apply, hcf, hb, Pi.smul_apply, hf, ha, Pi.smul_apply]
    simp [smul_eq_mul, mul_left_comm]

private theorem norm_mulLinear_le {β : ℂ → ℂ} (hβ : MemLp β ∞ planeArea) (f : L2) :
    ‖mulLinear hβ f‖ ≤ coefficientNorm β * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [MemLp.coeFn_toLp (mul_memLp hβ f), coefficient_bound hβ] with z hf hz
  change ‖((mul_memLp hβ f).toLp _) z‖ ≤ coefficientNorm β * ‖f z‖
  rw [hf, norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

private abbrev EndL2 := L2 →L[ℂ] L2

/-- Multiplication by the coefficient after applying the Beurling isometry. -/
private def pert {β : ℂ → ℂ} (hβ : MemLp β ∞ planeArea) : EndL2 :=
  ((mulLinear hβ).mkContinuous (coefficientNorm β) (norm_mulLinear_le hβ)).comp
    YeChenExp.Beurling.operator.toContinuousLinearMap

private theorem pert_ae {β : ℂ → ℂ} (hβ : MemLp β ∞ planeArea) (f : L2) :
    pert hβ f =ᵐ[planeArea] fun z => β z * S f z :=
  MemLp.coeFn_toLp (mul_memLp hβ (S f))

private theorem norm_pert_le {β : ℂ → ℂ} (hβ : MemLp β ∞ planeArea) :
    ‖pert hβ‖ ≤ coefficientNorm β := by
  apply ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg
  intro f
  change ‖mulLinear hβ (YeChenExp.Beurling.operator f)‖ ≤ coefficientNorm β * ‖f‖
  simpa only [YeChenExp.Beurling.operator.norm_map] using
    norm_mulLinear_le hβ (YeChenExp.Beurling.operator f)

private theorem solves_iff {b β : ℂ → ℂ} {B : L2} {A : EndL2}
    (hb : (B : ℂ → ℂ) =ᵐ[planeArea] b)
    (hA : ∀ f : L2, (A f : ℂ → ℂ) =ᵐ[planeArea] fun z => β z * S f z)
    (u : L2) : Solves b β u ↔ (1 - A) u = B := by
  have hrhs : ((B + A u : L2) : ℂ → ℂ) =ᵐ[planeArea] fun z => b z + β z * S u z := by
    filter_upwards [Lp.coeFn_add B (A u), hb, hA u] with z ha hB hAu
    rw [ha, Pi.add_apply, hB, hAu]
  change (∀ᵐ z ∂planeArea, u z = b z + β z * S u z) ↔ u - A u = B
  rw [sub_eq_iff_eq_add]
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [h, hrhs] with z hz hr
    exact hz.trans hr.symm
  · intro h
    filter_upwards [hrhs] with z hz
    exact (congrArg (fun f : L2 => f z) h).trans hz

private theorem eq_resolvent_iff {A : EndL2} (h : ‖A‖ < 1) (B u : L2) :
    (1 - A) u = B ↔ u = Ring.inverse (1 - A) B := by
  have hunit : IsUnit (1 - A) := ⟨Units.oneSub A h, Units.val_oneSub A h⟩
  have hleft := Ring.inverse_mul_cancel (1 - A) hunit
  have hright := Ring.mul_inverse_cancel (1 - A) hunit
  constructor
  · intro hu
    calc
      u = (Ring.inverse (1 - A) * (1 - A)) u := by rw [hleft]; rfl
      _ = Ring.inverse (1 - A) B := by
        change Ring.inverse (1 - A) ((1 - A) u) = _
        rw [hu]
  · intro hu
    rw [hu]
    change ((1 - A) * Ring.inverse (1 - A)) B = B
    rw [hright]
    rfl

theorem solve : Specs.YeChenExp.Resolvent.solve_type := by
  intro b β k hb hbcompact hβ hβcompact hk hk1
  have hb2 : MemLp b 2 planeArea := hb.continuous.memLp_of_hasCompactSupport hbcompact
  have hβtop : MemLp β ∞ planeArea := hβ.continuous.memLp_top_of_hasCompactSupport hβcompact _
  let B := hb2.toLp b
  let A := pert hβtop
  have hA : ‖A‖ ≤ k := (norm_pert_le hβtop).trans hk
  have hsolve (u : L2) : Solves b β u ↔ u = Ring.inverse (1 - A) B :=
    (solves_iff (MemLp.coeFn_toLp hb2) (pert_ae hβtop) u).trans
      (eq_resolvent_iff (hA.trans_lt hk1) B u)
  let u := Ring.inverse (1 - A) B
  have hu : Solves b β u := (hsolve u).2 rfl
  refine ⟨u, hu, fun v hv => (hsolve v).1 hv, ?_, ?_⟩
  · have heq := (solves_iff (MemLp.coeFn_toLp hb2) (pert_ae hβtop) u).1 hu
    change u - A u = B at heq
    have hsum : u = B + A u := sub_eq_iff_eq_add.mp heq
    have hnorm : ‖u‖ ≤ ‖B‖ + k * ‖u‖ := calc
      ‖u‖ = ‖B + A u‖ := congrArg norm hsum
      _ ≤ ‖B‖ + ‖A u‖ := norm_add_le _ _
      _ ≤ ‖B‖ + k * ‖u‖ := add_le_add_right
        ((A.le_opNorm u).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg u))) _
    rw [← Lp.norm_toLp b hb2]
    apply (le_div_iff₀ (sub_pos.mpr hk1)).2
    linarith only [hnorm]
  · filter_upwards [hu] with z hz houtside
    have hbz : b z = 0 := image_eq_zero_of_notMem_tsupport (fun h => houtside (Or.inl h))
    have hβz : β z = 0 := image_eq_zero_of_notMem_tsupport (fun h => houtside (Or.inr h))
    rw [hz, hbz, hβz, zero_mul, zero_add]

theorem holomorphic : Specs.YeChenExp.Resolvent.holomorphic_type := by
  intro β hβ hcompact
  have hβtop : MemLp β ∞ planeArea := hβ.continuous.memLp_top_of_hasCompactSupport hcompact _
  have hβ2 : MemLp β 2 planeArea := hβ.continuous.memLp_of_hasCompactSupport hcompact
  let B := hβ2.toLp β
  let A := pert hβtop
  let u : ℂ → L2 := fun t => Ring.inverse (1 - t • A) (t • B)
  have hbound {t : ℂ} (ht : ‖t‖ * coefficientNorm β < 1) : ‖t‖ * ‖A‖ < 1 :=
    (mul_le_mul_of_nonneg_left (norm_pert_le hβtop) (norm_nonneg t)).trans_lt ht
  refine ⟨u, ?_, ?_⟩
  · intro t ht
    have heball : t ∈ Metric.eball (0 : ℂ) (↑‖A‖₊ : ℝ≥0∞)⁻¹ := by
      rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero]
      by_cases hA : ‖A‖₊ = 0
      · simp [hA, enorm_lt_top]
      · rw [← ENNReal.coe_inv hA, enorm_eq_nnnorm, ENNReal.coe_lt_coe,
          NNReal.lt_inv_iff_mul_lt hA]
        exact_mod_cast hbound ht
    have hinv := (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ A).analyticAt_of_mem heball
    exact (hinv.differentiableAt.clm_apply
      (differentiable_id.smul_const B).differentiableAt).differentiableWithinAt
  · intro t ht
    have hb : ((t • B : L2) : ℂ → ℂ) =ᵐ[planeArea] fun z => t * β z := by
      filter_upwards [Lp.coeFn_smul t B, MemLp.coeFn_toLp hβ2] with z hz hB
      simp [hz, B, hB, smul_eq_mul]
    have hA (f : L2) :
        (((t • A) f : L2) : ℂ → ℂ) =ᵐ[planeArea] fun z => (t * β z) * S f z := by
      change ((t • (A f) : L2) : ℂ → ℂ) =ᵐ[planeArea] _
      filter_upwards [Lp.coeFn_smul t (A f), pert_ae hβtop f] with z hz hAf
      simp [hz, A, hAf, smul_eq_mul, mul_assoc]
    have htA : ‖t • A‖ < 1 := by rw [norm_smul]; exact hbound ht
    have hsolve (v : L2) : Solves (fun z => t * β z) (fun z => t * β z) v ↔ v = u t :=
      (solves_iff hb hA v).trans (eq_resolvent_iff htA _ _)
    exact ⟨(hsolve _).2 rfl, fun v hv => (hsolve v).1 hv⟩

end YeChenExp.Resolvent
