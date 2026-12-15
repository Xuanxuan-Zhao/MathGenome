import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SignLaw
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SignSymmetry
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Algebra.BigOperators.Ring.Finset
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators ENNReal ProbabilityTheory

namespace OrdinaryV89.SignLaw

open SingleSignSpec SignSymmetrySpec SignLawSpec
open ApDisintegration.Specs (Disintegrates)

noncomputable section

universe u

open private continuous_magnitude continuous_assignSigns integral_empiricalLaw
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SignSymmetry

private def fairAtoms (x y : SignedUnit) : Measure SignedUnit :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac y)

private instance (x y : SignedUnit) : IsProbabilityMeasure (fairAtoms x y) :=
  ⟨by
    rw [fairAtoms, Measure.smul_apply, Measure.add_apply]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private theorem signedAtoms_product {r : ℕ} (m : Fin r → Magnitude) :
    ((2 : ℝ≥0∞) ^ r)⁻¹ •
      ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset, Measure.dirac (assignSigns s m) =
    Measure.pi (fun i => fairAtoms (positivePoint (m i)) (negative (positivePoint (m i)))) := by
  classical
  apply Eq.symm
  apply Measure.pi_eq
  intro A hA
  let p (i : Fin r) := positivePoint (m i)
  let q (i : Fin r) := negative (p i)
  let f (i : Fin r) := Measure.dirac (q i) (A i)
  let g (i : Fin r) := Measure.dirac (p i) (A i)
  simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  change _ = ∏ i, (2 : ℝ≥0∞)⁻¹ * (g i + f i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.inv_pow]
  simp_rw [add_comm (g _) (f _)]
  rw [Finset.prod_add]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  have hp : (∏ i, s.piecewise f g i) = (∏ i ∈ s, f i) * ∏ i ∈ Finset.univ \ s, g i := by
    rw [Finset.prod_piecewise, Finset.univ_inter]
  rw [← hp]
  simp only [f, g, Measure.dirac_apply' _ (hA _), Measure.dirac_apply' _
    (MeasurableSet.pi countable_univ fun i _ => hA i), Set.mem_pi, Set.mem_univ,
    forall_const, Set.indicator_apply, Pi.one_apply, Finset.piecewise]
  have hfactor (i : Fin r) :
      (if assignSigns s m i ∈ A i then (1 : ℝ≥0∞) else 0) =
        (if i ∈ s then (if q i ∈ A i then 1 else 0) else (if p i ∈ A i then 1 else 0)) := by
    by_cases hi : i ∈ s <;> simp [assignSigns, hi, p, q]
  trans ∏ i : Fin r, (if assignSigns s m i ∈ A i then (1 : ℝ≥0∞) else 0)
  · by_cases hall : ∀ i : Fin r, assignSigns s m i ∈ A i
    · simp [hall]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
      simp [show ¬∀ j : Fin r, assignSigns s m j ∈ A j from fun h => hi (h i)]
  · exact Finset.prod_congr rfl fun i _ => hfactor i

private def signKernel {r : ℕ} {W : Type*} [MeasurableSpace W] :
    Kernel ((Fin r → Magnitude) × W) (SignVector r) := by
  classical
  refine ⟨fun p => ((2 : ℝ≥0∞) ^ r)⁻¹ •
    ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset, Measure.dirac (assignSigns s p.1), ?_⟩
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  exact (Finset.measurable_sum _ fun s _ =>
    (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp
      ((continuous_assignSigns s).measurable.comp measurable_fst))).const_mul _

private instance {r : ℕ} {W : Type*} [MeasurableSpace W] :
    IsMarkovKernel (signKernel (r := r) (W := W)) :=
  ⟨fun p => by
    change IsProbabilityMeasure (((2 : ℝ≥0∞) ^ r)⁻¹ •
      ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset, Measure.dirac (assignSigns s p.1))
    rw [signedAtoms_product]
    infer_instance⟩

private theorem magnitude_assignSigns {r : ℕ} (s : Finset (Fin r))
    (m : Fin r → Magnitude) : magnitude (assignSigns s m) = m := by
  funext i
  apply Subtype.ext
  by_cases hi : i ∈ s <;>
    simp [magnitude, assignSigns, hi, positivePoint, negative, abs_of_nonneg (m i).prop.1]

private theorem disintegrates_of_symmetrized {r : ℕ} {W : Type*} [MeasurableSpace W]
    (μ : Measure (SignVector r × W)) [IsProbabilityMeasure μ]
    (hμ : μ = ((2 : ℝ≥0∞) ^ r)⁻¹ •
      ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset,
        Measure.map (fun z : SignVector r × W => (assignSigns s (magnitude z.1), z.2)) μ) :
    Disintegrates μ (fun z => (magnitude z.1, z.2)) Prod.fst signKernel := by
  classical
  let Ω := SignVector r × W
  let Base := (Fin r → Magnitude) × W
  let base (z : Ω) : Base := (magnitude z.1, z.2)
  let joint (z : Ω) : Base × SignVector r := (base z, z.1)
  let σ (s : Finset (Fin r)) (z : Ω) : Ω := (assignSigns s (magnitude z.1), z.2)
  let signs := (Finset.univ : Finset (Fin r)).powerset
  have hb : Measurable base := (continuous_magnitude.measurable.comp measurable_fst).prodMk measurable_snd
  have hj : Measurable joint := hb.prodMk measurable_fst
  have hσ (s : Finset (Fin r)) : Measurable (σ s) :=
    (((continuous_assignSigns s).measurable.comp continuous_magnitude.measurable).comp
      measurable_fst).prodMk measurable_snd
  change μ.map base ⊗ₘ signKernel = μ.map joint
  ext A hA
  have hrow (s : Finset (Fin r)) :
      Measurable (fun b : Base => Measure.dirac (assignSigns s b.1)
        (Prod.mk b ⁻¹' A)) := by
    have h : Measurable (fun b : Base => (b, assignSigns s b.1)) :=
      measurable_id.prodMk ((continuous_assignSigns s).measurable.comp measurable_fst)
    simp only [Measure.dirac_apply' _ (measurable_prodMk_left hA), Set.indicator_apply,
      Pi.one_apply, Set.mem_preimage]
    exact (measurable_const.indicator (hA.preimage h))
  rw [Measure.compProd_apply hA, lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hb]
  change (∫⁻ z, (((2 : ℝ≥0∞) ^ r)⁻¹ •
      ∑ s ∈ signs, Measure.dirac (assignSigns s (base z).1)) (Prod.mk (base z) ⁻¹' A) ∂μ) = _
  simp only [Measure.smul_apply, smul_eq_mul,
    Measure.finsetSum_apply]
  have hrow' (s : Finset (Fin r)) :
      Measurable (fun z : Ω =>
        Measure.dirac (assignSigns s (base z).1) (Prod.mk (base z) ⁻¹' A)) :=
    (hrow s).comp hb
  rw [lintegral_const_mul _ (Finset.measurable_sum signs fun s _ => hrow' s),
    lintegral_finsetSum signs (fun s _ => hrow' s), Measure.map_apply hj hA]
  have hrhs := congrArg (fun ν : Measure Ω => ν (joint ⁻¹' A)) hμ
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply] at hrhs
  rw [hrhs]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  have hpre : σ s ⁻¹' (joint ⁻¹' A) =
      (fun z : Ω => (base z, assignSigns s (base z).1)) ⁻¹' A := by
    ext z
    simp [σ, joint, base, magnitude_assignSigns]
  simp_rw [Measure.dirac_apply' _ (measurable_prodMk_left hA)]
  have hp : MeasurableSet ((fun z : Ω => (base z, assignSigns s (base z).1)) ⁻¹' A) :=
    hpre ▸ ((hj hA).preimage (hσ s))
  rw [Measure.map_apply (hσ s) (hj hA), hpre, ← lintegral_indicator_one hp]
  congr 1

theorem conditionalSignLaw : conditionalSignLawStatement.{u} := by
  intro r B hr hB hE k Z hZ Y _ _ _ _ _ T hT hz y μ l _ hl hμ
  refine ⟨signKernel, inferInstance, disintegrates_of_symmetrized _ ?_, fun p => ?_⟩
  · exact SignSymmetry.empiricalSignLaw r B hr hB hE k Z hZ Y T hT hz y μ l hl hμ
  · exact signedAtoms_product p.1

theorem unobservedLaws : unobservedLawsStatement :=
  ⟨SignSymmetry.magnitudeLawConvergence, SignSymmetry.targetLawConvergence⟩

private theorem sum_initialSegment {D : Type*} [AddCommMonoid D] (f : ℕ → D) (N : ℕ) :
    ∑ n ∈ LocalUniformity.initialSegment N, f n =
      ∑ n ∈ Finset.range N, f (n + 1) := by
  have h : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  simp only [LocalUniformity.initialSegment, h, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel, Nat.add_comm 1]

private theorem reciprocal_oneBounded : OneBounded reciprocal := by
  intro n hn
  simp only [reciprocal, norm_inv, Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)

private theorem reciprocal_affine_tendsto (L : AffineForm) :
    Tendsto (fun n : ℕ => zeroExtend reciprocal (L.eval n)) atTop (𝓝 0) := by
  have hEval : Tendsto (fun n : ℕ => L.eval n) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℤ) + L.c)
    · intro n
      have ha : (1 : ℤ) ≤ (L.a : ℤ) := by exact_mod_cast L.a_pos
      dsimp [AffineForm.eval]
      simpa using add_le_add_right (mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg n)) L.c
    · exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hNat : Tendsto (fun n : ℕ => (L.eval n).toNat) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [tendsto_atTop.1 hEval (m : ℤ)] with n hn
    simpa using Int.toNat_le_toNat hn
  refine (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp hNat |>.congr' ?_
  filter_upwards [tendsto_atTop.1 hEval 1] with n hn
  symm
  exact zeroExtend_positive _ _ (by omega)

private theorem reciprocal_E : E reciprocal := by
  intro k _ F
  let i : Fin k := ⟨0, F.arity_pos⟩
  let u (n : ℕ) := affineProduct F.forms F.factors n
  have hu : Tendsto u atTop (𝓝 0) := by
    classical
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (reciprocal_affine_tendsto (F.forms i)))
    let v (j : Fin k) := zeroExtend (F.factors j) ((F.forms j).eval n)
    change ‖∏ j, v j‖ ≤ _
    rw [← Finset.mul_prod_erase _ v (Finset.mem_univ i), norm_mul]
    have hi : v i = zeroExtend reciprocal ((F.forms i).eval n) := by
      exact congrArg (fun b => zeroExtend b ((F.forms i).eval n)) F.first_factor
    rw [← hi]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun j _ => zeroExtend_mem_K _ (F.oneBounded j) _))
  apply (prefixAverage_tendsto_iff_nat u).mpr
  have ht := (hu.comp (tendsto_add_atTop_nat 1)).cesaro_smul
  refine ht.congr fun N => ?_
  simp only [prefixAverage, prefixIndices, Nat.floor_natCast, sum_initialSegment,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul,
    Function.comp_apply]

theorem positiveTargetZeroLimit : positiveTargetZeroLimitStatement := by
  refine ⟨⟨by simp [reciprocal], ?_⟩, reciprocal_E, ?_, reciprocal_oneBounded, ?_⟩
  · intro m n _ _
    simp [reciprocal, Nat.cast_mul, mul_inv_rev, mul_comm]
  · intro n hn
    rw [show reciprocal n = (((n : ℝ)⁻¹ : ℝ) : ℂ) by simp [reciprocal]]
    exact ⟨by simpa using inv_pos.mpr (Nat.cast_pos.mpr hn : (0 : ℝ) < n), by simp⟩
  · let x (n : ℕ) := signedPoint reciprocal reciprocal_oneBounded (n : ℤ)
    let z : SignedUnit := ⟨0, by norm_num⟩
    have hx : Tendsto x atTop (𝓝 z) := by
      apply tendsto_subtype_rng.mpr
      change Tendsto (fun n : ℕ => (zeroExtend reciprocal (n : ℤ)).re) atTop (𝓝 (0 : ℝ))
      have h := reciprocal_affine_tendsto ⟨1, 0, Nat.one_pos⟩
      simpa [AffineForm.eval, Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp h
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have hf : Tendsto (fun n => f (x (n + 1))) atTop (𝓝 (f z)) :=
      f.continuous.continuousAt.tendsto.comp (hx.comp (tendsto_add_atTop_nat 1))
    have havg := hf.cesaro_smul.comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n => ∫ w, f w ∂(empiricalLaw x n : Measure SignedUnit))
      atTop (𝓝 (∫ w, f w ∂Measure.dirac z))
    simp only [integral_dirac, integral_empiricalLaw, sum_initialSegment]
    exact havg

theorem zeroMomentNonuniformPhase : zeroMomentNonuniformPhaseStatement := by
  classical
  let μ : Measure ℂ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 : ℂ) + Measure.dirac (-1 : ℂ))
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [show μ = _ from rfl, Measure.smul_apply, Measure.add_apply]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  change IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, ‖z‖ = 1) ∧
    μ[(fun z : ℂ => z) | ⊥] = 0 ∧ μ.map (fun z => Complex.I * z) ≠ μ
  refine ⟨hμ, ?_, ?_, ?_⟩
  · change ∀ᵐ z ∂(2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 : ℂ) + Measure.dirac (-1 : ℂ)), ‖z‖ = 1
    exact (by simp [ae_add_measure_iff, ae_dirac_eq] :
      ∀ᵐ z ∂Measure.dirac (1 : ℂ) + Measure.dirac (-1 : ℂ), ‖z‖ = 1).filter_mono
        (Measure.ae_smul_measure_le _)
  · rw [condExp_bot]
    have h : (∫ z, z ∂μ) = 0 := by
      rw [show μ = _ from rfl, integral_smul_measure, integral_add_measure
        (integrable_dirac (by simp)) (integrable_dirac (by simp))]
      simp
    exact funext fun _ => h
  · intro h
    have h1 := congrArg (fun ν : Measure ℂ => ν {(1 : ℂ)}) h
    have hI : Complex.I ≠ 1 := by
      intro hEq
      have := congrArg Complex.im hEq
      simp at this
    have hnI : -Complex.I ≠ 1 := by
      intro hEq
      have := congrArg Complex.im hEq
      simp at this
    have hm : Measurable (fun z : ℂ => Complex.I * z) := by fun_prop
    have hn : (-1 : ℂ) ≠ 1 := by norm_num
    simp [μ, Measure.map_apply hm (measurableSet_singleton _),
      Measure.dirac_apply' _ ((measurableSet_singleton _).preimage hm),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      hI, hnI, hn] at h1
    exact (ENNReal.inv_ne_zero.mpr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)) h1.symm

end
end OrdinaryV89.SignLaw
