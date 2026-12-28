import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.RadialParseval
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyDisk

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open ExpandedFA.PartIV.HardyDisk hiding Disk Circle disk
namespace FourVolumeAnalysis.AN04.RadialParseval
open HardySpec RadialParsevalSpec

theorem expansion : RadialParsevalSpec.expansion := by
  intro f hf
  refine ⟨analyticCoefficients (extend f), fun z => ?_⟩
  rw [← zeroExtend_apply f z]
  exact analyticCoefficients_hasSum hf z.property

private theorem normIntegral (g : BoundaryL2) :
    (∫ t, ‖g t‖ ^ 2 ∂dm) = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  rfl

theorem parseval : RadialParsevalSpec.parseval := by
  intro f a _ ha r hr h1
  have hz : (r : ℂ) ∈ disk := by
    simpa [disk, ExpandedFA.PartIV.HardyDiskSpec.disk, abs_of_nonneg hr] using h1
  have hs := (ha ⟨r, hz⟩).summable.norm
  let b : H2 := ⟨fun n => a n * (r : ℂ) ^ n,
    Memℓp.of_exponent_ge (q := 1)
      (memℓp_gen (by simpa only [ENNReal.toReal_one, Real.rpow_one] using hs))
      (by norm_num)⟩
  have he : (boundary b : HardySpec.Circle → ℂ) =ᵐ[dm] radial f r := by
    filter_upwards [boundary_values_of_summable b hs] with t ht
    rw [ht]
    have hm := radial_point_mem_disk hr h1 t
    change _ = extend f _
    rw [show extend f ((r : ℂ) * η t) = f ⟨_, hm⟩ from zeroExtend_apply f ⟨_, hm⟩,
      ← (ha ⟨_, hm⟩).tsum_eq]
    congr 1
    funext n
    simp only [b, fourier_nat_power, mul_pow, mul_assoc]
  have hp : powerMean 2 f r = ‖b‖ ^ 2 := by
    rw [← boundary_norm b, ← normIntegral]
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rw [ht, Real.rpow_two]
  rw [hp]
  convert coefficient_norm b using 1
  funext n
  simp only [b, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    mul_pow, ← pow_mul, Nat.mul_comm n 2]

variable {f : Disk → ℂ} {a : ℕ → ℂ}

private theorem bound (hf : holomorphic f) (ha : Represents f a) {C : ℝ}
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, powerMean 2 f r ≤ C) :
    Summable (fun n => ‖a n‖ ^ 2) ∧ ∑' n, ‖a n‖ ^ 2 ≤ C := by
  have H (s : Finset ℕ) : ∑ n ∈ s, ‖a n‖ ^ 2 ≤ C := by
    have hc : Continuous (fun r : ℝ => ∑ n ∈ s, ‖a n‖ ^ 2 * r ^ (2 * n)) := by fun_prop
    have ht := (hc.tendsto 1).mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    simp only [one_pow, mul_one] at ht
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    have hs := parseval f a hf ha r hr.1.le hr.2
    have he := h r hr
    rw [← hs.tsum_eq] at he
    exact (hs.summable.sum_le_tsum s (fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))).trans he
  have hs := summable_of_sum_le (f := fun n => ‖a n‖ ^ 2) (fun n => sq_nonneg _) H
  exact ⟨hs, le_of_tendsto hs.hasSum (Eventually.of_forall H)⟩

theorem supremum : RadialParsevalSpec.supremum := by
  intro f a hf ha
  apply le_antisymm
  · refine iSup_le fun r => ?_
    have hs := parseval f a hf ha r r.property.1.le r.property.2
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (sq_nonneg _) (pow_nonneg r.property.1.le _)) hs.summable]
    exact ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ r.property.1.le r.property.2.le))
  · let S := ⨆ r : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (powerMean 2 f r)
    by_cases h : S = ∞
    · exact h.symm.le.trans' le_top
    obtain ⟨hs, hu⟩ := bound hf ha (C := S.toReal) fun r hr =>
      (ENNReal.ofReal_le_iff_le_toReal h).mp
        (le_iSup (fun t : Set.Ioo (0 : ℝ) 1 => ENNReal.ofReal (powerMean 2 f t)) ⟨r, hr⟩)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hs]
    exact (ENNReal.ofReal_le_iff_le_toReal h).mpr hu

private theorem mpSq (f : Disk → ℂ) (r : ℝ) :
    0 ≤ Mp 2 f r ∧ Mp 2 f r ^ 2 = powerMean 2 f r := by
  unfold Mp
  rw [← Real.sqrt_eq_rpow]
  exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt (integral_nonneg fun t =>
    Real.rpow_nonneg (norm_nonneg _) _)⟩

theorem membership : RadialParsevalSpec.membership := by
  intro f a hf ha
  have hu (hs : Summable (fun n => ‖a n‖ ^ 2)) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
      Mp 2 f r ≤ Real.sqrt (∑' n, ‖a n‖ ^ 2) := by
    unfold Mp
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_sqrt
    have ht := parseval f a hf ha r hr.1.le hr.2
    rw [← ht.tsum_eq]
    exact ht.summable.tsum_le_tsum (fun n => mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ hr.1.le hr.2.le)) hs
  have hb (h : f ∈ Hp 2) (r : Set.Ioo (0 : ℝ) 1) : Mp 2 f r ≤ hpNorm 2 f := by
    obtain ⟨_, _, C, hC⟩ := h
    exact le_ciSup (f := fun t : Set.Ioo (0 : ℝ) 1 => Mp 2 f t)
      ⟨C, Set.forall_mem_range.mpr fun t => hC t t.property⟩ r
  have H (h : f ∈ Hp 2) := bound hf ha (C := hpNorm 2 f ^ 2) fun r hr => by
    rw [← (mpSq f r).2]
    exact pow_le_pow_left₀ (mpSq f r).1 (hb h ⟨r, hr⟩) _
  refine ⟨⟨fun h => (H h).1, fun hs => ⟨by norm_num, hf, _, hu hs⟩⟩, fun h => ?_⟩
  obtain ⟨hs, hl⟩ := H h
  let t : Set.Ioo (0 : ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨t⟩
  have he := pow_le_pow_left₀ ((mpSq f t).1.trans (hb h t))
    (show hpNorm 2 f ≤ Real.sqrt (∑' n, ‖a n‖ ^ 2) from
      ciSup_le fun r => hu hs r r.property) 2
  rw [Real.sq_sqrt (tsum_nonneg fun n => sq_nonneg _)] at he
  rw [le_antisymm he hl]
  exact hs.hasSum

private theorem realize (hf : holomorphic f) (ha : Represents f a) (h : f ∈ Hp 2) :
    ∃ b : H2, (∀ n, b n = a n) ∧ ∀ z : Disk, eval b z = f z := by
  have hs := (membership f a hf ha).1.mp h
  have hm : Memℓp a 2 := memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs)
  exact ⟨⟨a, hm⟩, fun _ => rfl, fun z => (ha z).tsum_eq⟩

theorem model : RadialParsevalSpec.model := by
  let E : H2 →ₗ[ℂ] (Disk → ℂ) :=
    { toFun := fun b z => eval b z
      map_add' := fun b c => funext fun z => evaluation_add b c z z.property
      map_smul' := fun c b => funext fun z => evaluation_smul c b z }
  have hh (b : H2) : holomorphic (E b) := by
    apply (analytic_evaluation b).differentiableOn.congr
    intro z hz
    exact zeroExtend_apply (E b) ⟨z, hz⟩
  have hr (b : H2) : Represents (E b) b := fun z => evaluation_hasSum b z z.property
  have hm (b : H2) : E b ∈ Hp 2 :=
    (membership _ _ (hh b) (hr b)).1.mpr (coefficient_norm b).summable
  have hi : Function.Injective E := fun b c he =>
    evaluation_injective b c fun z hz => congrFun he ⟨z, hz⟩
  refine ⟨E, fun _ _ => rfl, hi, ?_, ?_, ?_⟩
  · ext g
    constructor
    · rintro ⟨b, rfl⟩
      exact hm b
    · intro hg
      obtain ⟨a, ha⟩ := expansion g hg.2.1
      obtain ⟨b, _, hb⟩ := realize hg.2.1 ha hg
      exact ⟨b, funext hb⟩
  · intro b
    have he := ((membership _ _ (hh b) (hr b)).2 (hm b)).unique (coefficient_norm b)
    have hn : 0 ≤ hpNorm 2 (E b) := by
      obtain ⟨_, _, C, hC⟩ := hm b
      let t : Set.Ioo (0 : ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩
      exact (mpSq (E b) t).1.trans (le_ciSup
        (f := fun r : Set.Ioo (0 : ℝ) 1 => Mp 2 (E b) r)
        ⟨C, Set.forall_mem_range.mpr fun r => hC r r.property⟩ t)
    exact (sq_eq_sq₀ hn (norm_nonneg b)).mp he
  · intro b a ha
    obtain ⟨c, hc, he⟩ := realize (hh b) ha (hm b)
    have eq : c = b := hi (funext he)
    exact eq ▸ hc

end FourVolumeAnalysis.AN04.RadialParseval
