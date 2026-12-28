import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.BindingBounds
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MassScaling
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.WholeSobolev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter
open scoped ENNReal Topology NNReal
open FourVolumeAnalysis.AN17.MassEnergy.Spec
namespace FourVolumeAnalysis.AN17.BindingBounds
open WholeSobolev (grad scalar theta)

variable {d : ℕ} [NeZero d]

theorem admissible {p : ℝ} (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) :
    WholeSobolev.admissible d (ENNReal.ofReal p) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨by simpa using ENNReal.ofReal_le_ofReal hp.1.le, fun _ => ENNReal.ofReal_ne_top, ?_⟩
  intro h
  have hd' : (2 : ℝ≥0) < d := by exact_mod_cast (show 2 < d by omega)
  have hr : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hh := ExpandedFA.Sobolev.Subcritical.criticalExponent_coe hd'
  simp only [ExpandedFA.Sobolev.Subcritical.criticalExponent, NNReal.coe_ofNat] at hh
  apply (ENNReal.ofReal_le_iff_le_toReal (by unfold WholeSobolev.critical; simp)).mpr
  rw [WholeSobolev.critical, ENNReal.coe_toReal, P102.Sobolev.criticalExponent, hh]
  have h1 := (lt_div_iff₀ hd).mp (show p - 2 < 4 / (d : ℝ) by linarith [hp.2])
  apply (le_div_iff₀ (by linarith)).mpr
  nlinarith [hp.1]

theorem exponent_bounds {p : ℝ} (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) :
    0 < (d : ℝ) * (p - 2) / 2 ∧ (d : ℝ) * (p - 2) / 2 < 2 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h1 := (lt_div_iff₀ hd).mp (show p - 2 < 4 / (d : ℝ) by linarith [hp.2])
  exact ⟨div_pos (mul_pos hd (sub_pos.mpr hp.1)) (by norm_num), by linarith⟩

private abbrev V (d : ℕ) := value (⊤ : Opens (Domain d)) 1 Exponent.two

omit [NeZero d] in
private theorem norms (u : Space d) :
    ∀ᵐ x ∂volume, ‖scalar d u x‖ = ‖V d u x‖ := by
  have h := coordinateLp_ae ⊤ Exponent.two (0 : Fin 1) (V d u)
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  change ‖coordinateLp ⊤ Exponent.two (0 : Fin 1) (V d u) x‖ = _
  rw [hx, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

omit [NeZero d] in
private theorem norm_eq (u : Space d) : ‖scalar d u‖ = ‖V d u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.memLp (scalar d u)).aestronglyMeasurable (Lp.memLp (V d u)).aestronglyMeasurable
  simpa only [domainMeasure, Opens.coe_top, Measure.restrict_univ] using norms u

omit [NeZero d] in
private theorem power_eq {p : ℝ} (hp : 0 < p) (u : Space d)
    (hu : MemLp (scalar d u) (ENNReal.ofReal p) volume) :
    (∫ x, ‖V d u x‖ ^ p) = (eLpNorm (scalar d u) (ENNReal.ofReal p) volume).toReal ^ p := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top hu,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal, ← Real.rpow_mul,
    inv_mul_cancel₀ hp.ne', Real.rpow_one]
  · apply integral_congr_ae
    filter_upwards [norms u] with x hx using congrArg (fun t : ℝ => t ^ p) hx.symm
  · exact integral_nonneg fun x => by positivity
  · exact Real.rpow_nonneg (integral_nonneg fun x => by positivity) _

theorem competitors : Spec.Competitors := by
  intro d hd m hm
  let b : ContDiffBump (0 : Domain d) := ⟨1, 2, by norm_num, by norm_num⟩
  let v : Vector 1 := EuclideanSpace.single 0 (1 : ℝ)
  let φ : VectorTest (⊤ : Opens (Domain d)) 1 :=
    ⟨fun x => b x • v, b.contDiff.smul contDiff_const,
      b.hasCompactSupport.smul_right, Set.subset_univ _⟩
  obtain ⟨u, hu⟩ := Sobolev.smooth_inclusion ⊤ Exponent.two φ
  have hn : V d u ≠ 0 := by
    intro he
    have h : (V d u : Domain d → Vector 1) =ᵐ[domainMeasure (⊤ : Opens (Domain d))] φ := by
      unfold V
      rw [hu]
      exact MemLp.coeFn_toLp (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
    rw [he] at h
    have hz := h.symm.trans (Lp.coeFn_zero _ _ _)
    simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at hz
    have h0 := congrFun ((Continuous.ae_eq_iff_eq volume φ.continuous continuous_zero).mp hz) 0
    change b 0 • v = 0 at h0
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_smul] at h0
    simpa [v] using congrArg (fun w : Vector 1 => w 0) h0
  refine ⟨(Real.sqrt m / ‖V d u‖) • u, ?_⟩
  change ‖V d _‖ ^ 2 = _
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn), Real.sq_sqrt hm.le]

private theorem absorb {a K : ℝ} (ha : 0 < a) (ha' : a < 2) (hK : 0 ≤ K) :
    ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → K * t ^ a ≤ t ^ 2 / 4 + B := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (sub_pos.mpr ha')).eventually
    (eventually_ge_atTop (4 * K)))
  refine ⟨K * (max R 1) ^ a, fun t ht => ?_⟩
  rcases le_or_gt t (max R 1) with h | h
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht h ha.le) hK).trans
      (le_add_of_nonneg_left (by positivity))
  have h1 := mul_le_mul_of_nonneg_right (hR t ((le_max_left _ _).trans h.le))
    (Real.rpow_nonneg ht a)
  change 4 * K * t ^ a ≤ t ^ ((2 : ℝ) - a) * t ^ a at h1
  rw [← Real.rpow_add_of_nonneg ht (by linarith) ha.le, sub_add_cancel, Real.rpow_two] at h1
  linarith [show 0 ≤ K * (max R 1) ^ a by positivity]

set_option maxHeartbeats 800000 in
theorem coercive : Spec.Coercive := by
  intro d hd p hp m hm
  have pp : 0 < p := by linarith [hp.1]
  obtain ⟨ha, ha'⟩ := exponent_bounds hp
  obtain ⟨C, hc, h⟩ := WholeSobolev.interpolation d (Nat.pos_of_ne_zero hd.out) _ (admissible hp)
  let θ := theta d (ENNReal.ofReal p)
  have ht : θ * p = (d : ℝ) * (p - 2) / 2 := by
    unfold θ theta
    rw [ENNReal.toReal_ofReal pp.le]
    field_simp
  let K := C * (Real.sqrt m) ^ (1 - θ)
  have hk : 0 ≤ K := by unfold K; positivity
  obtain ⟨B, hb⟩ := absorb (K := K ^ p / p) ha ha' (by positivity)
  refine ⟨B, fun u hu => ?_⟩
  obtain ⟨hl, hi⟩ := h u
  have hs : ‖scalar d u‖ = Real.sqrt m := by
    rw [norm_eq, ← hu]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  rw [hs, mul_right_comm] at hi
  have he := div_le_div_of_nonneg_right (Real.rpow_le_rpow ENNReal.toReal_nonneg hi pp.le) pp.le
  change _ ≤ (K * ‖grad d u‖ ^ θ) ^ p / p at he
  rw [Real.mul_rpow hk (by positivity), ← Real.rpow_mul (norm_nonneg _), ht,
    mul_div_right_comm] at he
  change _ ≤ ‖grad d u‖ ^ 2 / 2 - (∫ x, ‖V d u x‖ ^ p) / p
  rw [power_eq pp u hl]
  linarith [he.trans (hb _ (norm_nonneg _))]

theorem finite_infimum : Spec.FiniteInfimum := by
  intro d hd p hp m hm
  obtain ⟨B, hB⟩ := coercive p hp m hm
  obtain ⟨u, hu⟩ := competitors (d := d) m hm
  constructor
  · apply lt_of_lt_of_le (EReal.bot_lt_coe (-B))
    apply le_sInf
    rintro _ ⟨v,hv,rfl⟩
    exact EReal.coe_le_coe (by linarith [hB v hv, sq_nonneg ‖grad d v‖])
  · apply lt_of_le_of_lt _ (EReal.coe_lt_top (EnergyValue p hp u))
    exact sInf_le ⟨u, hu, rfl⟩

theorem bounded : Spec.Bounded := by
  intro d hd p hp m hm u hu h
  obtain ⟨hb, ht⟩ := finite_infimum p hp m hm
  obtain ⟨B, hB⟩ := coercive p hp m hm
  obtain ⟨M, hM⟩ := ((EReal.tendsto_toReal ht.ne hb.ne').comp h).bddAbove_range
  refine ⟨Real.sqrt (m + 4 * (M + B)), fun n => ?_⟩
  have hn : EnergyValue p hp (u n) ≤ M := by
    simpa only [Function.comp_apply, EReal.toReal_coe] using hM (Set.mem_range_self n)
  rw [Sobolev.norm_eq ⊤ Exponent.two, show Exponent.two.real = 2 from rfl,
    Real.rpow_two, Real.rpow_two, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  have he := hu n
  change ‖value ⊤ 1 Exponent.two (u n)‖ ^ 2 = m at he
  linarith [hB _ (hu n)]

private theorem small {a A B : ℝ} (ha : a < 2) (hb : 0 < B) :
    ∃ r : ℝ, 0 < r ∧ r ^ 2 * A < r ^ a * B := by
  have h : Continuous (fun r : ℝ => r ^ ((2 : ℝ) - a) * A) :=
    (continuous_id'.rpow_const fun _ => Or.inr (sub_pos.mpr ha).le).mul continuous_const
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ ((2 : ℝ) - a) * A < B :=
    (h.continuousWithinAt).eventually (gt_mem_nhds (by
      simpa [Real.zero_rpow (sub_pos.mpr ha).ne'] using hb))
  obtain ⟨r, hlt, hr⟩ := (he.and (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin)).exists
  change 0 < r at hr
  refine ⟨r, hr, ?_⟩
  have ht := mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hr a)
  rwa [← mul_assoc, ← Real.rpow_add hr, add_sub_cancel, Real.rpow_two] at ht

set_option maxHeartbeats 800000 in
theorem negative : Spec.Negative := by
  intro d hd p hp
  have pp : 0 < p := by linarith [hp.1]
  obtain ⟨u, hu⟩ := competitors (d := d) 1 one_pos
  obtain ⟨_, _, h⟩ := WholeSobolev.interpolation d (Nat.pos_of_ne_zero hd.out) _ (admissible hp)
  have hl := (h u).1
  have hpos : 0 < (∫ x, ‖V d u x‖ ^ p) := by
    rw [power_eq pp u hl]
    apply Real.rpow_pos_of_pos
    apply ENNReal.toReal_pos _ hl.eLpNorm_ne_top
    intro hz
    have he := (eLpNorm_eq_zero_iff (by positivity)).mp hz
    have hs : scalar d u = 0 := by
      apply Lp.ext
      apply Filter.EventuallyEq.trans _ (Lp.coeFn_zero _ _ _).symm
      simpa only [domainMeasure, Opens.coe_top, Measure.restrict_univ] using he
    have hn := norm_eq u
    rw [hs, norm_zero] at hn
    change ‖V d u‖ ^ 2 = 1 at hu
    rw [← hn] at hu
    norm_num at hu
  obtain ⟨r, hr, hneg⟩ := small (A := ‖grad d u‖ ^ 2 / 2)
    (exponent_bounds hp).2 (div_pos hpos pp)
  obtain ⟨T, hT⟩ := MassScaling.scaling r hr (0 : Domain d)
  obtain ⟨_, _, hm, hg, hi⟩ := hT u
  apply lt_of_le_of_lt (b := (EnergyValue p hp (T u) : EReal))
  · exact sInf_le ⟨T u, hm.trans hu, rfl⟩
  rw [← EReal.coe_zero]
  apply EReal.coe_lt_coe
  change ‖gradient ⊤ 1 Exponent.two (T u)‖ ^ 2 / 2 - (∫ x, ‖value ⊤ 1 Exponent.two (T u) x‖ ^ p) / p < 0
  rw [hg, hi p, sub_neg, mul_div_assoc, mul_div_assoc]
  exact hneg

end FourVolumeAnalysis.AN17.BindingBounds
