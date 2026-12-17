import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TranslatedLog
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Floor

open Filter MeasureTheory Set Polynomial
open scoped Topology ENNReal

namespace ArithmeticShiftLaws.TranslatedLog

open TranslatedLogSpec

noncomputable section

private theorem monicModulus (d : ℕ) : ((X : ℂ[X]) ^ (d + 1)).Monic := monic_X_pow _

private theorem mk_trunc_mul (d : ℕ) (p q : PowerSeries ℂ) :
    AdjoinRoot.mk ((X : ℂ[X]) ^ (d + 1)) (PowerSeries.trunc (d + 1) (p * q)) =
      AdjoinRoot.mk _ (PowerSeries.trunc (d + 1) p) *
        AdjoinRoot.mk _ (PowerSeries.trunc (d + 1) q) := by
  rw [← map_mul, AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hk, ← Polynomial.coeff_coe,
    Polynomial.coe_mul, ← PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc p q hk, sub_self]

private def logCoeff (d k : ℕ) : logAlgebra d →ₗ[ℂ] ℂ :=
  (Polynomial.lcoeff ℂ k).comp (AdjoinRoot.modByMonicHom (monicModulus d))

private theorem logCoeff_exp (d : ℕ) (k : Fin (d + 1)) (n : ℕ) :
    logCoeff d k (expCoordinate d n) =
      (Real.log (n : ℝ) : ℂ) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ) := by
  unfold logCoeff expCoordinate
  rw [LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff (monicModulus d)).mpr]
  · simp [PowerSeries.coeff_trunc, k.isLt, PowerSeries.coeff_rescale, div_eq_mul_inv]
  · exact (PowerSeries.degree_trunc_lt _ _).trans_eq (degree_X_pow _).symm

private theorem representationMap_mul (d : ℕ) :
    CoreSpec.IsCompletelyMultiplicative (representationMap d) := by
  constructor
  · simp [representationMap, expCoordinate, CoreSpec.pointMass, PowerSeries.trunc_one]
  · intro m n hm hn
    apply Prod.ext
    · change CoreSpec.pointMass 1 (m * n) = CoreSpec.pointMass 1 m * CoreSpec.pointMass 1 n
      simp only [CoreSpec.pointMass, mul_eq_one_iff_of_one_le (Nat.succ_le_of_lt hm)
        (Nat.succ_le_of_lt hn)]
      split_ifs <;> simp_all
    · change expCoordinate d (m * n) = expCoordinate d m * expCoordinate d n
      unfold expCoordinate
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Complex.ofReal_add,
        ← PowerSeries.exp_mul_exp_eq_exp_add, mk_trunc_mul]

theorem representation : representationStatement := by
  intro d _
  let : FiniteDimensional ℂ (logAlgebra d) := (monicModulus d).finite_adjoinRoot
  have h := representationMap_mul d
  refine ⟨inferInstance, h, fun a b => ?_⟩
  refine ⟨a • LinearMap.fst ℂ ℂ (logAlgebra d) +
    (∑ k : Fin (d + 1), (b k * ((k : ℕ).factorial : ℂ)) • logCoeff d k).comp
      (LinearMap.snd ℂ ℂ (logAlgebra d)), ⟨⟨h.1, fun m n hm hn _ => h.2 m n hm hn⟩, ?_⟩⟩
  intro n hn
  simp only [row, evalCoeffs, CoreSpec.observe, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.fst_apply, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.sum_apply,
    representationMap, smul_eq_mul, logCoeff_exp]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hfac : ((k : ℕ).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  calc
    _ = b k * ((Real.log (n : ℝ) : ℂ) ^ (k : ℕ) /
          ((k : ℕ).factorial : ℂ) * ((k : ℕ).factorial : ℂ)) := by
      rw [div_mul_cancel₀ _ hfac]
    _ = _ := by ring

private def poly {d : ℕ} (b : Coeff d) : ℂ[X] :=
  ∑ j, monomial j.val (b j)

private theorem poly_coeff {d : ℕ} (b : Coeff d) (k : Fin (d + 1)) :
    (poly b).coeff k = b k := by
  unfold poly
  rw [finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [coeff_monomial, show j.val ≠ k.val from fun h => hj (Fin.ext h)]
  · simp

private theorem eval_poly {d : ℕ} (b : Coeff d) (x : ℝ) :
    (poly b).eval (x : ℂ) = evalCoeffs b x := by
  simp [poly, evalCoeffs, eval_finsetSum, eval_monomial]

private theorem taylor_poly {d : ℕ} (N : ℕ) (b : Coeff d) :
    taylor (Real.log (N : ℝ) : ℂ) (poly b) = poly (centered N b) := by
  ext k
  rw [taylor_coeff, poly, map_sum, eval_finsetSum]
  simp only [hasseDeriv_monomial, eval_monomial]
  by_cases hk : k < d + 1
  · change _ = (poly (centered N b)).coeff (⟨k, hk⟩ : Fin (d + 1))
    rw [poly_coeff]
    rfl
  · rw [show (poly (centered N b)).coeff k = 0 by
      unfold poly
      rw [finsetSum_coeff]
      exact Finset.sum_eq_zero fun j _ =>
        by simp [coeff_monomial, show j.val ≠ k by have := j.isLt; omega]]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Nat.choose_eq_zero_of_lt (show j.val < k by have := j.isLt; omega),
        Nat.cast_zero, zero_mul, zero_mul]

theorem centeredIdentity : centeredIdentityStatement := by
  intro d N n hN hn a b
  unfold row
  congr 1
  rw [← eval_poly, ← eval_poly, ← taylor_poly, taylor_eval, Real.log_div (by positivity)
    (by positivity), Complex.ofReal_sub, sub_add_cancel]

theorem centeredSeminorm : seminormStatement := by
  intro d N
  let f : (ℂ × Coeff d) →ₗ[ℂ] Coeff d :=
    { toFun := fun z => centered N z.2
      map_add' := by
        intro x y
        ext k
        simp [centered, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r z
        ext k
        simp only [centered, RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }
  exact ⟨(normSeminorm ℂ (Coeff d)).comp f, fun _ => rfl⟩

private def Tight (N : ℕ → ℕ+) (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℝ, ∀ i,
    (CoreSpec.uniformPrefix (N i) (N i).property : Measure ℕ) {n | K < ‖F i n‖} < ε

private theorem tight_equiv (N : ℕ → ℕ+) (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (F : ℕ → ℕ → ℂ) :
    PhaseClassSpec.IsTight (fun i => (N i : ℕ)) ⟨fun i => (N i).property, hN⟩ F ↔ Tight N F := by
  constructor
  · intro h ε hε
    by_cases he : ε = ∞
    · exact ⟨0, fun i => he ▸ measure_lt_top _ _⟩
    · obtain ⟨K, hK⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' he)
      exact ⟨K, fun i => ENNReal.ofReal_toReal he ▸ hK i⟩
  · intro h ε hε
    exact h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)

private abbrev posMeasure : Measure ℝ := uniformPosition

private theorem posMeasure_eq : posMeasure = volume.restrict (Ioc 0 1) := by
  exact restrict_Ioc_eq_restrict_Icc.symm

private def draw (N : ℕ+) (x : ℝ) : ℕ := Nat.ceil ((N : ℕ) * x)

private theorem measurable_draw (N : ℕ+) : Measurable (draw N) :=
  Nat.measurable_ceil.comp (measurable_const.mul measurable_id)

private theorem draw_bounds (N : ℕ+) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    draw N x ∈ Icc 1 (N : ℕ) := by
  have hp : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.property
  exact ⟨Nat.one_le_ceil_iff.mpr (mul_pos hp hx.1),
    Nat.ceil_le.mpr (mul_le_of_le_one_right hp.le hx.2)⟩

private theorem map_draw (N : ℕ+) :
    posMeasure.map (draw N) = (CoreSpec.uniformPrefix N N.property : Measure ℕ) := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply (measurable_draw N) (measurableSet_singleton _), posMeasure_eq,
    Measure.restrict_apply ((measurableSet_singleton _).preimage (measurable_draw N))]
  change _ = ProbabilityTheory.uniformOn (Icc 1 (N : ℕ)) {n}
  rw [← Finset.coe_Icc, ← Finset.coe_singleton, ProbabilityTheory.uniformOn_apply_finset]
  rw [Finset.coe_singleton]
  have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.property
  by_cases hn : n ∈ Finset.Icc 1 (N : ℕ)
  · have h1 := (Finset.mem_Icc.mp hn).1
    have h2 := (Finset.mem_Icc.mp hn).2
    have he : draw N ⁻¹' {n} ∩ Ioc (0 : ℝ) 1 =
        Ioc (((n - 1 : ℕ) : ℝ) / (N : ℕ)) ((n : ℝ) / (N : ℕ)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, draw,
        Nat.ceil_eq_iff (show n ≠ 0 by omega), mem_Ioc,
        div_lt_iff₀ hN, le_div_iff₀ hN]
      exact ⟨fun h => ⟨by simpa [mul_comm] using h.1.1, by simpa [mul_comm] using h.1.2⟩,
        fun h => ⟨⟨by simpa [mul_comm] using h.1, by simpa [mul_comm] using h.2⟩,
          ⟨by nlinarith [show (0 : ℝ) ≤ (n - 1 : ℕ) by positivity],
           by nlinarith [show (n : ℝ) ≤ (N : ℕ) by exact_mod_cast h2]⟩⟩⟩
    rw [he, Real.volume_Ioc, ← sub_div, Nat.cast_sub h1]
    simp [hn, Nat.card_Icc, one_div]
  · have he : draw N ⁻¹' {n} ∩ Ioc (0 : ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hx'⟩
      have heq : draw N x = n := hx
      exact hn (Finset.mem_Icc.mpr (heq ▸ draw_bounds N hx'))
    simp [he, hn]

private theorem shiftedRatio_tendsto (N : ℕ → ℕ+)
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop) (h : ℤ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i => (((draw (N i) x : ℤ) + h : ℤ) : ℝ) / (N i : ℕ)) atTop (𝓝 x) := by
  have hpos (i : ℕ) : (0 : ℝ) < (N i : ℕ) := by exact_mod_cast (N i).property
  have hinv : Tendsto (fun i => ((N i : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hd : Tendsto (fun i => (draw (N i) x : ℝ) / (N i : ℕ) - x) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze hinv (fun i => ?_) (fun i => ?_)
    · rw [le_sub_iff_add_le, zero_add, le_div_iff₀ (hpos i)]
      simpa [draw, mul_comm] using Nat.le_ceil ((N i : ℕ) * x)
    · rw [sub_le_iff_le_add, div_le_iff₀ (hpos i), add_mul, inv_mul_cancel₀ (hpos i).ne']
      simpa [draw, mul_comm, add_comm] using
        (Nat.ceil_lt_add_one (a := (N i : ℕ) * x) (by positivity)).le
  have ht := (hd.add_const x).add (hinv.const_mul (h : ℝ))
  simpa only [zero_add, mul_zero, add_zero, sub_add_cancel, Int.cast_add, Int.cast_natCast,
    add_div, div_eq_mul_inv, add_mul] using ht

private theorem eventually_shift_gt_one (N : ℕ → ℕ+)
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop) (h : ℤ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ i in atTop, 1 < (draw (N i) x : ℤ) + h := by
  have hl := ((tendsto_natCast_atTop_atTop.comp hN : Tendsto
    (fun i => ((N i : ℕ) : ℝ)) atTop atTop).atTop_mul_const hx)
  filter_upwards [hl.eventually_gt_atTop (1 - (h : ℝ))] with i hi
  change 1 - (h : ℝ) < ((N i : ℕ) : ℝ) * x at hi
  have hc : ((N i : ℕ) : ℝ) * x ≤ (draw (N i) x : ℝ) := Nat.le_ceil _
  exact_mod_cast (show (1 : ℝ) < (((draw (N i) x : ℤ) + h : ℤ) : ℝ) by
    push_cast
    exact lt_of_lt_of_le (by linarith : (1 : ℝ) < ((N i : ℕ) : ℝ) * x + (h : ℝ)) (add_le_add_left hc _))

private theorem tendsto_eval {d : ℕ} {c : ℕ → Coeff d} {v : Coeff d}
    (hc : ∀ k, Tendsto (fun i => c i k) atTop (𝓝 (v k))) {z : ℕ → ℝ} {x : ℝ}
    (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun i => evalCoeffs (c i) (z i)) atTop (𝓝 (evalCoeffs v x)) := by
  unfold evalCoeffs
  exact tendsto_finsetSum _ fun j _ =>
    (hc j).mul ((Complex.continuous_ofReal.continuousAt.tendsto.comp hz).pow j.val)

private theorem shifted_reading_tendsto {d : ℕ} (N : ℕ → ℕ+)
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (a : ℕ → ℂ) (b : ℕ → Coeff d) (c : Coeff d) (default : ℂ)
    (hc : ∀ k, Tendsto (fun i => centered (N i) (b i) k) atTop (𝓝 (c k)))
    (h : ℤ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i => CoreSpec.signedExtension default (row (a i) (b i))
      ((draw (N i) x : ℤ) + h)) atTop (𝓝 (evalCoeffs c (Real.log x))) := by
  have hh := (Real.continuousAt_log hx.ne').tendsto.comp (shiftedRatio_tendsto N hN h hx)
  refine (tendsto_eval hc hh).congr' ?_
  filter_upwards [eventually_shift_gt_one N hN h hx] with i hi
  let z : ℤ := (draw (N i) x : ℤ) + h
  have hz : 0 < z := by omega
  have hzn : 0 < z.toNat := by omega
  have hzn' : z.toNat ≠ 1 := by omega
  change _ = CoreSpec.signedExtension default (row (a i) (b i)) z
  rw [CoreSpec.signedExtension, ite_eq_left hz,
    centeredIdentity (N i) z.toNat (N i).property hzn]
  have hcast : (z.toNat : ℝ) = (z : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz.le]
  simp only [CoreSpec.pointMass, ite_eq_right hzn', mul_zero, zero_add, hcast, z, Function.comp_apply]

private theorem ae_pos : ∀ᵐ x ∂posMeasure, (0 : ℝ) < x := by
  rw [posMeasure_eq]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
  exact hx.1

theorem jointLimit : jointLimitStatement := by
  intro d _ N hN a b c default hc
  let R (i : ℕ) := ShiftLimits.ProcessSpec.shiftedRow
    (CoreSpec.signedExtension default (row (a i) (b i)))
  let G (x : ℝ) : ℤ → ℂ := fun _ => evalCoeffs c (Real.log x)
  have hG : Measurable G := Measurable.of_eval fun _ => by
    dsimp [G, evalCoeffs]
    fun_prop
  have hR (i : ℕ) : Measurable (R i) := measurable_of_countable _
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun i => ∫ y, f y ∂(Measure.map (R i)
    (CoreSpec.uniformPrefix (N i) (N i).property : Measure ℕ))) atTop
    (𝓝 (∫ y, f y ∂(posMeasure.map G)))
  simp_rw [← map_draw, Measure.map_map (hR _) (measurable_draw _)]
  rw [integral_map hG.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  simp_rw [integral_map ((hR _).comp (measurable_draw _)).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · exact fun i => (f.continuous.measurable.comp ((hR i).comp (measurable_draw _))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun i => Eventually.of_forall fun x => f.norm_coe_le_norm _
  · filter_upwards [ae_pos] with x hx
    apply f.continuous.continuousAt.tendsto.comp
    exact tendsto_pi_nhds.mpr fun h => shifted_reading_tendsto N hN a b c default hc h hx

private def sample {d : ℕ} (N : ℕ → ℕ+) (a : ℕ → ℂ) (b : ℕ → Coeff d)
    (i : ℕ) (x : ℝ) : ℂ :=
  row (a i) (b i) (draw (N i) x)

private theorem measurable_sample {d : ℕ} (N : ℕ → ℕ+) (a : ℕ → ℂ) (b : ℕ → Coeff d)
    (i : ℕ) : Measurable (sample N a b i) :=
  (measurable_of_countable _).comp (measurable_draw _)

private theorem sample_tail {d : ℕ} (N : ℕ → ℕ+) (a : ℕ → ℂ) (b : ℕ → Coeff d)
    (i : ℕ) (K : ℝ) :
    posMeasure {x | K < ‖sample N a b i x‖} =
      (CoreSpec.uniformPrefix (N i) (N i).property : Measure ℕ)
        {n | K < ‖row (a i) (b i) n‖} := by
  rw [← map_draw, Measure.map_apply (measurable_draw _) MeasurableSet.of_discrete]
  rfl

private theorem sample_eventually {d : ℕ} (N : ℕ → ℕ+)
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (a : ℕ → ℂ) (b : ℕ → Coeff d) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ i in atTop, sample N a b i x =
      evalCoeffs (centered (N i) (b i)) (Real.log ((draw (N i) x : ℝ) / (N i : ℕ))) := by
  filter_upwards [eventually_shift_gt_one N hN 0 hx] with i hi
  have hd : 1 < draw (N i) x := by exact_mod_cast (show (1 : ℤ) < draw (N i) x by simpa using hi)
  unfold sample
  rw [centeredIdentity _ _ (N i).property (by omega)]
  simp only [CoreSpec.pointMass, ite_eq_right (show draw (N i) x ≠ 1 by omega), mul_zero, zero_add]
  rfl

private theorem ratio_tendsto (N : ℕ → ℕ+)
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i => Real.log ((draw (N i) x : ℝ) / (N i : ℕ))) atTop (𝓝 (Real.log x)) := by
  apply (Real.continuousAt_log hx.ne').tendsto.comp
  simpa using shiftedRatio_tendsto N hN 0 hx

private theorem tight_of_pointwise_bounded (f : ℕ → ℝ → ℂ)
    (hm : ∀ i, Measurable (f i)) (hb : ∀ᵐ x ∂posMeasure, ∃ C : ℝ, ∀ i, ‖f i x‖ ≤ C) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℝ, ∀ i, posMeasure {x | K < ‖f i x‖} < ε := by
  let S (K : ℕ) := ⋃ i, {x | (K : ℝ) < ‖f i x‖}
  have hanti : Antitone S := fun m n h x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, (show (m : ℝ) ≤ n by exact_mod_cast h).trans_lt hi⟩
  have hS (K : ℕ) : MeasurableSet (S K) :=
    MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (hm i).norm
  have hz : posMeasure (⋂ K, S K) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hb] with x hx
    obtain ⟨C, hC⟩ := hx
    obtain ⟨K, hK⟩ := exists_nat_gt C
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp h K)
    exact ((hC i).trans hK.le).not_gt hi
  have ht := tendsto_measure_iInter_atTop (μ := posMeasure) (fun K => (hS K).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  intro ε hε
  obtain ⟨K, hK⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨K, fun i => (measure_mono (subset_iUnion (fun i => {x | (K : ℝ) < ‖f i x‖}) i)).trans_lt hK⟩

private theorem tight_of_coeff_bound {d : ℕ} (N : ℕ → ℕ+)
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (a : ℕ → ℂ) (b : ℕ → Coeff d) (C : ℝ)
    (hC : ∀ i, ‖centered (N i) (b i)‖ ≤ C) :
    Tight N (fun i => row (a i) (b i)) := by
  have hh : ∀ᵐ x ∂posMeasure, ∃ K : ℝ, ∀ i, ‖sample N a b i x‖ ≤ K := by
    filter_upwards [ae_pos] with x hx
    let v (i : ℕ) := Real.log ((draw (N i) x : ℝ) / (N i : ℕ))
    obtain ⟨R, hR⟩ := (ratio_tendsto N hN hx).norm.bddAbove_range
    have hbound (i : ℕ) : ‖evalCoeffs (centered (N i) (b i)) (v i)‖ ≤
        ∑ k : Fin (d + 1), C * R ^ k.val := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, norm_pow, Complex.norm_real]
      exact mul_le_mul ((norm_le_pi_norm _ k).trans (hC i))
        (pow_le_pow_left₀ (norm_nonneg _) (hR (mem_range_self i)) _) (by positivity)
        ((norm_nonneg _).trans (hC i))
    obtain ⟨I, hI⟩ := eventually_atTop.mp (sample_eventually N hN a b hx)
    let s := (Finset.range I).image (fun i => ‖sample N a b i x‖)
    obtain ⟨K, hK⟩ := s.finite_toSet.bddAbove
    refine ⟨max K (∑ k : Fin (d + 1), C * R ^ k.val), fun i => ?_⟩
    by_cases hi : i < I
    · exact (hK (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)).trans (le_max_left _ _)
    · rw [hI i (Nat.le_of_not_gt hi)]
      exact (hbound i).trans (le_max_right _ _)
  intro ε hε
  obtain ⟨K, hK⟩ := tight_of_pointwise_bounded _ (measurable_sample N a b) hh ε hε
  exact ⟨K, fun i => sample_tail N a b i K ▸ hK i⟩

private theorem ae_eval_ne_zero {d : ℕ} {c : Coeff d} (hc : c ≠ 0) :
    ∀ᵐ x ∂posMeasure, evalCoeffs c (Real.log x) ≠ 0 := by
  have hp : poly c ≠ 0 := by
    intro he
    apply hc
    funext k
    rw [← poly_coeff c k, he, coeff_zero]
    rfl
  let S := {x : ℝ | 0 < x ∧ (poly c).IsRoot (Real.log x : ℂ)}
  have hS : S.Finite := (finite_setOfPred_isRoot hp).of_injOn
    (f := fun x => (Real.log x : ℂ))
    (fun _ hx => hx.2) (fun x hx y hy h =>
      Real.log_injOn_pos hx.1 hy.1 (Complex.ofReal_injective h))
  have hz : posMeasure S = 0 := by
    rw [posMeasure_eq]
    exact le_antisymm ((Measure.restrict_le_self (μ := volume)) S |>.trans (hS.measure_zero volume).le) bot_le
  filter_upwards [ae_pos, measure_eq_zero_iff_ae_notMem.mp hz] with x hx hnot
  exact fun h => hnot ⟨hx, (eval_poly c _).trans h⟩

private theorem normalized_tendsto_zero {d : ℕ} (N : ℕ → ℕ+) (a : ℕ → ℂ) (b : ℕ → Coeff d)
    (hT : Tight N (fun i => row (a i) (b i))) (M : ℕ → ℝ)
    (hM : Tendsto M atTop atTop) :
    TendstoInMeasure posMeasure (fun i x => (M i : ℂ)⁻¹ • sample N a b i x) atTop
      (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro δ hδ
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := hT ε hε
  filter_upwards [hM.eventually_gt_atTop (max 0 (K / δ))] with i hi
  have hm : 0 < M i := (le_max_left _ _).trans_lt hi
  refine le_of_lt ((measure_mono (μ := posMeasure) (show {x | δ ≤ ‖(M i : ℂ)⁻¹ • sample N a b i x - 0‖} ⊆
      {x | K < ‖sample N a b i x‖} from ?_)).trans_lt ?_)
  · intro x hx
    change δ ≤ ‖(M i : ℂ)⁻¹ • sample N a b i x - 0‖ at hx
    rw [sub_zero, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm.le,
      ← div_eq_inv_mul, le_div_iff₀ hm] at hx
    exact (by linarith [(div_lt_iff₀ hδ).mp ((le_max_right 0 _).trans_lt hi)] :
      K < δ * M i).trans_le hx
  · exact sample_tail N a b i K |>.trans_lt (hK i)

set_option maxHeartbeats 800000 in
private theorem coeff_bound_of_tight {d : ℕ} (N : ℕ → ℕ+)
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (a : ℕ → ℂ) (b : ℕ → Coeff d)
    (hT : Tight N (fun i => row (a i) (b i))) :
    ∃ C : ℝ, ∀ i, ‖centered (N i) (b i)‖ ≤ C := by
  by_contra! hb
  let v (i : ℕ) := centered (N i) (b i)
  have hu (m : ℕ) : ∃ j, m ≤ j ∧ (m : ℝ) < ‖v j‖ ∧ 0 < ‖v j‖ := by
    obtain ⟨C, hC⟩ := ((Finset.range m).image fun i => ‖v i‖).finite_toSet.bddAbove
    obtain ⟨j, hj⟩ := hb (max C m)
    refine ⟨j, Nat.le_of_not_gt fun hjm => ?_, (le_max_right _ _).trans_lt hj, ?_⟩
    · exact ((hC (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjm, rfl⟩)).trans
        (le_max_left _ _)).not_gt hj
    · exact (Nat.cast_nonneg m).trans_lt ((le_max_right _ _).trans_lt hj)
  choose j hj using hu
  let w (m : ℕ) : Coeff d := (‖v (j m)‖ : ℂ)⁻¹ • v (j m)
  have hw (m : ℕ) : ‖w m‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (hj m).2.2.ne']
  obtain ⟨c, hc, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Coeff d) 1).tendsto_subseq
    (x := w) (fun m => by simpa [Metric.mem_sphere, dist_zero_right] using hw m)
  let J := j ∘ φ
  have hJ : Tendsto J atTop atTop :=
    (tendsto_atTop_mono (fun m => (hj m).1) tendsto_id).comp hφ.tendsto_atTop
  let N' := N ∘ J
  let a' := a ∘ J
  let b' := b ∘ J
  let M (i : ℕ) := ‖v (J i)‖
  have hM : Tendsto M atTop atTop := by
    refine tendsto_atTop_mono (fun i => (hj (φ i)).2.1.le) ?_
    exact tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hT' : Tight N' (fun i => row (a' i) (b' i)) := by
    intro ε hε
    obtain ⟨K, hK⟩ := hT ε hε
    exact ⟨K, fun i => hK (J i)⟩
  let Y (i : ℕ) (x : ℝ) : ℂ := (M i : ℂ)⁻¹ • sample N' a' b' i x
  have hY : TendstoInMeasure posMeasure Y atTop (fun x => evalCoeffs c (Real.log x)) := by
    have hm (i : ℕ) : AEStronglyMeasurable (Y i) posMeasure := by
      apply Measurable.aestronglyMeasurable
      change Measurable (fun x => (M i : ℂ)⁻¹ * sample N' a' b' i x)
      exact measurable_const.mul (measurable_sample N' a' b' i)
    refine tendstoInMeasure_of_tendsto_ae (f := Y) hm ?_
    filter_upwards [ae_pos] with x hx
    have hcoef (k : Fin (d + 1)) : Tendsto (fun i => w (φ i) k) atTop (𝓝 (c k)) :=
      (continuous_apply k).continuousAt.tendsto.comp hlim
    refine (tendsto_eval hcoef (ratio_tendsto N' (hN.comp hJ) hx)).congr' ?_
    filter_upwards [sample_eventually N' (hN.comp hJ) a' b' hx] with i hi
    change evalCoeffs (w (φ i)) _ = (M i : ℂ)⁻¹ • sample N' a' b' i x
    rw [hi]
    simp only [evalCoeffs, w, v, N', J, b', Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      M, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  have hc' : c ≠ 0 := by
    intro he
    have hn : ‖c‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hc
    simp [he] at hn
  have hz := tendstoInMeasure_ae_unique hY (normalized_tendsto_zero N' a' b' hT' M hM)
  have hfalse : ∀ᵐ x ∂posMeasure, False := by
    filter_upwards [hz, ae_eval_ne_zero hc'] with x hx hx'
    exact hx' hx
  exact (IsProbabilityMeasure.ne_zero (μ := posMeasure)) (by simpa using hfalse)

theorem tightIff : tightIffStatement := by
  intro d _ N hN a b
  rw [tight_equiv N hN]
  constructor
  · intro h k
    obtain ⟨C, hC⟩ := coeff_bound_of_tight N hN a b h
    exact ⟨C, fun i => (norm_le_pi_norm _ k).trans (hC i)⟩
  · intro h
    choose C hC using h
    exact tight_of_coeff_bound N hN a b (‖C‖) fun i =>
      (pi_norm_le_iff_of_nonempty _).mpr fun k =>
        (hC k i).trans ((le_abs_self _).trans (norm_le_pi_norm C k))

private theorem expCoordinate_sum (d n : ℕ) :
    expCoordinate d n = ∑ k : Fin (d + 1),
      ((Real.log (n : ℝ) : ℂ) ^ k.val / (k.val.factorial : ℂ)) •
        AdjoinRoot.root ((X : ℂ[X]) ^ (d + 1)) ^ k.val := by
  let b : Coeff d := fun k => (Real.log (n : ℝ) : ℂ) ^ k.val / (k.val.factorial : ℂ)
  have hp : PowerSeries.trunc (d + 1)
        (PowerSeries.rescale (Real.log (n : ℝ) : ℂ) (PowerSeries.exp ℂ)) = poly b := by
    ext k
    rw [PowerSeries.coeff_trunc]
    by_cases hk : k < d + 1
    · change _ = (poly b).coeff (⟨k, hk⟩ : Fin (d + 1))
      rw [poly_coeff, ite_eq_left hk]
      simp [b, PowerSeries.coeff_rescale, div_eq_mul_inv]
    · rw [ite_eq_right hk, poly, finsetSum_coeff]
      symm
      exact Finset.sum_eq_zero fun j _ => by
        simp [coeff_monomial, show j.val ≠ k by have := j.isLt; omega]
  unfold expCoordinate
  rw [hp, poly]
  change (AdjoinRoot.mkₐ _) (∑ j, monomial j.val (b j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_pow]
  rfl

private theorem observe_eq_row (d : ℕ) (L : ObservingForm d) (n : ℕ) :
    L (representationMap d n) = row (L (1, 0)) (formCoeffs L) n := by
  let f₁ := L.comp (LinearMap.inl ℂ ℂ (logAlgebra d))
  let f₂ := L.comp (LinearMap.inr ℂ ℂ (logAlgebra d))
  have hf (a : ℂ) (z : logAlgebra d) : L (a, z) = f₁ a + f₂ z := by
    change L (a, z) = L (a, 0) + L (0, z)
    rw [← map_add]
    simp
  have h₁ (a : ℂ) : f₁ a = L (1, 0) * a := by
    have h := f₁.map_smul a (1 : ℂ)
    simpa [f₁, smul_eq_mul, mul_comm] using h
  unfold representationMap row
  rw [hf, h₁, expCoordinate_sum, map_sum]
  congr 1
  unfold evalCoeffs formCoeffs
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  simp only [smul_eq_mul, f₂, LinearMap.comp_apply, LinearMap.inr_apply]
  ring

theorem observingSeminorm : observingSeminormStatement := by
  intro d
  let f : ObservingForm d →ₗ[ℂ] (ℂ × Coeff d) :=
    { toFun := fun L => (0, formCoeffs L)
      map_add' := by
        intro L M
        apply Prod.ext
        · simp
        · funext k
          simp [formCoeffs, add_div]
      map_smul' := by
        intro r L
        apply Prod.ext
        · simp
        · funext k
          simp [formCoeffs, smul_eq_mul, mul_div_assoc] }
  choose q hq using centeredSeminorm d
  refine ⟨fun N => (q N).comp f, fun N L => hq N (f L), ?_⟩
  intro N hN L
  let a (i : ℕ) := L i (1, 0)
  let b (i : ℕ) := formCoeffs (L i)
  have hF : (fun i n => L i (representationMap d n)) = fun i => row (a i) (b i) :=
    funext fun i => funext (observe_eq_row d (L i))
  rw [hF, tight_equiv N hN]
  constructor
  · intro h
    obtain ⟨C, hC⟩ := coeff_bound_of_tight N hN a b h
    exact ⟨C, fun i => (hq (N i) (f (L i))).trans_le (hC i)⟩
  · rintro ⟨C, hC⟩
    exact tight_of_coeff_bound N hN a b C (fun i =>
      (hq (N i) (f (L i))).symm.trans_le (hC i))

theorem centeredPower : centeredPowerStatement := by
  intro d hd N hN a default
  let c : Coeff d := fun k => if k.val = d then 1 else 0
  let l (i : ℕ) : ℂ := (Real.log (N i : ℕ) : ℝ)
  let p (i : ℕ) := taylor (-l i) ((X : ℂ[X]) ^ d)
  let b (i : ℕ) : Coeff d := fun k => (p i).coeff k
  have hp (i : ℕ) : poly (b i) = p i := by
    unfold poly b
    rw [Fin.sum_univ_eq_sum_range (fun k => monomial k ((p i).coeff k))]
    exact (as_sum_range' _ _ (by dsimp only [p]; rw [natDegree_taylor, natDegree_X_pow]; omega)).symm
  have hc (i : ℕ) : centered (N i) (b i) = c := by
    have he : poly (centered (N i) (b i)) = (X : ℂ[X]) ^ d := by
      rw [← taylor_poly, hp]
      change taylor (l i) (taylor (-l i) ((X : ℂ[X]) ^ d)) = _
      rw [taylor_taylor, add_neg_cancel, taylor_zero]
    funext k
    rw [← poly_coeff (centered (N i) (b i)) k, he, coeff_X_pow]
  have hf (i n : ℕ) : row (a i) (b i) n =
      a i * CoreSpec.pointMass 1 n + ((Real.log (n : ℝ) - Real.log (N i : ℕ)) : ℝ) ^ d := by
    rw [row, ← eval_poly, hp]
    change _ + (taylor (-l i) ((X : ℂ[X]) ^ d)).eval (Real.log (n : ℝ) : ℂ) = _
    rw [taylor_eval, eval_pow, eval_X]
    simp [l, sub_eq_add_neg]
  have ht : Tight N (fun i => row (a i) (b i)) :=
    tight_of_coeff_bound N hN a b ‖c‖ (fun i => by rw [hc])
  have hw := jointLimit hd N hN a b c default (fun k => by simp [hc])
  have hF : (fun i => row (a i) (b i)) = (fun i n =>
      a i * CoreSpec.pointMass 1 n + ((Real.log (n : ℝ) - Real.log (N i : ℕ)) : ℝ) ^ d) :=
    funext fun i => funext (hf i)
  rw [hF] at ht
  exact ⟨(tight_equiv _ hN _).mpr ht, hw.congr (fun i => congrArg
    (fun F => ShiftLawSpec.ordinaryEmpiricalLaw default F (N i)) (congrFun hF i))⟩

theorem centeredPowerGrowth : centeredPowerGrowthStatement := by
  intro d hd N hN
  have hchoose : d.choose (d - 1) = d := by
    simpa only [Nat.sub_add_cancel hd] using Nat.choose_succ_self_right (d - 1)
  have hmon : (X : ℂ[X]) ^ d = monomial d 1 := by
    rw [← C_mul_X_pow_eq_monomial, map_one, one_mul]
  have ht : Tendsto (fun i => (d : ℝ) * Real.log (N i : ℕ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul_atTop
      (by exact_mod_cast (show 0 < d by omega))
  refine ht.congr fun i => ?_
  rw [taylor_coeff, hmon, hasseDeriv_monomial, eval_monomial, hchoose,
    show d - (d - 1) = 1 by omega, pow_one, mul_one, mul_neg, norm_neg, norm_mul,
    Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg]
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ (N i : ℕ) from (N i).property))

end
end ArithmeticShiftLaws.TranslatedLog
