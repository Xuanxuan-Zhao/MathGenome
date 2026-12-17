import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DiffuseAverages
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.InvariantData
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Function MeasureTheory
open scoped Topology ComplexConjugate
open Polynomial

namespace ArithmeticShiftLaws

noncomputable section

abbrev shiftAverage := @DiffuseAveragesSpec.shiftAverage
abbrev diffuseHighestDifference := @DiffuseAveragesSpec.diffuseHighestDifference

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Ω → Ω}

private theorem diff_aemeasurable (hS : MeasurePreserving S μ μ)
    {V : Ω → Circle} (hV : AEMeasurable V μ) :
    AEMeasurable (multiplicativeDifference S V) μ :=
  (hV.comp_quasiMeasurePreserving hS.quasiMeasurePreserving).mul hV.inv

private theorem lag_aemeasurable (hS : MeasurePreserving S μ μ)
    {V : Ω → Circle} (hV : AEMeasurable V μ) (l : ℕ) :
    AEMeasurable (lagDifference S l V) μ :=
  (hV.comp_quasiMeasurePreserving (hS.iterate l).quasiMeasurePreserving).mul hV.inv

omit [MeasurableSpace Ω] in
private theorem iterated_succ (S : Ω → Ω) (d : ℕ) (V : Ω → Circle) :
    iteratedDifference S (d + 1) V = multiplicativeDifference S (iteratedDifference S d V) :=
  Function.iterate_succ_apply' _ _ _

private theorem iterated_aemeasurable (hS : MeasurePreserving S μ μ)
    {V : Ω → Circle} (hV : AEMeasurable V μ) (d : ℕ) :
    AEMeasurable (iteratedDifference S d V) μ := by
  induction d with
  | zero => exact hV
  | succ d ih => rw [iterated_succ]; exact diff_aemeasurable hS ih

private theorem ae_invariant_iterates {E : Type*} {A : Ω → E}
    (hS : MeasurePreserving S μ μ) (hA : A ∘ S =ᵐ[μ] A) :
    ∀ᵐ x ∂μ, ∀ j : ℕ, A (S^[j] x) = A x := by
  apply ae_all_iff.mpr
  intro j
  induction j with
  | zero => exact ae_of_all _ fun _ => rfl
  | succ j ih =>
    filter_upwards [ih, (hS.iterate j).quasiMeasurePreserving.ae_eq_comp hA] with x hx hnext
    change A (S (S^[j] x)) = A (S^[j] x) at hnext
    rw [iterate_succ_apply', hnext, hx]

omit [MeasurableSpace Ω] in
private theorem orbit_geometric {V : Ω → Circle} {x : Ω}
    (hx : ∀ j : ℕ, multiplicativeDifference S V (S^[j] x) =
      multiplicativeDifference S V x) (j : ℕ) :
    V (S^[j] x) = multiplicativeDifference S V x ^ j * V x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : V (S (S^[j] x)) =
        multiplicativeDifference S V (S^[j] x) * V (S^[j] x) := by
      simp [InvariantDataSpec.multiplicativeDifference, mul_assoc]
    rw [iterate_succ_apply', hstep, hx j, ih, pow_succ']
    ac_rfl

omit [MeasurableSpace Ω] in
private theorem diff_lag_commute (S : Ω → Ω) (l : ℕ) :
    Function.Commute (multiplicativeDifference S) (lagDifference S l) := by
  intro V
  funext x
  change V (S^[l] (S x)) * (V (S x))⁻¹ * (V (S^[l] x) * (V x)⁻¹)⁻¹ =
    (V (S (S^[l] x)) * (V (S^[l] x))⁻¹) * (V (S x) * (V x)⁻¹)⁻¹
  rw [(Function.Commute.iterate_self S l) x]
  simp [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]

private theorem ae_not_value {A : Ω → Circle} (hA : AEMeasurable A μ)
    (h : NullSingletonClass (μ.map A)) (a : Circle) : ∀ᵐ x ∂μ, A x ≠ a := by
  let := h
  rw [ae_iff]
  simpa only [not_ne_iff, ← Set.preimage_singleton,
    ← Measure.map_apply_of_aemeasurable hA (measurableSet_singleton a)] using
    (measure_singleton a : μ.map A {a} = 0)

private theorem null_singleton_comp {A : Ω → Circle} {f : Circle → Circle}
    (hA : AEMeasurable A μ) (h : NullSingletonClass (μ.map A)) (hf : Measurable f)
    (hfibre : ∀ y : Circle, (f ⁻¹' {y}).Countable) :
    NullSingletonClass (μ.map (f ∘ A)) := by
  let := h
  refine ⟨fun y => ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hA,
    Measure.map_apply hf (measurableSet_singleton y)]
  exact (hfibre y).measure_zero _

/-- Every positive power map on the circle has finite fibres. -/
private theorem finite_power_fibre (l : ℕ) (hl : 0 < l) (y : Circle) :
    ((fun z : Circle => z ^ l) ⁻¹' {y}).Finite := by
  let p : ℂ[X] := Polynomial.X ^ l - Polynomial.C (y : ℂ)
  have hp : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hl _
  refine ((Polynomial.finite_setOfPred_isRoot hp).preimage
    Circle.coe_injective.injOn).subset ?_
  intro z hz
  change z ^ l = y at hz
  simpa [p, Polynomial.IsRoot.def, sub_eq_zero] using congrArg (fun t : Circle => (t : ℂ)) hz

theorem diffuseLag : DiffuseAveragesSpec.diffuseLag := by
  intro Ω inst μ S V d l hl hS hV htop
  let A := iteratedDifference S (d + 2) V
  rcases htop with ⟨hinv, hna⟩
  have hid : iteratedDifference S (d + 1) (lagDifference S l V) =ᵐ[μ]
      fun x => A x ^ l := by
    have hcomm := ((diff_lag_commute S l).iterate_left (d + 1)) V
    change iteratedDifference S (d + 1) (lagDifference S l V) =
      lagDifference S l (iteratedDifference S (d + 1) V) at hcomm
    rw [hcomm]
    filter_upwards [ae_invariant_iterates hS hinv] with x hx
    change ∀ j : ℕ, A (S^[j] x) = A x at hx
    dsimp only [A] at hx
    rw [iterated_succ] at hx
    have hg := orbit_geometric hx l
    simp only [InvariantDataSpec.lagDifference, hg, mul_assoc, mul_inv_cancel, mul_one]
    exact congrArg (fun z : Circle => z ^ l) (congrFun (iterated_succ S (d + 1) V) x).symm
  refine ⟨hid, ?_, ?_⟩
  · refine (hS.quasiMeasurePreserving.ae_eq_comp hid).trans ?_
    exact (show (fun x => A (S x) ^ l) =ᵐ[μ] (fun x => A x ^ l) from
      hinv.mono fun x hx => congrArg (fun z : Circle => z ^ l) hx).trans hid.symm
  · rw [Measure.map_congr hid]
    exact null_singleton_comp (iterated_aemeasurable hS hV _) hna
      (continuous_pow l).measurable (fun y => (finite_power_fibre l hl y).countable)

private theorem diff_congr (hS : MeasurePreserving S μ μ) {V W : Ω → Circle}
    (h : V =ᵐ[μ] W) :
    multiplicativeDifference S V =ᵐ[μ] multiplicativeDifference S W := by
  filter_upwards [h, hS.quasiMeasurePreserving.ae_eq_comp h] with x hx hsx
  change V (S x) = W (S x) at hsx
  simp only [InvariantDataSpec.multiplicativeDifference, hx, hsx]

private theorem iterated_congr (hS : MeasurePreserving S μ μ) {V W : Ω → Circle}
    (h : V =ᵐ[μ] W) (d : ℕ) :
    iteratedDifference S d V =ᵐ[μ] iteratedDifference S d W := by
  induction d with
  | zero => exact h
  | succ d ih => simp only [iterated_succ]; exact diff_congr hS ih

omit [MeasurableSpace Ω] in
private theorem iterated_mul (S : Ω → Ω) (d : ℕ) (V W : Ω → Circle) :
    iteratedDifference S d (V * W) = iteratedDifference S d V * iteratedDifference S d W := by
  have hm : ∀ A B : Ω → Circle,
      multiplicativeDifference S (A * B) =
        multiplicativeDifference S A * multiplicativeDifference S B := by
    intro A B
    funext x
    change A (S x) * B (S x) * (A x * B x)⁻¹ =
      (A (S x) * (A x)⁻¹) * (B (S x) * (B x)⁻¹)
    simp only [mul_inv_rev]; ac_rfl
  induction d with
  | zero => rfl
  | succ d ih => simp only [iterated_succ, ih, hm]

omit [MeasurableSpace Ω] in
private theorem iterated_const_succ (S : Ω → Ω) (d : ℕ) (c : Circle) :
    iteratedDifference S (d + 1) (fun _ : Ω => c) = 1 := by
  induction d with
  | zero =>
    funext x
    change c * c⁻¹ = 1
    simp
  | succ d ih =>
    rw [iterated_succ, ih]
    funext x
    change (1 : Circle) * 1⁻¹ = 1
    simp

theorem diffuseEigenphase : DiffuseAveragesSpec.diffuseEigenphase := by
  intro Ω inst μ S V W c d hd hS hV hW htop
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hfirst : multiplicativeDifference S W =ᵐ[μ] fun _ => c := by
    filter_upwards [hW] with x hx
    change W (S x) = c * W x at hx
    simp [InvariantDataSpec.multiplicativeDifference, hx, mul_assoc]
  have hiter : iteratedDifference S (k + 1) W =ᵐ[μ]
      iteratedDifference S k (fun _ => c) :=
    iterated_congr hS hfirst k
  let A := iteratedDifference S (k + 1) V
  let r : Circle := if k = 0 then c else 1
  have hk : iteratedDifference S k (fun _ : Ω => c) = fun _ => r := by
    cases k with
    | zero => simp [r, InvariantDataSpec.iteratedDifference]
    | succ k => simp [r, iterated_const_succ, Pi.one_def]
  have hprod : iteratedDifference S (k + 1) (V * W) =ᵐ[μ] fun x => A x * r := by
    rw [iterated_mul]
    rw [hk] at hiter
    exact hiter.mono fun x hx => congrArg (A x * ·) hx
  rcases htop with ⟨hinv, hna⟩
  have hinv' : (fun x => A (S x) * r) =ᵐ[μ] (fun x => A x * r) :=
    hinv.mono fun x hx => congrArg (· * r) hx
  refine ⟨(hS.quasiMeasurePreserving.ae_eq_comp hprod).trans (hinv'.trans hprod.symm), ?_⟩
  rw [Measure.map_congr hprod]
  exact null_singleton_comp (iterated_aemeasurable hS hV _) hna
    (continuous_id.mul continuous_const).measurable
    (fun y => ((Set.finite_singleton y).preimage (mul_left_injective r).injOn).countable)

theorem diffuseInvariantPhase : DiffuseAveragesSpec.diffuseInvariantPhase := by
  intro Ω inst μ S V W d hd hS hV hW
  exact diffuseEigenphase (μ := μ) S V W 1 d hd hS hV (by simpa using hW)

theorem diffuseGeometricBase : DiffuseAveragesSpec.diffuseGeometricBase := by
  intro Ω inst μ S V hS hV htop
  rcases htop with ⟨hinv, hna⟩
  filter_upwards [ae_invariant_iterates hS hinv,
    ae_not_value (diff_aemeasurable hS hV) hna 1] with x hx hne
  let a : Circle := multiplicativeDifference S V x
  have hgeom (H : ℕ) : shiftAverage S V H x =
      (H : ℂ)⁻¹ * (((a : ℂ) ^ H - 1) / ((a : ℂ) - 1) * (V x : ℂ)) := by
    simp only [DiffuseAveragesSpec.shiftAverage, orbit_geometric hx, Circle.coe_mul,
      Circle.coe_pow, ← Finset.sum_mul]
    rw [geom_sum_eq]
    exact mt Circle.coe_eq_one.mp hne
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun H : ℕ => (H : ℝ)⁻¹ * (2 / ‖(a : ℂ) - 1‖))
    (fun _ => norm_nonneg _) (fun H => ?_) ?_
  · change ‖shiftAverage S V H x‖ ≤ _
    rw [hgeom H, norm_mul, norm_mul, norm_div, Circle.norm_coe, mul_one, norm_inv,
      Complex.norm_natCast]
    gcongr
    calc
      ‖(a : ℂ) ^ H - 1‖ ≤ ‖(a : ℂ) ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow]
  · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      (2 / ‖(a : ℂ) - 1‖)

variable [IsProbabilityMeasure μ]

private theorem phase_integrable {V : Ω → Circle} (hV : AEMeasurable V μ) :
    Integrable (fun x => (V x : ℂ)) μ :=
  Integrable.of_bound ((continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).measurable.comp_aemeasurable hV).aestronglyMeasurable
    1 (ae_of_all _ fun x => (Circle.norm_coe (V x)).le)

omit [IsProbabilityMeasure μ] in
private theorem average_aemeasurable (hS : MeasurePreserving S μ μ)
    {V : Ω → Circle} (hV : AEMeasurable V μ) (H : ℕ) :
    AEMeasurable (shiftAverage S V H) μ := by
  unfold shiftAverage DiffuseAveragesSpec.shiftAverage
  refine aemeasurable_const.mul ?_
  refine Finset.aemeasurable_fun_sum _ fun j _ => ?_
  exact (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).measurable.comp_aemeasurable
    (hV.comp_quasiMeasurePreserving (hS.iterate j).quasiMeasurePreserving)

omit [MeasurableSpace Ω] in
private theorem average_norm_le_one (S : Ω → Ω) (V : Ω → Circle) (H : ℕ) (x : Ω) :
    ‖shiftAverage S V H x‖ ≤ 1 := by
  have hsum : ‖∑ j ∈ Finset.range H, (V (S^[j] x) : ℂ)‖ ≤ (H : ℝ) := by
    simpa using norm_sum_le (Finset.range H) (fun j => (V (S^[j] x) : ℂ))
  unfold shiftAverage DiffuseAveragesSpec.shiftAverage
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (H : ℝ)⁻¹ * H := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 1 := inv_mul_le_one

omit [IsProbabilityMeasure μ] in
private theorem integral_iterate (hS : MeasurePreserving S μ μ) (j : ℕ)
    {f : Ω → ℂ} (hf : AEStronglyMeasurable f μ) :
    (∫ x, f (S^[j] x) ∂μ) = ∫ x, f x ∂μ := by
  have hj := hS.iterate j
  have hf' : AEStronglyMeasurable f (μ.map S^[j]) := hj.map_eq.symm ▸ hf
  rw [← integral_map hj.aemeasurable hf', hj.map_eq]

private theorem average_integral (hS : MeasurePreserving S μ μ)
    {V : Ω → Circle} (hV : AEMeasurable V μ) {H : ℕ} (hH : 0 < H) :
    (∫ x, shiftAverage S V H x ∂μ) = ∫ x, (V x : ℂ) ∂μ := by
  unfold shiftAverage DiffuseAveragesSpec.shiftAverage
  rw [integral_const_mul, integral_finsetSum]
  · have hj (j : ℕ) : (∫ x, (V (S^[j] x) : ℂ) ∂μ) = ∫ x, (V x : ℂ) ∂μ :=
      integral_iterate hS j (phase_integrable hV).aestronglyMeasurable
    simp only [hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    rw [inv_mul_cancel₀ (by exact_mod_cast hH.ne'), one_mul]
  · exact fun j _ => phase_integrable
      (hV.comp_quasiMeasurePreserving (hS.iterate j).quasiMeasurePreserving)

private theorem corr_integrable (hS : MeasurePreserving S μ μ)
    {V : Ω → Circle} (hV : AEMeasurable V μ) (i j : ℕ) :
    Integrable (fun x => (V (S^[i] x) : ℂ) * conj (V (S^[j] x) : ℂ)) μ := by
  simp only [← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
  exact phase_integrable
    ((hV.comp_quasiMeasurePreserving (hS.iterate i).quasiMeasurePreserving).mul
      (hV.comp_quasiMeasurePreserving (hS.iterate j).quasiMeasurePreserving).inv)

/-- Stationarity reduces every off-diagonal term to a positive-lag correlation or its conjugate. -/
private theorem average_sq_of_zero_lags (hS : MeasurePreserving S μ μ)
    {V : Ω → Circle} (hV : AEMeasurable V μ)
    (hzero : ∀ l : ℕ, 0 < l → (∫ x, (lagDifference S l V x : ℂ) ∂μ) = 0)
    {H : ℕ} (hH : 0 < H) :
    (∫ x, ‖shiftAverage S V H x‖ ^ 2 ∂μ) = (H : ℝ)⁻¹ := by
  classical
  let u (i : ℕ) (x : Ω) : ℂ := V (S^[i] x)
  have hpair_pos {i j : ℕ} (hij : j < i) :
      (∫ x, u i x * conj (u j x) ∂μ) = 0 := by
    let l := i - j
    have hli : l + j = i := Nat.sub_add_cancel hij.le
    calc
      _ = ∫ x, (lagDifference S l V (S^[j] x) : ℂ) ∂μ := by
        congr 1
        funext x
        simp only [u, InvariantDataSpec.lagDifference, Circle.coe_mul,
          Circle.coe_inv_eq_conj, ← iterate_add_apply, hli]
      _ = ∫ x, (lagDifference S l V x : ℂ) ∂μ :=
        integral_iterate hS j (phase_integrable (lag_aemeasurable hS hV l)).aestronglyMeasurable
      _ = 0 := hzero l (Nat.sub_pos_of_lt hij)
  have hpair (i j : ℕ) : (∫ x, u i x * conj (u j x) ∂μ) = if i = j then 1 else 0 := by
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h.ne', hpair_pos h]
    · simp [u, Complex.mul_conj]
    · simp only [h.ne, ite_false]
      calc
        _ = conj (∫ x, u j x * conj (u i x) ∂μ) := by
          rw [← integral_conj]
          congr 1
          funext x
          simp [mul_comm]
        _ = 0 := by rw [hpair_pos h, map_zero]
  have hpoint (x : Ω) : (↑(‖shiftAverage S V H x‖ ^ 2) : ℂ) =
      ((H : ℝ)⁻¹ ^ 2 : ℝ) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
        u i x * conj (u j x) := by
    unfold shiftAverage DiffuseAveragesSpec.shiftAverage
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    congr 1
    simp only [u, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, integral_congr_ae (ae_of_all _ hpoint), integral_const_mul,
    integral_finsetSum]
  · have hinner (i : ℕ) :
        (∫ x, ∑ j ∈ Finset.range H, u i x * conj (u j x) ∂μ) =
          ∑ j ∈ Finset.range H, if i = j then (1 : ℂ) else 0 := by
      rw [integral_finsetSum _ (f := fun j x => u i x * conj (u j x))
        (fun j _ => corr_integrable hS hV i j)]
      simp only [hpair]
    simp only [hinner, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hsum (i : ℕ) (hi : i ∈ Finset.range H) :
        (∑ j ∈ Finset.range H, if i = j then (1 : ℂ) else 0) = 1 := by
      simp [hi]
    rw [Finset.sum_congr rfl hsum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp [show (H : ℂ) ≠ 0 by exact_mod_cast hH.ne']
  · exact fun i _ => integrable_finsetSum _ fun j _ => corr_integrable hS hV i j

private theorem average_norm_sq_integrable (hS : MeasurePreserving S μ μ)
    {V : Ω → Circle} (hV : AEMeasurable V μ) (H : ℕ) :
    Integrable (fun x => ‖shiftAverage S V H x‖ ^ 2) μ := by
  refine Integrable.of_bound ((average_aemeasurable hS hV H).norm.pow_const 2).aestronglyMeasurable
    1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [average_norm_le_one S V H x, norm_nonneg (shiftAverage S V H x)]

/-- The square of the integral is bounded by the integral of the square on a probability space. -/
private theorem integral_sq_bound {f : Ω → ℂ} (hf : Integrable f μ)
    (hf₂ : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let c := ‖∫ x, f x ∂μ‖
  have hbound : c ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f
  have h := integral_mono (hf.norm.const_mul (2 * c)) ((integrable_const (c ^ 2)).add hf₂)
    (fun x => show (2 * c) * ‖f x‖ ≤ c ^ 2 + ‖f x‖ ^ 2 by nlinarith [sq_nonneg (‖f x‖ - c)])
  rw [integral_const_mul, integral_add' (integrable_const _) hf₂, integral_const] at h
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
  have hmul := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2 * c by positivity)
  change c ^ 2 ≤ _
  linarith

theorem diffuseIntegralZero : DiffuseAveragesSpec.diffuseIntegralZero := by
  intro Ω inst μ hprob S V d hd hS hV htop
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  induction k generalizing V with
  | zero =>
    have hlim := diffuseGeometricBase (μ := μ) S V hS hV htop
    have havg : Tendsto (fun H => ∫ x, shiftAverage S V H x ∂μ) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℂ))
        (fun _ : Ω => 1) (fun H => (average_aemeasurable hS hV H).aestronglyMeasurable)
        (integrable_const _) (fun H => ae_of_all _ (average_norm_le_one S V H)) hlim
    have hconst : ∀ᶠ H : ℕ in atTop, (∫ x, shiftAverage S V H x ∂μ) = ∫ x, (V x : ℂ) ∂μ :=
      (eventually_gt_atTop 0).mono fun _ hH => average_integral hS hV hH
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ hx => hx.symm)) havg
  | succ k ih =>
    have hlags (l : ℕ) (hl : 0 < l) : (∫ x, (lagDifference S l V x : ℂ) ∂μ) = 0 :=
      ih _ (lag_aemeasurable hS hV l) (Nat.succ_pos _) (diffuseLag (μ := μ) S V k l hl hS hV htop).2
    have hbound : ∀ᶠ H : ℕ in atTop, ‖∫ x, (V x : ℂ) ∂μ‖ ^ 2 ≤ (H : ℝ)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
      rw [← average_integral hS hV hH, ← average_sq_of_zero_lags hS hV hlags hH]
      exact integral_sq_bound
        (Integrable.of_bound (average_aemeasurable hS hV H).aestronglyMeasurable _
          (ae_of_all _ (average_norm_le_one S V H)))
        (average_norm_sq_integrable hS hV H)
    have h := ge_of_tendsto tendsto_inv_atTop_nhds_zero_nat hbound
    simpa using h

theorem diffuseLagCorrelations : DiffuseAveragesSpec.diffuseLagCorrelations := by
  intro Ω inst μ hprob S V d l hl hS hV htop
  exact diffuseIntegralZero (μ := μ) S (lagDifference S l V) (d + 1) (by omega)
    hS (lag_aemeasurable hS hV l) (diffuseLag (μ := μ) S V d l hl hS hV htop).2

theorem diffuseAverageNormSquared : DiffuseAveragesSpec.diffuseAverageNormSquared := by
  intro Ω inst μ hprob S V d H hH hS hV htop
  exact average_sq_of_zero_lags hS hV
    (fun l hl => diffuseLagCorrelations (μ := μ) S V d l hl hS hV htop) hH

theorem diffuseAverageL2 : DiffuseAveragesSpec.diffuseAverageL2 := by
  intro Ω inst μ hprob S V d hd hS hV htop
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  cases k with
  | zero =>
    simpa using tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun _ : Ω => 1) (fun H => (average_norm_sq_integrable hS hV H).aestronglyMeasurable)
      (integrable_const _) (fun H => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [average_norm_le_one S V H x, norm_nonneg (shiftAverage S V H x)])
      ((diffuseGeometricBase (μ := μ) S V hS hV htop).mono fun x hx => by
        simpa using hx.norm.pow 2)
  | succ k =>
    exact tendsto_inv_atTop_nhds_zero_nat.congr' <|
      (eventually_gt_atTop (0 : ℕ)).mono fun H hH =>
        (diffuseAverageNormSquared (μ := μ) S V k H hH hS hV htop).symm

theorem diffuseWeightedAverageL2 : DiffuseAveragesSpec.diffuseWeightedAverageL2 := by
  intro Ω inst μ hprob S V b d hd hS hV htop hb hinv ⟨C, hC⟩
  have hmeas (H : ℕ) :
      AEMeasurable (fun x => ‖b x * shiftAverage S V H x‖ ^ 2) μ :=
    (hb.mul (average_aemeasurable hS hV H)).norm.pow_const 2
  have hdom (H : ℕ) : ∀ᵐ x ∂μ,
      ‖b x * shiftAverage S V H x‖ ^ 2 ≤ C ^ 2 * ‖shiftAverage S V H x‖ ^ 2 := by
    filter_upwards [hC] with x hx
    rw [norm_mul, mul_pow]
    gcongr
  have hint (H : ℕ) : Integrable (fun x => ‖b x * shiftAverage S V H x‖ ^ 2) μ := by
    refine Integrable.of_bound (hmeas H).aestronglyMeasurable (C ^ 2) ?_
    filter_upwards [hdom H] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine hx.trans ?_
    calc
      _ ≤ C ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (average_norm_le_one S V H x))
          (sq_nonneg C)
      _ ≤ _ := (mul_one _).le
  have hl2 := diffuseAverageL2 (μ := μ) S V d hd hS hV htop
  have ht : Tendsto (fun H => ∫ x, ‖b x * shiftAverage S V H x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun H => integral_nonneg (fun _ => sq_nonneg _))
      (g := fun H => C ^ 2 * ∫ x, ‖shiftAverage S V H x‖ ^ 2 ∂μ) (fun H => ?_) ?_
    · rw [← integral_const_mul]
      exact integral_mono_ae (hint H) ((average_norm_sq_integrable hS hV H).const_mul _) (hdom H)
    · simpa using hl2.const_mul (C ^ 2)
  refine ht.congr fun H => integral_congr_ae ?_
  filter_upwards [ae_invariant_iterates hS hinv] with x hx
  simp only [hx, DiffuseAveragesSpec.shiftAverage, ← Finset.mul_sum]
  rw [← mul_assoc, mul_comm (b x), mul_assoc]

end

end ArithmeticShiftLaws
