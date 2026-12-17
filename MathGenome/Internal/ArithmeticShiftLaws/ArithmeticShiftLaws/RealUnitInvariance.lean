import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RealUnitInvariance
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PartialDilations
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeRatioPairs
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Moments.Variance

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace ArithmeticShiftLaws

open ResidueSpecs PartialDilationsSpec RealUnitInvarianceSpec

noncomputable section

private abbrev window (b : ℝ) : Set Space := univ ×ˢ Ioo 0 b
private abbrev law : Measure Space := ambientMeasure.restrict (window 1)
private abbrev cylinder (d : ℕ) [NeZero d] : Set Space := {x | dividesValue d x.1}

private theorem window_measurable (b : ℝ) : MeasurableSet (window b) :=
  MeasurableSet.univ.prod measurableSet_Ioo

private theorem cylinder_measurable (d : ℕ) [NeZero d] : MeasurableSet (cylinder d) :=
  (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber d 0).1.measurableSet.preimage measurable_fst

private instance : IsProbabilityMeasure law := by
  constructor
  rw [Measure.restrict_apply_univ]
  change (haarValue.prod volume) (univ ×ˢ Ioo (0 : ℝ) 1) = 1
  simp [Measure.prod_prod]

private theorem cylinder_mass (d : ℕ) [NeZero d] : law (cylinder d) = (d : ℝ≥0∞)⁻¹ := by
  have hS : cylinder d ∩ window 1 =
      {z | dividesValue d z} ×ˢ Ioo (0 : ℝ) 1 := by ext x; simp [cylinder]
  rw [Measure.restrict_apply (cylinder_measurable d), hS, ambientMeasure, Measure.prod_prod]
  rw [show haarValue {z | dividesValue d z} = (d : ℝ≥0∞)⁻¹ from by
    simpa [dividesValue] using ResidueQuotient.affineClassMass d 0]
  simp

private theorem coprime_cylinders (d e : ℕ) [NeZero d] [NeZero e] (h : d.Coprime e) :
    cylinder d ∩ cylinder e = cylinder (d * e) := by
  ext x
  change (residueValue d x.1 = 0 ∧ residueValue e x.1 = 0) ↔ residueValue (d * e) x.1 = 0
  have h₁ := OrdinaryV89.ProfiniteInt.residue_compatible d (d * e) (dvd_mul_right d e) x.1
  have h₂ := OrdinaryV89.ProfiniteInt.residue_compatible e (d * e) (dvd_mul_left e d) x.1
  rw [← h₁, ← h₂]
  change (_ = 0 ∧ _ = 0) ↔ residueValue (d * e) x.1 = 0
  let R := residueValue (d * e) x.1
  change (ZMod.castHom _ (ZMod d) R = 0 ∧ ZMod.castHom _ (ZMod e) R = 0) ↔ R = 0
  rw [← ZMod.natCast_zmod_val R, map_natCast, map_natCast]
  simp only [ZMod.natCast_eq_zero_iff]
  exact ⟨fun H => h.mul_dvd_of_dvd_of_dvd H.1 H.2,
    fun H => ⟨(dvd_mul_right d e).trans H, (dvd_mul_left e d).trans H⟩⟩

private theorem unit_haar (a : profiniteIntValueˣ) :
    MeasurePreserving (fun z : profiniteIntValue => (a : profiniteIntValue) * z)
      haarValue haarValue := by
  let A : profiniteIntValue →+ profiniteIntValue :=
    ⟨⟨fun z => (a : profiniteIntValue) * z, mul_zero _⟩, mul_add _⟩
  have hcont : Continuous A := continuous_const.mul continuous_id
  have hsurj : Function.Surjective A := by
    intro z
    refine ⟨(↑a⁻¹ : profiniteIntValue) * z, ?_⟩
    change (a : profiniteIntValue) * ((↑a⁻¹ : profiniteIntValue) * z) = z
    simp [← mul_assoc]
  exact AddMonoidHom.measurePreserving hcont hsurj rfl

private theorem unit_dilation_measurable (a : profiniteIntValueˣ) (r : ℝ) :
    Measurable (unitDilation a r) :=
  (unit_haar a).measurable.prodMap (measurable_const_mul _)

private theorem unit_dilation_map (a : profiniteIntValueˣ) {r : ℝ} (hr : 0 < r) :
    Measure.map (unitDilation a r) (ambientMeasure.restrict (window (min 1 r⁻¹))) =
      ENNReal.ofReal r⁻¹ • ambientMeasure.restrict (window (min r 1)) := by
  have hp : Ioo (0 : ℝ) (min 1 r⁻¹) =
      (fun u => r * u) ⁻¹' Ioo (0 : ℝ) (min r 1) := by
    ext u
    simp only [mem_Ioo, lt_min_iff, mem_preimage]
    have h1 : r * u < r ↔ u < 1 := by
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ hr : r * u < r * 1 ↔ u < 1)
    have h2 : r * u < 1 ↔ u < r⁻¹ := by
      simpa only [mul_inv_cancel₀ hr.ne'] using
        (mul_lt_mul_iff_right₀ hr : r * u < r * r⁻¹ ↔ u < r⁻¹)
    rw [mul_pos_iff_of_pos_left hr, h1, h2]
  have hreal : Measure.map (fun u => r * u) (volume.restrict (Ioo 0 (min 1 r⁻¹))) =
      ENNReal.ofReal r⁻¹ • volume.restrict (Ioo 0 (min r 1)) := by
    rw [hp, ← Measure.restrict_map (measurable_const_mul _) measurableSet_Ioo,
      Real.map_volume_mul_left hr.ne', abs_of_pos (inv_pos.mpr hr), Measure.restrict_smul]
  have hw (b : ℝ) : ambientMeasure.restrict (window b) =
      haarValue.prod (volume.restrict (Ioo 0 b)) := by
    simp [ambientMeasure, ← Measure.prod_restrict]
  rw [hw, hw]
  change Measure.map (Prod.map _ (fun u => r * u)) _ = _
  rw [← Measure.map_prod_map _ _ (unit_haar a).measurable (measurable_const_mul _),
    (unit_haar a).map_eq, hreal, Measure.prod_smul_right]

private theorem residue_of_dilation (q c d : ℕ) [NeZero q] [NeZero d]
    (a : profiniteIntValueˣ) (hd : (d : ZMod q) = 1)
    (hc : (c : ZMod q) = residueValue q (a : profiniteIntValue))
    {x : Space} (hx : x ∈ cylinder d) (r : ℝ) :
    residueValue q (dilation c d x).1 = residueValue q (unitDilation a r x).1 := by
  classical
  change dividesValue d x.1 at hx
  let y : ResidueQuotientSpec.Divisible d := ⟨x.1, hx⟩
  have h := congrArg (residueValue q) (ResidueQuotient.divideMul d y)
  simp only [map_mul, map_natCast, hd, one_mul] at h
  change (residueValue q) (if H : dividesValue d x.1 then
      ResidueQuotientSpec.rescale c d ⟨x.1, H⟩ else 0) =
    (residueValue q) ((a : profiniteIntValue) * x.1)
  rw [dite_eq_left hx]
  change residueValue q ((c : profiniteIntValue) * ResidueQuotientSpec.divide d y) = _
  rw [map_mul, map_natCast, hc, h, map_mul]


/-- Compactness gives one residue modulus and one position tolerance for a continuous test. -/
private theorem finite_residue_control {g : Space → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (_ : NeZero q) (δ : ℝ), 0 < δ ∧
      ∀ x y : Space, x.2 ∈ Icc (0 : ℝ) 1 → y.2 ∈ Icc (0 : ℝ) 1 →
        residueValue q x.1 = residueValue q y.1 → |x.2 - y.2| < δ →
        |g x - g y| < ε := by
  let S : Set Space := univ ×ˢ Icc 0 1
  let K : Set (Space × Space) := (S ×ˢ S) ∩ {xy | ε ≤ |g xy.1 - g xy.2|}
  let U (n : ℕ) : Set (Space × Space) := {xy |
    residueValue (n + 1) xy.1.1 ≠ residueValue (n + 1) xy.2.1 ∨
      1 / ((n : ℝ) + 1) < |xy.1.2 - xy.2.2|}
  have hK : IsCompact K :=
    ((isCompact_univ.prod isCompact_Icc).prod (isCompact_univ.prod isCompact_Icc)).inter_right
      (isClosed_le continuous_const ((hg.comp continuous_fst).sub
        (hg.comp continuous_snd)).abs)
  have hU (n : ℕ) : IsOpen (U n) := by
    let h := OrdinaryV89.ProfiniteInt.continuous_residue (n + 1)
    exact (isClosed_eq (h.comp (continuous_fst.comp continuous_fst))
      (h.comp (continuous_fst.comp continuous_snd))).isOpen_compl.union
      (isOpen_lt continuous_const ((continuous_snd.comp continuous_fst).sub
        (continuous_snd.comp continuous_snd)).abs)
  have hcover : K ⊆ ⋃ n, U n := by
    intro xy hxy
    obtain ⟨x, y⟩ := xy
    by_cases hz : x.1 = y.1
    · have hu : x.2 ≠ y.2 := by
        intro he
        have h : x = y := Prod.ext hz he
        have hk := hxy.2
        change ε ≤ |g x - g y| at hk
        rw [h, sub_self, abs_zero] at hk
        exact hε.not_ge hk
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hu))
      exact mem_iUnion.mpr ⟨n, Or.inr hn⟩
    · by_contra! hn
      apply hz
      apply OrdinaryV89.ProfiniteInt.ext_of_residue
      intro q hq
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
      by_contra he
      exact hn (mem_iUnion.mpr ⟨n, Or.inl he⟩)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hcover
  let q := ∏ n ∈ s, (n + 1)
  have : NeZero q := ⟨Finset.prod_ne_zero_iff.mpr fun n _ => Nat.succ_ne_zero n⟩
  let δ : ℝ := 1 / ((s.sup id : ℕ) + 1)
  refine ⟨q, inferInstance, δ, by dsimp [δ]; positivity, ?_⟩
  intro x y hx hy hres hdist
  by_contra! hgxy
  have hxy : (x,y) ∈ K := ⟨⟨⟨mem_univ _, hx⟩, ⟨mem_univ _, hy⟩⟩, hgxy⟩
  obtain ⟨n, hn, hbad⟩ := mem_iUnion₂.mp (hs hxy)
  have hdvd : n + 1 ∣ q := Finset.dvd_prod_of_mem _ hn
  have hsame : residueValue (n + 1) x.1 = residueValue (n + 1) y.1 := by
    rw [← OrdinaryV89.ProfiniteInt.residue_compatible (n + 1) q hdvd x.1,
      ← OrdinaryV89.ProfiniteInt.residue_compatible (n + 1) q hdvd y.1]
    exact congrArg _ hres
  have hle : (n : ℝ) ≤ (s.sup id : ℕ) := by
    exact_mod_cast (Finset.le_sup (f := id) hn)
  rcases hbad with hbad | hbad
  · exact hbad hsame
  · have hnδ : δ ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (hbad.trans_le (hdist.le.trans hnδ)).false

private def primeIndicator (p : ℕ) [NeZero p] : Space → ℝ :=
  (cylinder p).indicator (fun _ => 1)

private theorem primeIndicator_measurable (p : ℕ) [NeZero p] :
    Measurable (primeIndicator p) :=
  measurable_const.indicator (cylinder_measurable p)

private theorem primeIndicator_bounds (p : ℕ) [NeZero p] (x : Space) :
    0 ≤ primeIndicator p x ∧ primeIndicator p x ≤ 1 := by
  by_cases hx : x ∈ cylinder p <;> simp [primeIndicator, hx]

private theorem integrable_bounded {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (memLp_top_of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall (by simpa only [Real.norm_eq_abs] using hC))).integrable le_top

private theorem indicator_memLp (p : ℕ) [NeZero p] : MemLp (primeIndicator p) 2 law :=
  (memLp_top_of_bound (primeIndicator_measurable p).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (primeIndicator_bounds p x).1]
      exact (primeIndicator_bounds p x).2)).mono_exponent le_top

private theorem indicator_mean (p : ℕ) [NeZero p] :
    ∫ x, primeIndicator p x ∂law = (p : ℝ)⁻¹ := by
  change (∫ x, (cylinder p).indicator (1 : Space → ℝ) x ∂law) = _
  rw [integral_indicator_one (cylinder_measurable p), measureReal_def,
    cylinder_mass, ENNReal.toReal_inv, ENNReal.toReal_natCast]

open ProbabilityTheory in
private theorem indicator_covariance (p q : ℕ) [NeZero p] [NeZero q] (h : p.Coprime q) :
    cov[primeIndicator p, primeIndicator q; law] = 0 := by
  rw [covariance_eq_sub (indicator_memLp p) (indicator_memLp q),
    indicator_mean, indicator_mean]
  have heq : primeIndicator p * primeIndicator q = primeIndicator (p * q) := by
    funext x
    have hx : x ∈ cylinder (p * q) ↔ x ∈ cylinder p ∧ x ∈ cylinder q := by
      rw [← coprime_cylinders p q h]; rfl
    by_cases hp : x ∈ cylinder p <;> by_cases hq : x ∈ cylinder q <;>
      simp [Pi.mul_apply, primeIndicator, hp, hq, hx]
  rw [heq, indicator_mean, Nat.cast_mul, mul_inv, sub_self]

open ProbabilityTheory in
private theorem indicator_variance (p : ℕ) [NeZero p] :
    Var[primeIndicator p; law] ≤ (p : ℝ)⁻¹ := by
  rw [variance_eq_sub (indicator_memLp p), indicator_mean]
  have heq : primeIndicator p ^ 2 = primeIndicator p := by
    funext x
    by_cases hx : x ∈ cylinder p <;> simp [Pi.pow_apply, primeIndicator, hx]
  rw [heq, indicator_mean]
  nlinarith

open ProbabilityTheory in
/-- The coprime intersection formula makes the off-diagonal covariances zero. -/
private theorem count_moments {n : ℕ} (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) :
    let (i : Fin n) : NeZero (p i) := ⟨(hp i).ne_zero⟩
    let N : Space → ℝ := fun x => ∑ i, primeIndicator (p i) x
    let B : ℝ := ∑ i, (p i : ℝ)⁻¹
    (∫ x, N x ∂law) = B ∧ (∫ x, (N x - B)^2 ∂law) ≤ B := by
  dsimp only
  let (i : Fin n) : NeZero (p i) := ⟨(hp i).ne_zero⟩
  let X (i : Fin n) : Space → ℝ := primeIndicator (p i)
  have hm (i : Fin n) : Measurable (X i) := primeIndicator_measurable _
  have hmeas : Measurable (fun x => ∑ i, X i x) := Finset.measurable_sum _ (fun i _ => hm i)
  have hmean : ∫ x, ∑ i, X i x ∂law = ∑ i, (p i : ℝ)⁻¹ := by
    rw [integral_finsetSum _ (fun i _ => (indicator_memLp (p i)).integrable one_le_two)]
    exact Finset.sum_congr rfl fun i _ => indicator_mean (p i)
  refine ⟨hmean, ?_⟩
  nth_rw 1 [← hmean]
  rw [← variance_eq_integral hmeas.aemeasurable,
    variance_fun_sum (fun i => indicator_memLp (p i))]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [covariance_self (hm i).aemeasurable]
    exact indicator_variance (p i)
  · intro j _ hji
    exact indicator_covariance (p i) (p j) ((hp i).coprime_iff_not_dvd.mpr fun h =>
      hji (hinj (((Nat.dvd_prime (hp j)).mp h).resolve_left (hp i).ne_one)).symm)
  · simp

private abbrev BoundedReal (f : Space → ℝ) : Prop := ∃ C : ℝ, ∀ x, |f x| ≤ C

private theorem BoundedReal.integrable {f : Space → ℝ} (hf : BoundedReal f)
    (hm : Measurable f) (μ : Measure Space) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf
  exact integrable_bounded hm C hC

private theorem BoundedReal.sub {f g : Space → ℝ}
    (hf : BoundedReal f) (hg : BoundedReal g) : BoundedReal (fun x => f x - g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

private theorem BoundedReal.mul {f g : Space → ℝ}
    (hf : BoundedReal f) (hg : BoundedReal g) : BoundedReal (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C * D, fun x => by
    rw [abs_mul]
    exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))⟩

private theorem BoundedReal.comp {f : Space → ℝ} (hf : BoundedReal f) (T : Space → Space) :
    BoundedReal (f ∘ T) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun x => hC (T x)⟩

private theorem BoundedReal.abs {f : Space → ℝ} (hf : BoundedReal f) :
    BoundedReal (fun x => |f x|) := by simpa only [BoundedReal, abs_abs] using hf

private theorem BoundedReal.indicator {f : Space → ℝ} (hf : BoundedReal f) (S : Set Space) :
    BoundedReal (S.indicator f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max 0 C, fun x => ?_⟩
  by_cases hx : x ∈ S <;> simp [hx, (hC x).trans (le_max_right _ _)]

private theorem BoundedReal.const (c : ℝ) : BoundedReal (fun _ => c) := ⟨|c|, fun _ => le_rfl⟩

/-- Bound the error from replacing the prime count by its mean against a bounded test. -/
private theorem weighted_count_error {N H : Space → ℝ} {B C t : ℝ}
    (hN : BoundedReal N) (hNm : Measurable N) (hHm : Measurable H)
    (hH : ∀ x, |H x| ≤ C) (ht : 0 < t)
    (hvar : (∫ x, (N x - B)^2 ∂law) ≤ B) :
    |(∫ x, N x * H x ∂law) - B * ∫ x, H x ∂law| ≤ C * (t + B / t) := by
  have hHb : BoundedReal H := ⟨C, hH⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hH (0, 0))
  have hb := hN.sub (BoundedReal.const B)
  have hs : BoundedReal (fun x => (N x - B)^2) := by simpa only [pow_two] using hb.mul hb
  have hi := hs.integrable (by fun_prop) law
  rw [← integral_const_mul, ← integral_sub ((hN.mul hHb).integrable (by fun_prop) law)
    (((BoundedReal.const B).mul hHb).integrable (by fun_prop) law)]
  calc
    _ ≤ ∫ x, |N x * H x - B * H x| ∂law := abs_integral_le_integral_abs
    _ ≤ ∫ x, C * (t + t⁻¹ * (N x - B)^2) ∂law := by
      refine integral_mono
        (((hN.mul hHb).sub ((BoundedReal.const B).mul hHb)).abs.integrable (by fun_prop) law)
        (((integrable_const t).add (hi.const_mul t⁻¹)).const_mul C) ?_
      intro x
      dsimp only
      rw [← sub_mul, abs_mul]
      have hbnd : |N x - B| ≤ t + t⁻¹ * (N x - B)^2 := by
        have he : (t + t⁻¹ * (N x - B)^2) * t = t^2 + (N x - B)^2 := by
          field_simp
        apply (mul_le_mul_iff_right₀ ht).mp
        simpa only [mul_comm t] using (show |N x - B| * t ≤ (t + t⁻¹ * (N x - B)^2) * t from by
          rw [he]
          nlinarith [sq_nonneg (|N x - B| - t), sq_abs (N x - B)])
      calc
        _ ≤ |N x - B| * C := mul_le_mul_of_nonneg_left (hH x) (abs_nonneg _)
        _ = C * |N x - B| := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hbnd hC
    _ = C * (t + (∫ x, (N x - B)^2 ∂law) / t) := by
      rw [integral_const_mul, integral_add (integrable_const t) (hi.const_mul t⁻¹),
        integral_const_mul, integral_const]
      simp [div_eq_inv_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right hvar ht.le) _) hC

private theorem in_unit_window {r : ℝ} (hr : 0 < r) {x : Space}
    (hx : x ∈ window (min 1 r⁻¹)) :
    x.2 ∈ Ioo (0 : ℝ) 1 ∧ r * x.2 ∈ Ioo (0 : ℝ) 1 := by
  have h := hx.2
  change 0 < x.2 ∧ x.2 < min 1 r⁻¹ at h
  rw [lt_min_iff] at h
  refine ⟨⟨h.1, h.2.1⟩, mul_pos hr h.1, ?_⟩
  simpa only [mul_inv_cancel₀ hr.ne'] using mul_lt_mul_of_pos_left h.2.2 hr

private theorem integral_cylinder (p : ℕ) [NeZero p] (F : Space → ℝ) :
    (∫ x, primeIndicator p x * F x ∂law) = ∫ x in cylinder p, F x ∂law := by
  rw [← integral_indicator (cylinder_measurable p)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ cylinder p <;> simp [primeIndicator, hx]

private theorem pair_comparison (c d : ℕ) [NeZero c] [NeZero d]
    {f g : Space → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfB : BoundedReal f) (hgB : BoundedReal g)
    (hinv : f =ᵐ[ambientMeasure.restrict (domain c d 1)] f ∘ dilation c d)
    (a : profiniteIntValueˣ) {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (hrcd : ratio c d ≤ r)
    (hclose : ∀ x ∈ cylinder d ∩ window (min 1 r⁻¹),
      |g (dilation c d x) - g (unitDilation a r x)| ≤ ε) :
    let W := window (min 1 r⁻¹)
    let D := W.indicator (fun x => |g x - g (unitDilation a r x)|)
    let H := fun x => |f x - g x|
    (∫ x, primeIndicator d x * D x ∂law) ≤
      (∫ x, primeIndicator d x * H x ∂law) +
      (∫ x, primeIndicator c x * H x ∂law) + ε * (d : ℝ)⁻¹ := by
  dsimp only
  let W := window (min 1 r⁻¹)
  let A := cylinder d ∩ W
  let H := fun x => |f x - g x|
  let D := fun x => |g x - g (unitDilation a r x)|
  let T := dilation c d
  have hmH : Measurable H := by dsimp [H]; fun_prop
  have hmD : Measurable D := by
    have hT := unit_dilation_measurable a r
    dsimp [D]; fun_prop
  have hbH : BoundedReal H := (hfB.sub hgB).abs
  have hbD : BoundedReal D := (hgB.sub (hgB.comp _)).abs
  have hW : W ⊆ window 1 := fun x hx => ⟨mem_univ _, (in_unit_window hr hx).1⟩
  have hA : MeasurableSet A := (cylinder_measurable d).inter (window_measurable _)
  have hdom : A ⊆ domain c d 1 := by
    intro x hx
    have h := in_unit_window hr hx.2
    exact ⟨hx.1, h.1.1, h.1.2,
      (mul_le_mul_of_nonneg_right hrcd h.1.1.le).trans_lt h.2.2⟩
  have hAeq : law.restrict A = ambientMeasure.restrict A := by
    rw [show law = ambientMeasure.restrict (window 1) from rfl,
      Measure.restrict_restrict hA, inter_eq_left.mpr (fun x hx => hW hx.2)]
  have hAin : law.restrict A ≤ ambientMeasure.restrict (domain c d 1) :=
    hAeq ▸ Measure.restrict_mono hdom le_rfl
  have hrange : ambientMeasure.restrict (range c d 1) ≤ law.restrict (cylinder c) := by
    rw [show law = ambientMeasure.restrict (window 1) from rfl,
      Measure.restrict_restrict (cylinder_measurable c)]
    apply Measure.restrict_mono _ le_rfl
    intro x hx
    exact ⟨hx.1, ⟨mem_univ _, hx.2.1, hx.2.2.1⟩⟩
  have hpres : MeasurePreserving T (ambientMeasure.restrict (domain c d 1))
      (ambientMeasure.restrict (range c d 1)) := (PartialDilations.finiteDilation c d 1 one_pos).2.2
  have iH := hbH.integrable hmH law
  have iHT := (hbH.comp T).integrable (hmH.comp hpres.measurable) (law.restrict A)
  have hTbound : (∫ x in A, H (T x) ∂law) ≤ ∫ x in cylinder c, H x ∂law := by
    rw [← integral_map hpres.measurable.aemeasurable hmH.aestronglyMeasurable]
    refine integral_mono_measure ?_ (Filter.Eventually.of_forall fun x => abs_nonneg _) iH.restrict
    exact (Measure.map_mono hAin hpres.measurable).trans (hpres.map_eq.le.trans hrange)
  have hHbound : (∫ x in A, H x ∂law) ≤ ∫ x in cylinder d, H x ∂law :=
    integral_mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
      (Filter.Eventually.of_forall fun x => abs_nonneg _) iH.restrict
  have hconst : (∫ _ in A, ε ∂law) ≤ ε * (d : ℝ)⁻¹ := by
    have hle : (∫ _ in A, ε ∂law) ≤ ∫ _ in cylinder d, ε ∂law :=
      integral_mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
        (Filter.Eventually.of_forall fun _ => hε) (integrable_const ε)
    simpa [integral_const, measureReal_def, cylinder_mass, mul_comm] using hle
  rw [integral_cylinder, integral_cylinder, integral_cylinder,
    integral_indicator (window_measurable _), Measure.restrict_restrict (window_measurable _)]
  rw [inter_comm W (cylinder d)]
  change (∫ x in A, D x ∂law) ≤ _
  have hpoint : ∀ᵐ x ∂law.restrict A, D x ≤ H x + H (T x) + ε := by
    filter_upwards [ae_restrict_mem hA, ae_mono hAin hinv] with x hx he
    change f x = f (T x) at he
    calc
      _ ≤ |g x - g (T x)| + |g (T x) - g (unitDilation a r x)| := abs_sub_le _ _ _
      _ ≤ H x + H (T x) + ε := by
        refine add_le_add ?_ (hclose x hx)
        calc
          _ ≤ |g x - f x| + |f x - g (T x)| := abs_sub_le _ _ _
          _ = _ := by
            change |g x - f x| + |f x - g (T x)| = |f x - g x| + |f (T x) - g (T x)|
            rw [abs_sub_comm (g x) (f x), ← he]
  have H₁ := integral_mono_ae (hbD.integrable hmD law).restrict
    ((iH.restrict.add iHT).add (integrable_const ε)) hpoint
  change (∫ x in A, D x ∂law) ≤ ∫ x in A, H x + H (T x) + ε ∂law at H₁
  have hsplit :
      (∫ x in A, H x + H (T x) + ε ∂law) =
        (∫ x in A, H x ∂law) + (∫ x in A, H (T x) ∂law) + ∫ _ in A, ε ∂law := by
    exact (integral_add (iH.restrict.add iHT) (integrable_const ε)).trans
      (congrArg (· + ∫ _ in A, ε ∂law) (integral_add iH.restrict iHT))
  rw [hsplit] at H₁
  exact H₁.trans (add_le_add (add_le_add hHbound hTbound) hconst)

private theorem count_bounded {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)] :
    BoundedReal (fun x => ∑ i, primeIndicator (p i) x) := by
  refine ⟨n, fun x => ?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (primeIndicator_bounds (p i) x).1)]
  simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    (primeIndicator_bounds (p i) x).2)

private theorem count_integral {n : ℕ} (p : Fin n → ℕ) [∀ i, NeZero (p i)]
    {F : Space → ℝ} (hm : Measurable F) (hb : BoundedReal F) :
    (∫ x, (∑ i, primeIndicator (p i) x) * F x ∂law) =
      ∑ i, ∫ x, primeIndicator (p i) x * F x ∂law := by
  simp_rw [Finset.sum_mul]
  apply integral_finsetSum
  intro i _
  have hIb : BoundedReal (primeIndicator (p i)) := ⟨1, fun x => by
    rw [abs_of_nonneg (primeIndicator_bounds (p i) x).1]
    exact (primeIndicator_bounds (p i) x).2⟩
  have hIm := primeIndicator_measurable (p i)
  exact (hIb.mul hb).integrable (by fun_prop) law

private theorem continuous_discrepancy {f g : Space → ℝ} (hf : Measurable f)
    (hg : Continuous g) (hfB : BoundedReal f) (hgB : BoundedReal g)
    (hinv : ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
       f =ᵐ[ambientMeasure.restrict (domain c d 1)] f ∘ dilation c d)
    (a : profiniteIntValueˣ) {r : ℝ} (hr : 0 < r) :
    (∫ x in window (min 1 r⁻¹), |g x - g (unitDilation a r x)| ∂ambientMeasure) ≤
      (1 + 2 / r) * ∫ x, |f x - g x| ∂law := by
  let W := window (min 1 r⁻¹)
  let H := fun x => |f x - g x|
  let D := W.indicator (fun x => |g x - g (unitDilation a r x)|)
  have hmH : Measurable H := by
    have := hg.measurable
    dsimp [H]; fun_prop
  have hmD : Measurable D := by
    have := hg.measurable
    have := unit_dilation_measurable a r
    apply Measurable.indicator _ (window_measurable _)
    fun_prop
  obtain ⟨C, hC⟩ := (hfB.sub hgB).abs
  obtain ⟨E, hE⟩ := ((hgB.sub (hgB.comp (unitDilation a r))).abs).indicator W
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC (0, 0))
  have hE₀ : 0 ≤ E := (abs_nonneg _).trans (hE (0, 0))
  have hW : W ⊆ window 1 := fun x hx => ⟨mem_univ _, (in_unit_window hr hx).1⟩
  have hWD : ∫ x, D x ∂law = ∫ x in W, |g x - g (unitDilation a r x)| ∂ambientMeasure := by
    dsimp only [D]
    rw [integral_indicator (window_measurable _)]
    rw [show law = ambientMeasure.restrict (window 1) from rfl,
      Measure.restrict_restrict (window_measurable _), inter_eq_left.mpr hW]
  rw [← hWD]
  change (∫ x, D x ∂law) ≤ (1 + 2 / r) * ∫ x, H x ∂law
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q, hq, δ, hδ, hcontrol⟩ := finite_residue_control hg (half_pos hε)
  let := hq
  -- Approach from below so that all paired dilations are defined on their
  -- divisible classes throughout W.
  let η := min (δ / 4) (r / 8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη₁ : η ≤ δ / 4 := min_le_left _ _
  have hη₂ : η ≤ r / 8 := min_le_right _ _
  have hcenter : 0 < r - 2 * η := by linarith
  let K : ℝ := 2 / r
  let τ : ℝ := ε / (4 * (2*C + E + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ha : IsUnit (residueValue q (a : profiniteIntValue)) := (a.isUnit.map (residueValue q))
  obtain ⟨n, p, l, hp, hl, hdisj, hdata, hB⟩ :=
    PrimeRatioPairs.exists_prime_ratio_pairs (residueValue q (a : profiniteIntValue)) ha
      hcenter hη (max 1 ((1 + K) / τ^2))
  let (i : Fin n) : NeZero (p i) := ⟨(hdata i).1.ne_zero⟩
  let (i : Fin n) : NeZero (l i) := ⟨(hdata i).2.1.ne_zero⟩
  let B : ℝ := ∑ i, (p i : ℝ)⁻¹
  let L : ℝ := ∑ i, (l i : ℝ)⁻¹
  let P : Space → ℝ := fun x => ∑ i, primeIndicator (p i) x
  let Q : Space → ℝ := fun x => ∑ i, primeIndicator (l i) x
  have hBpos : 0 < B := zero_lt_one.trans_le ((le_max_left _ _).trans hB)
  have hrp (i : Fin n) : r / 2 < ratio (l i) (p i) ∧
      ratio (l i) (p i) < r ∧ |ratio (l i) (p i) - r| < δ := by
    have h := abs_lt.mp (hdata i).2.2.2.2
    change -η < ratio (l i) (p i) - (r - 2 * η) ∧
      ratio (l i) (p i) - (r - 2 * η) < η at h
    exact ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hLB : L ≤ K * B := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hpp : 0 < (p i : ℝ) := by exact_mod_cast (hdata i).1.pos
    have hll : 0 < (l i : ℝ) := by exact_mod_cast (hdata i).2.1.pos
    have h := (lt_div_iff₀ hpp).mp (hrp i).1
    calc
      (l i : ℝ)⁻¹ ≤ ((r / 2) * (p i : ℝ))⁻¹ :=
        inv_anti₀ (mul_pos (half_pos hr) hpp) h.le
      _ = K * (p i : ℝ)⁻¹ := by rw [mul_inv]; simp [K, inv_div]
  have hpair (i : Fin n) :
      (∫ x, primeIndicator (p i) x * D x ∂law) ≤
        (∫ x, primeIndicator (p i) x * H x ∂law) +
        (∫ x, primeIndicator (l i) x * H x ∂law) + (ε / 2) * (p i : ℝ)⁻¹ := by
    have hco : (l i).Coprime (p i) :=
      (hdata i).2.1.coprime_iff_not_dvd.mpr fun Hd =>
        hdisj i i (((Nat.dvd_prime (hdata i).1).mp Hd).resolve_left
          (hdata i).2.1.ne_one).symm
    apply pair_comparison (l i) (p i) hf hg.measurable hfB hgB (hinv _ _ hco)
      a hr (half_pos hε).le (hrp i).2.1.le
    intro x hx
    have hu := in_unit_window hr hx.2
    have hRpos : 0 < ratio (l i) (p i) := (half_pos hr).trans (hrp i).1
    have hu' : ratio (l i) (p i) * x.2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hRpos hu.1.1,
        (mul_le_mul_of_nonneg_right (hrp i).2.1.le hu.1.1.le).trans_lt hu.2.2⟩
    refine (hcontrol _ _ ⟨hu'.1.le, hu'.2.le⟩ ⟨hu.2.1.le, hu.2.2.le⟩
      (residue_of_dilation q (l i) (p i) a (hdata i).2.2.1 (hdata i).2.2.2.1 hx.1 r) ?_).le
    change |ratio (l i) (p i) * x.2 - r * x.2| < δ
    rw [← sub_mul, abs_mul, abs_of_nonneg hu.1.1.le]
    exact ((mul_le_mul_of_nonneg_left hu.1.2.le (abs_nonneg _)).trans_eq (mul_one _)).trans_lt
      (hrp i).2.2
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpair i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← count_integral p hmD ⟨E, hE⟩, ← count_integral p hmH ⟨C, hC⟩,
    ← count_integral l hmH ⟨C, hC⟩] at hsum
  change (∫ x, P x * D x ∂law) ≤ (∫ x, P x * H x ∂law) +
    (∫ x, Q x * H x ∂law) + ε / 2 * B at hsum
  have hPm : Measurable P := Finset.measurable_sum _ fun i _ => primeIndicator_measurable _
  have hQm : Measurable Q := Finset.measurable_sum _ fun i _ => primeIndicator_measurable _
  have hpv := (count_moments p (fun i => (hdata i).1) hp).2
  have hlv := (count_moments l (fun i => (hdata i).2.1) hl).2
  have ht : 0 < τ * B := mul_pos hτ hBpos
  have hscale : 1 + K ≤ τ^2 * B := by
    have := (div_le_iff₀ (sq_pos_of_pos hτ)).mp ((le_max_right _ _).trans hB)
    simpa only [mul_comm] using this
  have hPt : τ * B + B / (τ * B) ≤ 2 * (τ * B) := by
    have hh : B ≤ (τ * B) * (τ * B) := by
      calc
        B = 1 * B := by ring
        _ ≤ (τ^2 * B) * B := mul_le_mul_of_nonneg_right (by linarith) hBpos.le
        _ = _ := by ring
    linarith [(div_le_iff₀ ht).mpr hh]
  have hQt : τ * B + L / (τ * B) ≤ 2 * (τ * B) := by
    have hh : L ≤ (τ * B) * (τ * B) := by
      calc
        L ≤ K * B := hLB
        _ ≤ (τ^2 * B) * B := mul_le_mul_of_nonneg_right (by linarith) hBpos.le
        _ = _ := by ring
    linarith [(div_le_iff₀ ht).mpr hh]
  have eD := (weighted_count_error (count_bounded p) hPm hmD hE ht hpv).trans
    (mul_le_mul_of_nonneg_left hPt hE₀)
  have eH := (weighted_count_error (count_bounded p) hPm hmH hC ht hpv).trans
    (mul_le_mul_of_nonneg_left hPt hC₀)
  have eQ := (weighted_count_error (count_bounded l) hQm hmH hC ht hlv).trans
    (mul_le_mul_of_nonneg_left hQt hC₀)
  have Hnonneg : 0 ≤ ∫ x, H x ∂law := integral_nonneg fun x => abs_nonneg _
  have hsum' : B * (∫ x, D x ∂law) ≤
      (1 + K) * (∫ x, H x ∂law) * B + (ε / 2 + 2 * (E + 2*C) * τ) * B := by
    nlinarith [(abs_le.mp eD).1, (abs_le.mp eH).2, (abs_le.mp eQ).2,
      mul_le_mul_of_nonneg_right hLB Hnonneg]
  have hτe : 2 * (E + 2*C) * τ ≤ ε / 2 := by
    dsimp [τ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 4 * (2*C + E + 1))).mpr
    nlinarith
  apply (mul_le_mul_iff_right₀ hBpos).mp
  calc
    _ ≤ (1 + K) * (∫ x, H x ∂law) * B + (ε / 2 + 2 * (E + 2*C) * τ) * B := by
      simpa only [mul_comm B] using hsum'
    _ ≤ _ := by
      rw [mul_comm B, add_mul ((1 + K) * ∫ x, H x ∂law) ε B]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_right (show ε / 2 + 2 * (E + 2*C) * τ ≤ ε by linarith) hBpos.le) _

private theorem invariance_of_bounded {f : Space → ℝ} (hf : Measurable f)
    (hfB : BoundedReal f)
    (hinv : ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
       f =ᵐ[ambientMeasure.restrict (domain c d 1)] f ∘ dilation c d)
    (a : profiniteIntValueˣ) {r : ℝ} (hr : 0 < r) :
    f =ᵐ[ambientMeasure.restrict (window (min 1 r⁻¹))] f ∘ unitDilation a r := by
  let W := window (min 1 r⁻¹)
  let ν := ambientMeasure.restrict W
  let T := unitDilation a r
  have hmT : Measurable T := unit_dilation_measurable a r
  have hν : ν ≤ law := by
    apply Measure.restrict_mono _ le_rfl
    intro x hx
    exact ⟨mem_univ _, (in_unit_window hr hx).1⟩
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le law hν
  let D := fun x => |f x - f (T x)|
  have iD : Integrable D ν :=
    (hfB.sub (hfB.comp T)).abs.integrable (by dsimp [D]; fun_prop) ν
  have hzero : (∫ x, D x ∂ν) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add ?_) (integral_nonneg fun x => abs_nonneg _)
    intro ε hε
    let K : ℝ := 2 + 2 / r + r⁻¹
    have hK : 0 < K := by dsimp [K]; positivity
    obtain ⟨g, hg, _⟩ := (hfB.integrable hf law).exists_boundedContinuous_integral_sub_le
      (div_pos hε hK)
    let H := fun x => |f x - g x|
    let G := fun x => |g x - g (T x)|
    have hgB : BoundedReal g := ⟨‖g‖, fun x => g.norm_coe_le_norm x⟩
    have hgm : Measurable g := g.continuous.measurable
    have hmH : Measurable H := by dsimp [H]; fun_prop
    have hmG : Measurable G := by dsimp [G]; fun_prop
    have iH := (hfB.sub hgB).abs.integrable hmH law
    have iG := (hgB.sub (hgB.comp T)).abs.integrable hmG ν
    have iHT := ((hfB.sub hgB).abs.comp T).integrable (hmH.comp hmT) ν
    have hHT : (∫ x, H (T x) ∂ν) ≤ r⁻¹ * ∫ x, H x ∂law := by
      rw [← integral_map hmT.aemeasurable hmH.aestronglyMeasurable]
      change (∫ x, H x ∂Measure.map (unitDilation a r)
        (ambientMeasure.restrict (window (min 1 r⁻¹)))) ≤ _
      rw [unit_dilation_map a hr, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le)]
      have hsub : window (min r 1) ⊆ window 1 := by
        intro x hx
        exact ⟨mem_univ _, hx.2.1, hx.2.2.trans_le (min_le_right _ _)⟩
      exact mul_le_mul_of_nonneg_left
        (integral_mono_measure (Measure.restrict_mono hsub le_rfl)
          (Filter.Eventually.of_forall fun x => abs_nonneg _) iH) (inv_nonneg.mpr hr.le)
    have hH : (∫ x, H x ∂ν) ≤ ∫ x, H x ∂law :=
      integral_mono_measure hν (Filter.Eventually.of_forall fun x => abs_nonneg _) iH
    have hG := continuous_discrepancy hf g.continuous hfB hgB hinv a hr
    change (∫ x, G x ∂ν) ≤ (1 + 2 / r) * ∫ x, H x ∂law at hG
    have htriangle : ∀ x, D x ≤ H x + G x + H (T x) := by
      intro x
      dsimp [D,H,G]
      rw [abs_sub_comm (f (T x)) (g (T x))]
      linarith [abs_sub_le (f x) (g (T x)) (f (T x)), abs_sub_le (f x) (g x) (g (T x))]
    have hHν := iH.mono_measure hν
    have hs : (∫ x, D x ∂ν) ≤ (∫ x, H x ∂ν) + (∫ x, G x ∂ν) + ∫ x, H (T x) ∂ν := by
      exact (integral_mono iD ((hHν.add iG).add iHT) htriangle).trans
        ((integral_add (hHν.add iG) iHT).trans (congrArg (· + _) (integral_add hHν iG))).le
    have hg' : ∫ x, H x ∂law ≤ ε / K := by simpa [H, Real.norm_eq_abs] using hg
    calc
      _ ≤ K * ∫ x, H x ∂law := by dsimp [K]; linarith
      _ ≤ ε := by simpa [mul_div_cancel₀ _ hK.ne'] using
        mul_le_mul_of_nonneg_left hg' hK.le
      _ = 0 + ε := (zero_add _).symm
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) iD).mp hzero
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

theorem realUnitInvariance : realUnitInvarianceStatement := by
  intro f hf hb hinv a r hr
  obtain ⟨M, hM⟩ := hb
  let F := (window 1).indicator f
  have hmF : Measurable F := hf.indicator (window_measurable _)
  have hBF : BoundedReal F := by
    refine ⟨max 0 M, fun x => ?_⟩
    by_cases hx : x ∈ window 1
    · dsimp only [F]
      rw [indicator_of_mem hx, ← Real.norm_eq_abs]
      exact (hM x hx.2).trans (le_max_right _ _)
    · simp [F, hx]
  have hF (c d : ℕ) [NeZero c] [NeZero d] (hcd : c.Coprime d) :
      F =ᵐ[ambientMeasure.restrict (domain c d 1)] F ∘ dilation c d := by
    have hm : MeasurableSet (domain c d 1) :=
      (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber d 0).1.measurableSet.prod
        (measurableSet_Ioi.inter (measurableSet_Iio.inter
          (measurableSet_lt ((measurable_const_mul (ratio c d))) measurable_const)))
    have hmaps := (PartialDilations.finiteDilation c d 1 one_pos).1.mapsTo
    filter_upwards [hinv c d hcd, ae_restrict_mem hm] with x he hx
    have hy := hmaps hx
    have hx' : x ∈ window 1 := ⟨mem_univ _, hx.2.1, hx.2.2.1⟩
    have hy' : dilation c d x ∈ window 1 := ⟨mem_univ _, hy.2.1, hy.2.2.1⟩
    simpa only [F, Function.comp_apply, indicator_of_mem hx', indicator_of_mem hy'] using he
  filter_upwards [invariance_of_bounded hmF hBF hF a hr,
    ae_restrict_mem (μ := ambientMeasure) (window_measurable (min 1 r⁻¹))] with x h hx
  have hu := in_unit_window hr hx
  have hx' : x ∈ window 1 := ⟨mem_univ _, hu.1⟩
  have hy' : unitDilation a r x ∈ window 1 := ⟨mem_univ _, hu.2⟩
  simpa only [F, Function.comp_apply, indicator_of_mem hx', indicator_of_mem hy'] using h

end
end ArithmeticShiftLaws
