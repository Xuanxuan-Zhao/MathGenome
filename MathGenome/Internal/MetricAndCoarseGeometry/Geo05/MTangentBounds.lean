import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MRadon
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTangentBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped ENNReal

namespace Geo05

variable {X : Type*} [MeasurableSpace X]

@[inherit_doc Specs.Geo05.clampedEntropyTest]
noncomputable def clampedEntropyTest (μ m : Measure X) (A : Set X) (ε R : ℝ) (x : X) : ℝ :=
  Specs.Geo05.clampedEntropyTest μ m A ε R x

theorem isEntropyTest_clampedEntropyTest (μ m : Measure X) (A : Set X)
    (hA : MeasurableSet A) (ε R : ℝ) (hε : 0 < ε) (hεR : ε ≤ R) :
    IsEntropyTest (clampedEntropyTest μ m A ε R) := by
  classical
  refine ⟨?_, ε, R, hε, hεR, fun x ↦ ?_⟩
  · exact Measurable.piecewise hA measurable_const
      (measurable_const.min ((entropyDensity_measurable μ m).max measurable_const))
  · by_cases hx : x ∈ A
    · simpa [clampedEntropyTest, Specs.Geo05.clampedEntropyTest, hx] using hεR
    · simp [clampedEntropyTest, Specs.Geo05.clampedEntropyTest, hx, le_min hεR (le_max_right _ _)]

private theorem measurable_real_rpow (q : ℝ) : Measurable (fun t : ℝ ↦ t ^ q) := by
  refine ContinuousOn.measurable_of_countable_compl (s := ({0} : Set ℝ)ᶜ) ?_ (by simp)
  intro t ht
  exact (Real.continuousAt_rpow_const t q (Or.inl ht)).continuousWithinAt

-- Normalize the tangent point to one and apply Bernoulli's inequality.
private theorem rpow_le_tangent {p s t : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hs : 0 ≤ s) (ht : 0 < t) :
    s ^ p ≤ p * (s * t ^ (p - 1)) + (1 - p) * t ^ p := by
  have hratio : 0 ≤ s / t := div_nonneg hs ht.le
  have h := rpow_one_add_le_one_add_mul_self
    (s := s / t - 1) (by linarith) hp.le hp₁.le
  rw [show 1 + (s / t - 1) = s / t by ring, Real.div_rpow hs ht.le] at h
  have h' := (div_le_iff₀ (Real.rpow_pos_of_pos ht p)).mp h
  rw [Real.rpow_sub_one ht.ne']
  calc
    s ^ p ≤ (1 + p * (s / t - 1)) * t ^ p := h'
    _ = _ := by ring

private theorem clamped_tangent_error_le {p s ε R : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hs : 0 ≤ s) (hε : 0 < ε) (hεR : ε ≤ R) :
    let t := min R (max s ε)
    p * (s * t ^ (p - 1)) + (1 - p) * t ^ p - s ^ p ≤ ε ^ p + R ^ (p - 1) * s := by
  dsimp
  have hR := hε.trans_le hεR
  have tangent_at_self (a : ℝ) (ha : 0 < a) : a * a ^ (p - 1) = a ^ p := by
    rw [Real.rpow_sub_one ha.ne', mul_comm, div_mul_cancel₀ _ ha.ne']
  have hεp : 0 ≤ ε ^ p := Real.rpow_nonneg hε.le _
  have hRp : 0 ≤ R ^ (p - 1) := Real.rpow_nonneg hR.le _
  have htail := mul_nonneg hRp hs
  rcases le_total s ε with hsε | hεs
  · rw [max_eq_right hsε, min_eq_right hεR]
    have hmul := mul_le_mul_of_nonneg_right hsε (Real.rpow_nonneg hε.le (p - 1))
    rw [tangent_at_self ε hε] at hmul
    have hweighted := mul_le_mul_of_nonneg_left hmul hp.le
    have hsp := Real.rpow_nonneg hs p
    linarith
  · rw [max_eq_left hεs]
    rcases le_total s R with hsR | hRs
    · rw [min_eq_right hsR, tangent_at_self s (hε.trans_le hεs)]
      linarith
    · rw [min_eq_left hRs]
      have hmul := mul_le_mul_of_nonneg_right hRs hRp
      rw [tangent_at_self R hR] at hmul
      have hweighted := mul_le_mul_of_nonneg_left hmul (sub_nonneg.mpr hp₁.le)
      have hsp := Real.rpow_nonneg hs p
      linarith

variable (μ m : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure m]

-- The difference is the integrated tangent error plus the singular contribution.
private theorem powerEntropyTest_sub_eq (p : ℝ) (hp : 0 < p) (hp₁ : p < 1)
    (h : X → ℝ) (hh : IsEntropyTest h) :
    powerEntropyTest p h μ m - powerEntropy p μ m =
      (∫ x, p * (entropyDensity μ m x * h x ^ (p - 1)) +
          (1 - p) * h x ^ p - entropyDensity μ m x ^ p ∂m) +
        p * (∫ x, h x ^ (p - 1) ∂entropySingularPart μ m) ∧
    Integrable (fun x ↦ p * (entropyDensity μ m x * h x ^ (p - 1)) +
      (1 - p) * h x ^ p - entropyDensity μ m x ^ p) m := by
  rcases hh with ⟨hh, ε, R, hε, _, hb⟩
  have hpos (x : X) := hε.trans_le (hb x).1
  have hmeas (q : ℝ) : Measurable (fun x ↦ h x ^ q) := (measurable_real_rpow q).comp hh
  have hlo : ∀ x, ‖h x ^ (p - 1)‖ ≤ ε ^ (p - 1) := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hpos x).le _)]
    exact Real.rpow_le_rpow_of_nonpos hε (hb x).1 (sub_nonpos.mpr hp₁.le)
  have hneg : Integrable (fun x ↦ h x ^ (p - 1)) μ :=
    (integrable_const (ε ^ (p - 1))).mono' (hmeas _).aestronglyMeasurable
      (Filter.Eventually.of_forall hlo)
  have hpow : Integrable (fun x ↦ h x ^ p) m := by
    apply (integrable_const (R ^ p)).mono' (hmeas _).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hpos x).le _)]
      exact Real.rpow_le_rpow (hpos x).le (hb x).2 hp.le
  have hweighted : Integrable (fun x ↦ entropyDensity μ m x * h x ^ (p - 1)) m :=
    (integrable_entropyDensity μ m).mul_bdd (hmeas _).aestronglyMeasurable
      (Filter.Eventually.of_forall hlo)
  have hρp := integrable_entropyDensity_rpow μ m p hp hp₁
  have hsum := (hweighted.const_mul p).add (hpow.const_mul (1 - p))
  refine ⟨?_, hsum.sub hρp⟩
  let ac := m.withDensity (fun x ↦ ENNReal.ofReal (entropyDensity μ m x))
  have hdecomp : μ = ac + entropySingularPart μ m := entropyDensity_decomposition μ m
  have hsplit : (∫ x, h x ^ (p - 1) ∂μ) =
      (∫ x, h x ^ (p - 1) ∂ac) + (∫ x, h x ^ (p - 1) ∂entropySingularPart μ m) := by
    have hac : ac ≤ μ := hdecomp.ge.trans' (Measure.le_add_right le_rfl)
    have hs : entropySingularPart μ m ≤ μ :=
      hdecomp.ge.trans' (Measure.le_add_left le_rfl)
    calc
      _ = ∫ x, h x ^ (p - 1) ∂(ac + entropySingularPart μ m) :=
        congrArg (fun ν ↦ ∫ x, h x ^ (p - 1) ∂ν) hdecomp
      _ = _ := integral_add_measure (hneg.mono_measure hac) (hneg.mono_measure hs)
  have hsubst : (∫ x, h x ^ (p - 1) ∂ac) = ∫ x, entropyDensity μ m x * h x ^ (p - 1) ∂m := by
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (entropyDensity_nonneg μ m _)] using
      (integral_withDensity_eq_integral_toReal_smul (μ := m)
        (entropyDensity_measurable μ m).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun x ↦ h x ^ (p - 1)))
  change p * (∫ x, h x ^ (p - 1) ∂μ) + (1 - p) * (∫ x, h x ^ p ∂m) -
      (∫ x, entropyDensity μ m x ^ p ∂m) = _
  have hsub := integral_sub hsum hρp
  simp only [Pi.add_apply] at hsub
  rw [hsplit, hsubst, hsub,
    integral_add (hweighted.const_mul p) (hpow.const_mul (1 - p)), integral_const_mul,
    integral_const_mul]
  ring

theorem powerEntropy_le_test (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) (h : X → ℝ)
    (hh : IsEntropyTest h) : powerEntropy p μ m ≤ powerEntropyTest p h μ m := by
  have hd := (powerEntropyTest_sub_eq μ m p hp hp₁ h hh).1
  obtain ⟨_, ε, _, hε, _, hb⟩ := hh
  have hnonneg : 0 ≤ ∫ x, p * (entropyDensity μ m x * h x ^ (p - 1)) +
      (1 - p) * h x ^ p - entropyDensity μ m x ^ p ∂m :=
    integral_nonneg fun x ↦ sub_nonneg.mpr
      (rpow_le_tangent hp hp₁ (entropyDensity_nonneg μ m x) (hε.trans_le (hb x).1))
  have hsnonneg : 0 ≤ p * (∫ x, h x ^ (p - 1) ∂entropySingularPart μ m) :=
    mul_nonneg hp.le (integral_nonneg fun x ↦ Real.rpow_nonneg (hε.le.trans (hb x).1) _)
  exact sub_nonneg.mp (hd.symm ▸ add_nonneg hnonneg hsnonneg)

theorem clampedEntropyTest_error (p : ℝ) (hp : 0 < p) (hp₁ : p < 1)
    (A : Set X) (hA : MeasurableSet A) (hmA : m A = 0)
    (hsA : entropySingularPart μ m Aᶜ = 0) (ε R : ℝ) (hε : 0 < ε) (hεR : ε ≤ R) :
    let error := powerEntropyTest p (clampedEntropyTest μ m A ε R) μ m - powerEntropy p μ m
    0 ≤ error ∧
      error ≤ ε ^ p + R ^ (p - 1) * (∫ x, entropyDensity μ m x ∂m) +
        p * R ^ (p - 1) * ((entropySingularPart μ m) Set.univ).toReal := by
  let h := clampedEntropyTest μ m A ε R
  have ht : IsEntropyTest h := isEntropyTest_clampedEntropyTest μ m A hA ε R hε hεR
  refine ⟨sub_nonneg.mpr (powerEntropy_le_test μ m p hp hp₁ h ht), ?_⟩
  obtain ⟨hd, hi⟩ := powerEntropyTest_sub_eq μ m p hp hp₁ h ht
  have hac : ∀ᵐ x ∂m, x ∉ A := by simpa [ae_iff] using hmA
  have hsing : ∀ᵐ x ∂entropySingularPart μ m, x ∈ A := by
    simpa only [ae_iff, Set.compl_def] using hsA
  have hbound : (∫ x, p * (entropyDensity μ m x * h x ^ (p - 1)) +
      (1 - p) * h x ^ p - entropyDensity μ m x ^ p ∂m) ≤
      ε ^ p + R ^ (p - 1) * (∫ x, entropyDensity μ m x ∂m) := by
    calc
      _ ≤ ∫ x, ε ^ p + R ^ (p - 1) * entropyDensity μ m x ∂m := by
        refine integral_mono_ae hi ((integrable_const _).add
          ((integrable_entropyDensity μ m).const_mul _)) ?_
        filter_upwards [hac] with x hx
        have hhx : h x = min R (max (entropyDensity μ m x) ε) := by
          simp [h, clampedEntropyTest, Specs.Geo05.clampedEntropyTest, entropyDensity, hx]
        rw [hhx]
        exact clamped_tangent_error_le hp hp₁ (entropyDensity_nonneg μ m x) hε hεR
      _ = _ := by
        rw [integral_add (integrable_const _) ((integrable_entropyDensity μ m).const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
  have hsingIntegral : (∫ x, h x ^ (p - 1) ∂entropySingularPart μ m) =
      ((entropySingularPart μ m) Set.univ).toReal * R ^ (p - 1) := by
    calc
      _ = ∫ _ : X, R ^ (p - 1) ∂entropySingularPart μ m := by
        apply integral_congr_ae
        filter_upwards [hsing] with x hx
        simp [h, clampedEntropyTest, Specs.Geo05.clampedEntropyTest, hx]
      _ = _ := by rw [integral_const, measureReal_def, smul_eq_mul]
  change powerEntropyTest p h μ m - powerEntropy p μ m ≤ _
  rw [hd, hsingIntegral]
  calc
    _ ≤ (ε ^ p + R ^ (p - 1) * (∫ x, entropyDensity μ m x ∂m)) +
        p * (((entropySingularPart μ m) Set.univ).toReal * R ^ (p - 1)) :=
      add_le_add hbound le_rfl
    _ = _ := by ring

end Geo05
