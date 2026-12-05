import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.CubeBMO
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.PoissonSquareEnergy
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.PoissonFromBMO
import Batteries.Tactic.OpenPrivate

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace FourierAN06.Hardy

open AN06.Fourier (Euclidean)
open AN06.Geometry (Cube cubeSet cubeDilate isCompact_cubeSet measurableSet_cubeSet)
open FourierAN06.Testing
open Specs.AN06.Convolution (convolution)

open private volumeReal_cube volumeReal_cube_pos cube_volume_ne_zero cube_volume_ne_top
  cubeMean_eq_setAverage from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.CubeBMO
open private weight_eq weight_integrable convolution_fixed
  lp_weighted from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.PoissonSquareEnergy

variable {d : ℕ}

private def dyadicDilate (Q : Cube d) (n : ℕ) : Cube d :=
  cubeDilate ((2 : ℝ)^n) (by positivity) Q

@[simp] private lemma dyadicDilate_zero (Q : Cube d) : dyadicDilate Q 0 = Q := by
  rcases Q with ⟨c, ℓ⟩
  simp [dyadicDilate, cubeDilate]

private lemma dyadicDilate_mono (Q : Cube d) : Monotone (fun n => cubeSet (dyadicDilate Q n)) := by
  intro m n hmn x hx i
  exact (hx i).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmn) Q.2.property.le)
    (by norm_num))

private lemma dyadicDilate_length_succ (Q : Cube d) (n : ℕ) :
    ((dyadicDilate Q (n+1)).2 : ℝ) = 2 * ((dyadicDilate Q n).2 : ℝ) := by
  dsimp [dyadicDilate, cubeDilate]
  rw [pow_succ']
  ring

private lemma dyadicDilate_volume_succ (Q : Cube d) (n : ℕ) :
    volume.real (cubeSet (dyadicDilate Q (n+1))) =
      (2 : ℝ)^d * volume.real (cubeSet (dyadicDilate Q n)) := by
  rw [volumeReal_cube, volumeReal_cube, dyadicDilate_length_succ, mul_pow]

private lemma iUnion_cubeShells (Q : Cube d) :
    (⋃ n : ℕ, cubeSet (dyadicDilate Q (n+1)) \ cubeSet (dyadicDilate Q n)) = (cubeSet Q)ᶜ := by
  classical
  ext x
  constructor
  · rintro hx
    obtain ⟨n, hnx⟩ := mem_iUnion.mp hx
    exact fun h => hnx.2 (dyadicDilate_mono Q (Nat.zero_le n) (by simpa using h))
  · intro hx
    have hlarge : ∃ n : ℕ, x ∈ cubeSet (dyadicDilate Q n) := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * ‖x - Q.1‖ / Q.2) (by norm_num : (1 : ℝ) < 2)
      refine ⟨n, fun i => ?_⟩
      have hcoord : |x i - Q.1 i| ≤ ‖x - Q.1‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - Q.1) i
      exact hcoord.trans (by
        change ‖x - Q.1‖ ≤ 2^n * (Q.2 : ℝ) / 2
        have hh := (div_lt_iff₀ Q.2.property).mp hn
        linarith)
    have hfind := Nat.find_spec hlarge
    cases he : Nat.find hlarge with
    | zero =>
        rw [he, dyadicDilate_zero] at hfind
        exact (hx hfind).elim
    | succ n =>
        refine mem_iUnion.mpr ⟨n, he ▸ hfind, ?_⟩
        exact Nat.find_min hlarge (by omega)

private lemma integral_oscillation_le {b : Euclidean d → ℂ}
    (hb : LocallyIntegrable b volume) (hB : cubeBMOENorm b < ∞) (Q : Cube d) :
    (∫ y in cubeSet Q, ‖b y - cubeMean b Q‖) ≤
      volume.real (cubeSet Q) * (cubeBMOENorm b).toReal := by
  have h := cubeMeanOscillation_le_cubeBMOENorm b Q
  rw [cubeMeanOscillationFormula b hb Q] at h
  have hv := volumeReal_cube_pos Q
  rw [← ENNReal.ofReal_toReal hB.ne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
  rwa [← div_eq_inv_mul, div_le_iff₀ hv, mul_comm] at h

private lemma norm_mean_sub_le {b : Euclidean d → ℂ} (hb : LocallyIntegrable b volume)
    {Q R : Cube d} (hQR : cubeSet Q ⊆ cubeSet R) :
    ‖cubeMean b Q - cubeMean b R‖ ≤ (volume.real (cubeSet Q))⁻¹ *
      ∫ y in cubeSet R, ‖b y - cubeMean b R‖ := by
  let c := cubeMean b R
  let : IsFiniteMeasure (volume.restrict (cubeSet Q)) :=
    ⟨by simpa using (cube_volume_ne_top Q).lt_top⟩
  have hbQ := hb.integrableOn_isCompact (isCompact_cubeSet Q)
  have hmean : (⨍ y in cubeSet Q, b y - c) = cubeMean b Q - c := by
    rw [setAverage_fun_sub hbQ (integrable_const _),
      setAverage_const (cube_volume_ne_zero Q) (cube_volume_ne_top Q), cubeMean_eq_setAverage]
  rw [← hmean, setAverage_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set
      ((hb.sub (locallyIntegrable_const c)).integrableOn_isCompact (isCompact_cubeSet R)).norm
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hQR))

private lemma norm_mean_sub_dilate_le {b : Euclidean d → ℂ} (hb : LocallyIntegrable b volume)
    (hB : cubeBMOENorm b < ∞) (Q : Cube d) (n : ℕ) :
    ‖cubeMean b (dyadicDilate Q n) - cubeMean b Q‖ ≤
      (n : ℝ) * 2^d * (cubeBMOENorm b).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := norm_mean_sub_le hb (dyadicDilate_mono Q (Nat.le_succ n))
    rw [norm_sub_rev] at hs
    have hV := volumeReal_cube_pos (dyadicDilate Q n)
    have hs' := hs.trans (mul_le_mul_of_nonneg_left
      (integral_oscillation_le hb hB (dyadicDilate Q (n+1))) (inv_nonneg.mpr hV.le))
    rw [dyadicDilate_volume_succ] at hs'
    have hh : (volume.real (cubeSet (dyadicDilate Q n)))⁻¹ *
        (2^d * volume.real (cubeSet (dyadicDilate Q n)) * (cubeBMOENorm b).toReal) =
          2^d * (cubeBMOENorm b).toReal := by
      field_simp
    rw [hh] at hs'
    calc
      _ ≤ ‖cubeMean b (dyadicDilate Q (n+1)) - cubeMean b (dyadicDilate Q n)‖ +
          ‖cubeMean b (dyadicDilate Q n) - cubeMean b Q‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ 2^d * (cubeBMOENorm b).toReal + (n : ℝ) * 2^d * (cubeBMOENorm b).toReal :=
        add_le_add hs' ih
      _ = _ := by push_cast; ring

private lemma integral_oscillation_dilate_le {b : Euclidean d → ℂ}
    (hb : LocallyIntegrable b volume) (hB : cubeBMOENorm b < ∞) (Q : Cube d) (n : ℕ) :
    (∫ y in cubeSet (dyadicDilate Q n), ‖b y - cubeMean b Q‖) ≤
      volume.real (cubeSet (dyadicDilate Q n)) *
        ((1 + (n : ℝ) * 2^d) * (cubeBMOENorm b).toReal) := by
  let R := dyadicDilate Q n
  have hi (z : ℂ) : IntegrableOn (fun y => ‖b y - z‖) (cubeSet R) volume :=
    ((hb.sub (locallyIntegrable_const z)).integrableOn_isCompact (isCompact_cubeSet R)).norm
  let : IsFiniteMeasure (volume.restrict (cubeSet R)) :=
    ⟨by simpa using (cube_volume_ne_top R).lt_top⟩
  have h := integral_mono (hi (cubeMean b Q))
      ((hi (cubeMean b R)).add (integrable_const ‖cubeMean b R - cubeMean b Q‖))
      (fun y => norm_sub_le_norm_sub_add_norm_sub (b y) (cubeMean b R) (cubeMean b Q))
  simp only [Pi.add_apply] at h
  rw [integral_add (hi (cubeMean b R)) (integrable_const _), integral_const] at h
  simp only [smul_eq_mul, MeasurableSet.univ, Measure.real,
    Measure.restrict_apply, univ_inter] at h
  refine h.trans ?_
  calc
    _ ≤ volume.real (cubeSet R) * (cubeBMOENorm b).toReal +
        volume.real (cubeSet R) * ((n : ℝ) * 2^d * (cubeBMOENorm b).toReal) :=
      add_le_add (integral_oscillation_le hb hB R)
        (mul_le_mul_of_nonneg_left (norm_mean_sub_dilate_le hb hB Q n) measureReal_nonneg)
    _ = _ := by ring

private def shellProfile (d n : ℕ) : ℝ :=
  (1 + ((n : ℝ) + 1) * 2^d) * (1/2)^n

private lemma shellProfile_nonneg (d n : ℕ) : 0 ≤ shellProfile d n := by
  unfold shellProfile
  positivity

private lemma shellProfile_summable (d : ℕ) : Summable (shellProfile d) := by
  have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) < 1)
  have hn : Summable (fun n : ℕ => (n : ℝ) * (1/2)^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (by norm_num : ‖(1/2 : ℝ)‖ < 1)
  convert (hg.mul_left (1 + (2 : ℝ)^d)).add (hn.mul_left ((2 : ℝ)^d)) using 1
  ext n
  simp only [shellProfile]
  ring

private def shellConstant (d : ℕ) : ℝ :=
  (4 : ℝ)^(d+1) * 2^d * ∑' n, shellProfile d n

private lemma shellConstant_nonneg (d : ℕ) : 0 ≤ shellConstant d :=
  mul_nonneg (by positivity) (tsum_nonneg (shellProfile_nonneg d))

/-- Sum the weighted oscillation over concentric shells outside the reference cube. -/
private lemma lintegral_decay_le {b : Euclidean d → ℂ}
    (hb : LocallyIntegrable b volume) (hB : cubeBMOENorm b < ∞)
    (Q : Cube d) {w : Euclidean d → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ n : ℕ, ∀ y ∉ cubeSet (dyadicDilate Q n),
      w y ≤ a / (((dyadicDilate Q n).2 : ℝ) / 4)^(d+1)) :
    (∫⁻ y in (cubeSet Q)ᶜ, ENNReal.ofReal (w y * ‖b y - cubeMean b Q‖)) ≤
      ENNReal.ofReal (shellConstant d * a / Q.2 * (cubeBMOENorm b).toReal) := by
  let S := fun n => cubeSet (dyadicDilate Q (n+1)) \ cubeSet (dyadicDilate Q n)
  let A := (4 : ℝ)^(d+1) * 2^d * a / Q.2 * (cubeBMOENorm b).toReal
  have hA : 0 ≤ A := by
    have := Q.2.property
    dsimp [A]
    positivity
  rw [← iUnion_cubeShells Q]
  refine (lintegral_iUnion_le S _).trans ?_
  have hlim : ∀ n, (∫⁻ y in S n, ENNReal.ofReal (w y * ‖b y - cubeMean b Q‖)) ≤
      ENNReal.ofReal (A * shellProfile d n) := by
    intro n
    let R := dyadicDilate Q (n+1)
    let r : ℝ := (dyadicDilate Q n).2
    let K := a / (r / 4)^(d+1)
    have hr : 0 < r := (dyadicDilate Q n).2.property
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hi : IntegrableOn (fun y => ‖b y - cubeMean b Q‖) (cubeSet R) volume :=
      ((hb.sub (locallyIntegrable_const _)).integrableOn_isCompact (isCompact_cubeSet R)).norm
    calc
      _ ≤ ∫⁻ y in S n, ENNReal.ofReal (K * ‖b y - cubeMean b Q‖) := by
        apply setLIntegral_mono' ((measurableSet_cubeSet _).diff (measurableSet_cubeSet _))
        intro y hy
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hw n y hy.2) (norm_nonneg _))
      _ ≤ ∫⁻ y in cubeSet R, ENNReal.ofReal (K * ‖b y - cubeMean b Q‖) :=
        lintegral_mono_set (fun _ hy => hy.1)
      _ = ENNReal.ofReal (K * ∫ y in cubeSet R, ‖b y - cubeMean b Q‖) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul K)
          (Eventually.of_forall fun y => mul_nonneg hK (norm_nonneg _)), integral_const_mul]
      _ ≤ ENNReal.ofReal (K * (volume.real (cubeSet R) *
          ((1 + ((n+1 : ℕ) : ℝ) * 2^d) * (cubeBMOENorm b).toReal))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (integral_oscillation_dilate_le hb hB Q (n+1)) hK)
      _ = _ := by
        congr 1
        dsimp only [R, K, A, shellProfile]
        rw [volumeReal_cube, dyadicDilate_length_succ]
        change a / (r / 4)^(d+1) * ((2*r)^d * _) = _
        rw [mul_pow, div_pow, pow_succ r]
        have hr' : r = (2 : ℝ)^n * Q.2 := rfl
        rw [one_div, inv_pow]
        have hpow : (4 : ℝ)^(d+1) ≠ 0 := by positivity
        have htwo : (2 : ℝ)^n ≠ 0 := by positivity
        field_simp [hr.ne', Q.2.property.ne', hpow, htwo]
        push_cast
        rw [hr']
        ring
  refine (ENNReal.tsum_le_tsum hlim).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hA (shellProfile_nonneg d n))
    ((shellProfile_summable d).mul_left A), tsum_mul_left]
  congr 1
  dsimp [A, shellConstant]
  ring

private lemma norm_sub_ge_dilate {Q : Cube d} {n : ℕ} {x y : Euclidean d}
    (hx : ∀ i, |x i - Q.1 i| ≤ (Q.2 : ℝ) / 4)
    (hy : y ∉ cubeSet (dyadicDilate Q n)) :
    ((dyadicDilate Q n).2 : ℝ) / 4 ≤ ‖x - y‖ := by
  change ¬ ∀ i : Fin d, |y i - Q.1 i| ≤ ((dyadicDilate Q n).2 : ℝ) / 2 at hy
  push Not at hy
  obtain ⟨i, hi⟩ := hy
  have hcoord : |x i - y i| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  have hlen : (Q.2 : ℝ) ≤ ((dyadicDilate Q n).2 : ℝ) := by
    change (Q.2 : ℝ) ≤ 2^n * _
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) Q.2.property.le
  have htri := abs_sub_le (y i) (x i) (Q.1 i)
  rw [abs_sub_comm (y i) (x i)] at htri
  linarith [hx i]

private lemma weight_nonneg (y : Euclidean d) : 0 ≤ poissonWeight y := by
  rw [weight_eq]
  positivity

private lemma weight_le_one (y : Euclidean d) : poissonWeight y ≤ 1 := by
  rw [weight_eq, inv_le_one₀ (by positivity)]
  exact one_le_pow₀ (by linarith [norm_nonneg y])

/-- Finite cube mean oscillation gives the absolute integrability required by the Poisson kernel. -/
theorem bmoPoissonWeightedIntegrable :
    Specs.FourierAN06.Hardy.bmoPoissonWeightedIntegrableStatement := by
  intro d hd b hb hB
  let Q : Cube d := (0, ⟨2, by norm_num⟩)
  let c := cubeMean b Q
  let g : Euclidean d → ℝ := fun y => poissonWeight y * ‖b y - c‖
  have hgm : AEStronglyMeasurable g volume :=
    (weight_integrable d).aestronglyMeasurable.mul
      (hb.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
  have hg₀ : ∀ y, 0 ≤ g y := fun y => mul_nonneg (weight_nonneg y) (norm_nonneg _)
  have hgNear : IntegrableOn g (cubeSet Q) volume := by
    refine ((hb.sub (locallyIntegrable_const c)).integrableOn_isCompact (isCompact_cubeSet Q)).norm.mono'
      (hgm.mono_measure Measure.restrict_le_self) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hg₀ y)]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one y)
  have hgFar : IntegrableOn g (cubeSet Q)ᶜ volume := by
    refine ⟨hgm.mono_measure Measure.restrict_le_self, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg₀)]
    have h := lintegral_decay_le hb hB Q (w := poissonWeight) (a := 1) zero_le_one
    refine (h (fun n y hy => ?_)).trans_lt ENNReal.ofReal_lt_top
    have hdist := norm_sub_ge_dilate (x := 0) (Q := Q) (fun i => by norm_num [Q]) hy
    rw [zero_sub, norm_neg] at hdist
    rw [weight_eq, one_div]
    have hn := (dyadicDilate Q n).2.property
    apply inv_anti₀ (pow_pos (div_pos hn (by norm_num)) _)
    exact pow_le_pow_left₀ (div_nonneg hn.le (by norm_num)) (by linarith) _
  have hg : Integrable g volume := by
    rw [← integrableOn_univ, ← union_compl_self (cubeSet Q), integrableOn_union]
    exact ⟨hgNear, hgFar⟩
  refine ⟨hb, (hg.add ((weight_integrable d).const_mul ‖c‖)).mono' ?_ ?_⟩
  · exact hb.aestronglyMeasurable.norm.mul (weight_integrable d).aestronglyMeasurable
  · filter_upwards [] with y
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (weight_nonneg y))]
    calc
      ‖b y‖ * poissonWeight y ≤ (‖b y - c‖ + ‖c‖) * poissonWeight y :=
        mul_le_mul_of_nonneg_right (norm_le_norm_sub_add (b y) c) (weight_nonneg y)
      _ = _ := by dsimp [g]; ring

open private hasFDerivAt_radialPower radialPower kernelConstant heightDerivative_eq
  lintegral_norm_sq_eq from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.PoissonSquareEnergy
open private coordinate_norm from MathGenome.Internal.LinearPDE.P201.Elliptic.HalfSpaceLift

private def nearPart (b : Euclidean d → ℂ) (Q : Cube d) : Euclidean d → ℂ :=
  (cubeSet Q).indicator (fun y => b y - cubeMean b Q)

private lemma nearPart_memLp {b : Euclidean d → ℂ}
    (hb : LocallyIntegrable b volume) (Q : Cube d)
    (hi : IntegrableOn (fun y => ‖b y - cubeMean b Q‖^2) (cubeSet Q) volume) :
    MemLp (nearPart b Q) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    ((hb.aestronglyMeasurable.sub aestronglyMeasurable_const).indicator (measurableSet_cubeSet Q))).2
  have he : (fun y => ‖nearPart b Q y‖^2) =
      (cubeSet Q).indicator (fun y => ‖b y - cubeMean b Q‖^2) := by
    ext y
    by_cases hy : y ∈ cubeSet Q <;> simp [nearPart, hy]
  change Integrable (fun y => ‖nearPart b Q y‖^2) volume
  rw [he, integrable_indicator_iff (measurableSet_cubeSet Q)]
  exact hi

private lemma nearPart_eLpNorm_sq {b : Euclidean d → ℂ} {Q : Cube d}
    (hv : MemLp (nearPart b Q) 2 volume)
    (hi : IntegrableOn (fun y => ‖b y - cubeMean b Q‖^2) (cubeSet Q) volume) :
    (eLpNorm (nearPart b Q) 2 volume)^2 =
      ENNReal.ofReal (∫ y in cubeSet Q, ‖b y - cubeMean b Q‖^2) := by
  rw [← lintegral_norm_sq_eq hv]
  have he : (fun y => ENNReal.ofReal (‖nearPart b Q y‖^2)) =
      (cubeSet Q).indicator (fun y => ENNReal.ofReal (‖b y - cubeMean b Q‖^2)) := by
    ext y
    by_cases hy : y ∈ cubeSet Q <;> simp [nearPart, hy]
  rw [he, lintegral_indicator (measurableSet_cubeSet Q)]
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)).symm

private lemma integral_eq_zero_of_fourier_zero {k : Euclidean d → ℝ}
    (h : P201Specs.fourierIntegral (fun z => (k z : ℂ)) 0 = 0) :
    ∫ z, k z = 0 := by
  simp only [P201Specs.fourierIntegral, P201Specs.fourierPhase, inner_zero_right,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, integral_complex_ofReal,
    Complex.ofReal_eq_zero] at h
  exact h

private lemma convolution_sub_near {b : Euclidean d → ℂ} (Q : Cube d)
    {k : Euclidean d → ℝ} (hk : Integrable k volume) (hk0 : ∫ z, k z = 0)
    (x : Euclidean d) (hb : Integrable (fun z => k z • b (x-z)) volume) :
    (convolution k b x - convolution k (nearPart b Q) x =
      ∫ y in (cubeSet Q)ᶜ, k (x-y) • (b y - cubeMean b Q)) ∧
      IntegrableOn (fun y => k (x-y) • (b y - cubeMean b Q)) (cubeSet Q)ᶜ volume := by
  let c := cubeMean b Q
  have hb' : Integrable (fun y => k (x-y) • b y) volume := by
    simpa only [sub_sub_cancel] using
      (integrable_comp_sub_left (fun z => k z • b (x-z)) x).2 hb
  have hkc : Integrable (fun y => k (x-y) • c) volume :=
    ((integrable_comp_sub_left k x).2 hk).smul_const c
  have hdiff : Integrable (fun y => k (x-y) • (b y - c)) volume := by
    simpa only [smul_sub, Pi.sub_apply] using hb'.sub' hkc
  refine ⟨?_, hdiff.integrableOn⟩
  have he : (∫ y, k (x-y) • (b y - c)) = convolution k b x := by
    rw [convolution_fixed]
    simp only [smul_sub, integral_sub hb' hkc, integral_smul_const,
      integral_sub_left_eq_self, hk0, zero_smul, sub_zero]
  have hn : convolution k (nearPart b Q) x =
      ∫ y in cubeSet Q, k (x-y) • (b y - c) := by
    rw [convolution_fixed, ← integral_indicator (measurableSet_cubeSet Q)]
    congr 1
    ext y
    by_cases hy : y ∈ cubeSet Q <;> simp [nearPart, hy, c]
  rw [← he, hn, ← integral_add_compl (measurableSet_cubeSet Q) hdiff, add_sub_cancel_left]

private lemma convolution_sub_near_bound {b : Euclidean d → ℂ}
    (hb : LocallyIntegrable b volume) (hB : cubeBMOENorm b < ∞)
    (Q : Cube d) {x : Euclidean d} (hx : ∀ i, |x i - Q.1 i| ≤ (Q.2 : ℝ) / 4)
    {k : Euclidean d → ℝ} (hk : Integrable k volume) (hk0 : ∫ z, k z = 0)
    (hkb : Integrable (fun z => k z • b (x-z)) volume)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hkdecay : ∀ z : Euclidean d, ‖k z‖ ≤ a / (t + ‖z‖)^(d+1)) :
    ‖convolution k b x - convolution k (nearPart b Q) x‖ ≤
      shellConstant d * a / Q.2 * (cubeBMOENorm b).toReal := by
  have hq := Q.2.property
  obtain ⟨he, hi⟩ := convolution_sub_near Q hk hk0 x hkb
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hS := shellConstant_nonneg d
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi.norm
    (Eventually.of_forall fun _ => norm_nonneg _)]
  simp only [norm_smul]
  refine lintegral_decay_le hb hB Q ha fun n y hy => (hkdecay (x-y)).trans ?_
  have hdist := norm_sub_ge_dilate hx hy
  have hn := (dyadicDilate Q n).2.property
  apply div_le_div_of_nonneg_left ha (pow_pos (div_pos hn (by norm_num)) _)
  exact pow_le_pow_left₀ (div_nonneg hn.le (by norm_num)) (by linarith) _

private lemma norm_spatialKernel_le {t : ℝ} (z : Euclidean d) (i : Fin d) :
    ‖poissonSpatialDerivativeKernel d i t z‖ ≤ ‖t • fderiv ℝ (poissonKernel d t) z‖ := by
  let A := t • fderiv ℝ (poissonKernel d t) z
  change ‖A (P201Specs.coordinate d i)‖ ≤ ‖A‖
  simpa only [coordinate_norm, mul_one] using A.le_opNorm (P201Specs.coordinate d i)

private lemma poissonGradientSq_nonneg (b : Euclidean d → ℂ) (t : ℝ) (x : Euclidean d) :
    0 ≤ poissonGradientSq b t x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

private lemma norm_sq_le_twice_add {u v : ℂ} {D : ℝ} (h : ‖u - v‖ ≤ D) :
    ‖u‖^2 ≤ 2 * ‖v‖^2 + 2 * D^2 := by
  have hD := (norm_nonneg _).trans h
  have hu := (norm_le_norm_sub_add u v).trans (add_le_add_left h _)
  nlinarith [pow_le_pow_left₀ (norm_nonneg u) hu 2, sq_nonneg (‖v‖ - D)]

private lemma gradientSq_le_near_add {b : Euclidean d → ℂ} (hd : 1 ≤ d)
    (hb : PoissonWeightedIntegrable b) (hB : cubeBMOENorm b < ∞)
    (Q : Cube d) (hv : PoissonWeightedIntegrable (nearPart b Q))
    {x : Euclidean d} (hx : ∀ i, |x i - Q.1 i| ≤ (Q.2 : ℝ) / 4)
    {t : ℝ} (ht : 0 < t) {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ z : Euclidean d,
      Real.sqrt (‖t • fderiv ℝ (poissonKernel d t) z‖ ^ 2 +
        ‖poissonHeightDerivativeKernel d t z‖ ^ 2) ≤ C * t / (t + ‖z‖)^(d+1)) :
    poissonGradientSq b t x ≤ 2 * poissonGradientSq (nearPart b Q) t x +
      2 * ((d : ℝ) + 1) * (shellConstant d * (C*t) / Q.2 * (cubeBMOENorm b).toReal)^2 := by
  obtain ⟨_, _, hs, hi, _, hh⟩ := poissonExtensionDerivatives hd hb ht x
  obtain ⟨_, _, hvs, _, _, hvh⟩ := poissonExtensionDerivatives hd hv ht x
  obtain ⟨hsm, hhm, hhf⟩ := poissonDerivativeMultipliers hd ht
  let D := shellConstant d * (C*t) / Q.2 * (cubeBMOENorm b).toReal
  have hsp i : ‖convolution (poissonSpatialDerivativeKernel d i t) b x‖^2 ≤
      2 * ‖convolution (poissonSpatialDerivativeKernel d i t) (nearPart b Q) x‖^2 + 2 * D^2 := by
    refine norm_sq_le_twice_add (convolution_sub_near_bound hb.1 hB Q hx (hsm i).1
      (integral_eq_zero_of_fourier_zero ?_) (hs i).1 (mul_nonneg hC ht.le) ht ?_)
    · simp [(hsm i).2 0]
    · intro z
      exact (norm_spatialKernel_le z i).trans
        ((Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans (hgrad z))
  have hheight : ‖convolution (poissonHeightDerivativeKernel d t) b x‖^2 ≤
      2 * ‖convolution (poissonHeightDerivativeKernel d t) (nearPart b Q) x‖^2 + 2 * D^2 := by
    refine norm_sq_le_twice_add (convolution_sub_near_bound hb.1 hB Q hx hhm
      (integral_eq_zero_of_fourier_zero ?_) hi (mul_nonneg hC ht.le) ht ?_)
    · simp [hhf 0]
    · intro z
      exact (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans (hgrad z)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hsp i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  change (∑ i : Fin d, ‖t • fderiv ℝ (poissonExtension b t) x (P201Specs.coordinate d i)‖^2) +
    ‖t • deriv (fun s => poissonExtension b s x) t‖^2 ≤
    2 * ((∑ i : Fin d, ‖t • fderiv ℝ (poissonExtension (nearPart b Q) t) x
      (P201Specs.coordinate d i)‖^2) +
      ‖t • deriv (fun s => poissonExtension (nearPart b Q) s x) t‖^2) + _
  simp only [fun i => (hs i).2, fun i => (hvs i).2, hh, hvh]
  change _ ≤ 2 * _ + 2 * ((d : ℝ) + 1) * D^2
  linarith

/-- A jointly measurable representation of the squared gradient at positive heights. -/
private lemma exists_measurable_gradientSq {v : Euclidean d → ℂ}
    (hd : 1 ≤ d) (hv : PoissonWeightedIntegrable v) :
    ∃ F : Euclidean d × ℝ → ℝ≥0∞, Measurable F ∧
      ∀ x t, 0 < t → F (x,t) = ENNReal.ofReal (poissonGradientSq v t x) := by
  let p := -((d : ℝ)+1)/2
  let ks := fun (i : Fin d) (t : ℝ) (z : Euclidean d) =>
    t * ((kernelConstant d * t) * ((2*p*radialPower t (p-1) z) *
      inner ℝ z (P201Specs.coordinate d i)))
  let kh := fun (t : ℝ) (z : Euclidean d) =>
    kernelConstant d * t * radialPower t p z -
      kernelConstant d * ((d : ℝ)+1) * t^3 * radialPower t (p-1) z
  have hks i : Measurable (fun e : ℝ × Euclidean d => ks i e.1 e.2) := by
    dsimp [ks, radialPower]
    fun_prop
  have hkh : Measurable (fun e : ℝ × Euclidean d => kh e.1 e.2) := by
    dsimp [kh, radialPower]
    fun_prop
  have hks_eq (i : Fin d) {t : ℝ} (ht : 0 < t) (z : Euclidean d) :
      ks i t z = poissonSpatialDerivativeKernel d i t z := by
    have hf := ((hasFDerivAt_radialPower ht p z).const_mul (kernelConstant d * t)).fderiv
    change fderiv ℝ (poissonKernel d t) z =
      (kernelConstant d * t) • ((2*p*radialPower t (p-1) z) • innerSL ℝ z) at hf
    change ks i t z =
      t * fderiv ℝ (poissonKernel d t) z (P201Specs.coordinate d i)
    rw [hf]
    rfl
  let vm := hv.1.aestronglyMeasurable.mk v
  have hvm : StronglyMeasurable vm := hv.1.aestronglyMeasurable.stronglyMeasurable_mk
  have hvm_eq : v =ᵐ[volume] vm := hv.1.aestronglyMeasurable.ae_eq_mk
  let A := fun (k : ℝ → Euclidean d → ℝ) (e : Euclidean d × ℝ) =>
    ∫ y, k e.2 (e.1-y) • vm y
  have hAm {k : ℝ → Euclidean d → ℝ} (hk : Measurable (fun e : ℝ × Euclidean d => k e.1 e.2)) :
      Measurable (A k) := by
    have hm : Measurable (fun e : (Euclidean d × ℝ) × Euclidean d =>
        k e.1.2 (e.1.1 - e.2) • vm e.2) :=
      (hk.comp (measurable_fst.snd.prodMk (measurable_fst.fst.sub measurable_snd))).smul
        (hvm.measurable.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hA (k : ℝ → Euclidean d → ℝ) (t : ℝ) (x : Euclidean d) :
      A k (x,t) = convolution (k t) v x := by
    rw [convolution_fixed]
    apply integral_congr_ae
    filter_upwards [hvm_eq] with y hy
    change k t (x-y) • vm y = k t (x-y) • v y
    rw [hy]
  refine ⟨fun e => ENNReal.ofReal ((∑ i : Fin d, ‖A (ks i) e‖^2) + ‖A kh e‖^2),
    ?_, ?_⟩
  · exact ((Finset.measurable_sum _ (fun i _ => (hAm (hks i)).norm.pow_const _)).add
      ((hAm hkh).norm.pow_const _)).ennreal_ofReal
  · intro x t ht
    obtain ⟨_, _, hs, _, _, hh⟩ := poissonExtensionDerivatives hd hv ht x
    have hkse (i : Fin d) : ks i t = poissonSpatialDerivativeKernel d i t :=
      funext (hks_eq i ht)
    have hkhe : kh t = poissonHeightDerivativeKernel d t :=
      funext (fun z => (heightDerivative_eq ht z).symm)
    change _ = ENNReal.ofReal ((∑ i : Fin d,
      ‖t • fderiv ℝ (poissonExtension v t) x (P201Specs.coordinate d i)‖^2) +
        ‖t • deriv (fun s => poissonExtension v s x) t‖^2)
    simp only [hA, hkse, hkhe, fun i => (hs i).2, hh]

private lemma boxEnergy_le_total {v : Euclidean d → ℂ}
    (hd : 1 ≤ d) (hv : PoissonWeightedIntegrable v) (Q : Cube d) :
    poissonBoxEnergy v Q ≤
      ∫⁻ t, ∫⁻ x, ENNReal.ofReal (poissonGradientSq v t x) ∂volume ∂poissonScaleMeasure := by
  obtain ⟨F, hFm, hF⟩ := exists_measurable_gradientSq hd hv
  change (∫⁻ x in cubeSet Q, ∫⁻ t in Ioo 0 (Q.2 : ℝ),
    ENNReal.ofReal (poissonGradientSq v t x) ∂poissonScaleMeasure) ≤ _
  calc
    _ = ∫⁻ x in cubeSet Q, ∫⁻ t in Ioo 0 (Q.2 : ℝ), F (x,t) ∂poissonScaleMeasure := by
      apply lintegral_congr
      intro x
      exact setLIntegral_congr_fun measurableSet_Ioo fun t ht => (hF x t ht.1).symm
    _ = ∫⁻ t in Ioo 0 (Q.2 : ℝ), ∫⁻ x in cubeSet Q, F (x,t) ∂volume ∂poissonScaleMeasure :=
      lintegral_lintegral_swap hFm.aemeasurable
    _ ≤ _ := by
      refine (setLIntegral_mono' measurableSet_Ioo (fun t ht => ?_)).trans
        (lintegral_mono' Measure.restrict_le_self le_rfl)
      rw [show (fun x => F (x,t)) = (fun x => ENNReal.ofReal (poissonGradientSq v t x)) from
        funext fun x => hF x t ht.1]
      exact lintegral_mono' Measure.restrict_le_self le_rfl

private lemma lintegral_scale_ratio_le {ℓ A : ℝ} (hℓ : 0 < ℓ) (hA : 0 ≤ A) :
    (∫⁻ t in Ioo 0 ℓ, ENNReal.ofReal (A * (t/ℓ)^2) ∂poissonScaleMeasure) ≤
      ENNReal.ofReal A := by
  unfold poissonScaleMeasure Specs.FourierAN06.Hardy.poissonScaleMeasure
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
  calc
    _ ≤ ∫⁻ t in Ioo 0 ℓ, ENNReal.ofReal (A/ℓ) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro t ht
      have ht₀ : 0 < t := ht.1
      have htℓ : t ≤ ℓ := ht.2.le
      change ENNReal.ofReal t⁻¹ * ENNReal.ofReal (A * (t/ℓ)^2) ≤ _
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht₀.le)]
      apply ENNReal.ofReal_le_ofReal
      calc
        t⁻¹ * (A * (t/ℓ)^2) = (A/ℓ) * (t/ℓ) := by field_simp
        _ ≤ A/ℓ := mul_le_of_le_one_right (by positivity) ((div_le_one hℓ).2 htℓ)
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      exact div_mul_cancel₀ _ hℓ.ne'

private lemma boxEnergy_le_of_gradientSq_le {b v : Euclidean d → ℂ}
    (hd : 1 ≤ d) (hv : PoissonWeightedIntegrable v) (Q : Cube d) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ x ∈ cubeSet Q, ∀ t ∈ Ioo 0 (Q.2 : ℝ),
      poissonGradientSq b t x ≤ 2 * poissonGradientSq v t x + A * (t/(Q.2 : ℝ))^2) :
    poissonBoxEnergy b Q ≤ 2 * poissonBoxEnergy v Q +
      ENNReal.ofReal A * volume (cubeSet Q) := by
  obtain ⟨F, hFm, hF⟩ := exists_measurable_gradientSq hd hv
  let ℓ : ℝ := Q.2
  let G := fun x : Euclidean d => ∫⁻ t in Ioo 0 ℓ, F (x,t) ∂poissonScaleMeasure
  have hG : Measurable G := hFm.lintegral_prod_right'
  have hG_eq (x : Euclidean d) : G x =
      ∫⁻ t in Ioo 0 ℓ, ENNReal.ofReal (poissonGradientSq v t x) ∂poissonScaleMeasure :=
    setLIntegral_congr_fun measurableSet_Ioo fun t ht => hF x t ht.1
  change (∫⁻ x in cubeSet Q, ∫⁻ t in Ioo 0 ℓ,
    ENNReal.ofReal (poissonGradientSq b t x) ∂poissonScaleMeasure) ≤ _
  calc
    _ ≤ ∫⁻ x in cubeSet Q, 2 * G x + ENNReal.ofReal A := by
      apply setLIntegral_mono' (measurableSet_cubeSet Q)
      intro x hx
      have hm : Measurable (fun t : ℝ => F (x,t)) :=
        hFm.comp (measurable_const.prodMk measurable_id)
      calc
        _ ≤ ∫⁻ t in Ioo 0 ℓ,
            2 * F (x,t) + ENNReal.ofReal (A * (t/ℓ)^2) ∂poissonScaleMeasure := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro t ht
          rw [hF x t ht.1, ← show ENNReal.ofReal 2 = 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (poissonGradientSq_nonneg v t x))
              (mul_nonneg hA (sq_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (h x hx t ht)
        _ ≤ _ := by
          have h2 : Measurable (fun t => 2 * F (x,t)) := measurable_const.mul hm
          rw [lintegral_add_left h2, lintegral_const_mul _ hm]
          exact add_le_add_right (lintegral_scale_ratio_le Q.2.property hA) _
    _ = _ := by
      have h2 : Measurable (fun x => 2 * G x) := measurable_const.mul hG
      rw [lintegral_add_left h2, lintegral_const_mul _ hG, setLIntegral_const]
      simp only [hG_eq, poissonBoxEnergy, Specs.FourierAN06.Hardy.poissonBoxEnergy]
      rfl

/-- The full Poisson gradient satisfies the Carleson bound in terms of cube BMO. -/
theorem poissonCarlesonLeBMO : Specs.FourierAN06.Hardy.poissonCarlesonLeBMOStatement := by
  intro d hd
  obtain ⟨C, hC, hgrad⟩ := poissonKernelGradientBounds hd
  obtain ⟨E, hE, henergy⟩ := poissonSquareEnergy hd
  obtain ⟨L, hL, hosc⟩ := cubeL2MeanOscillationBound d hd
  let K := 2 * ((d : ℝ) + 1) * (shellConstant d * C / 2)^2
  let J := 2 * E * (2 : ℝ)^d * L^2 + K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨Real.sqrt (J+1), Real.sqrt_pos.2 (by linarith), ?_⟩
  intro b hb hB
  have hw := bmoPoissonWeightedIntegrable hd hb hB
  change cubeBMOENorm b < ∞ at hB
  let M := (cubeBMOENorm b).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hMs : cubeBMOENorm b = ENNReal.ofReal M := (ENNReal.ofReal_toReal hB.ne).symm
  have hsq : poissonCarlesonSq b ≤ ENNReal.ofReal (J * M^2) := by
    change (⨆ Q : Cube d, poissonBoxEnergy b Q / volume (cubeSet Q)) ≤ _
    apply iSup_le
    intro Q
    let R := dyadicDilate Q 1
    let v := nearPart b R
    obtain ⟨hi, hnear⟩ := hosc b hb hB R
    have hv := nearPart_memLp hb R hi
    have hvw := lp_weighted hv
    have hvolR : volume.real (cubeSet R) = (2 : ℝ)^d * volume.real (cubeSet Q) := by
      simpa only [R, Nat.zero_add, dyadicDilate_zero] using dyadicDilate_volume_succ Q 0
    have hlength : (R.2 : ℝ) = 2 * (Q.2 : ℝ) := by
      simpa only [R, Nat.zero_add, dyadicDilate_zero] using dyadicDilate_length_succ Q 0
    have hpoint : ∀ x ∈ cubeSet Q, ∀ t ∈ Ioo 0 (Q.2 : ℝ),
        poissonGradientSq b t x ≤ 2 * poissonGradientSq v t x + (K*M^2) * (t/(Q.2 : ℝ))^2 := by
      intro x hx t ht
      have hx' : ∀ i, |x i - R.1 i| ≤ (R.2 : ℝ) / 4 := by
        intro i
        rw [hlength, show (2 * (Q.2 : ℝ))/4 = (Q.2 : ℝ)/2 by ring]
        exact hx i
      refine (gradientSq_le_near_add hd hw hB R hvw hx' ht.1 hC
        (fun z => (hgrad ht.1 z).1)).trans_eq ?_
      rw [hlength]
      dsimp only [K, M]
      ring
    have hlp : (eLpNorm v 2 volume)^2 ≤
        ENNReal.ofReal ((2 : ℝ)^d * L^2 * M^2) * volume (cubeSet Q) := by
      rw [nearPart_eLpNorm_sq hv hi, ← ENNReal.ofReal_toReal (cube_volume_ne_top Q),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      let V := volume.real (cubeSet R)
      let I := ∫ y in cubeSet R, ‖b y - cubeMean b R‖^2
      have hV : 0 < V := volumeReal_cube_pos R
      have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
      change Real.sqrt (V⁻¹ * I) ≤ L*M at hnear
      have hnear' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnear 2
      rw [Real.sq_sqrt (by positivity)] at hnear'
      calc
        I = V * (V⁻¹ * I) := by rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
        _ ≤ V * (L*M)^2 := mul_le_mul_of_nonneg_left hnear' hV.le
        _ = _ := by dsimp only [V]; rw [hvolR, Measure.real]; ring
    have hne : poissonBoxEnergy v Q ≤
        ENNReal.ofReal E * (ENNReal.ofReal ((2 : ℝ)^d * L^2 * M^2) * volume (cubeSet Q)) :=
      (boxEnergy_le_total hd hvw Q).trans ((henergy hv).trans (mul_le_mul_right hlp _))
    have hbox : poissonBoxEnergy b Q ≤ ENNReal.ofReal (J * M^2) * volume (cubeSet Q) := by
      calc
        _ ≤ 2 * poissonBoxEnergy v Q + ENNReal.ofReal (K*M^2) * volume (cubeSet Q) :=
          boxEnergy_le_of_gradientSq_le hd hvw Q (by positivity) hpoint
        _ ≤ 2 * (ENNReal.ofReal E * (ENNReal.ofReal ((2 : ℝ)^d * L^2 * M^2) * volume (cubeSet Q))) +
            ENNReal.ofReal (K*M^2) * volume (cubeSet Q) :=
          add_le_add_left (mul_le_mul_right hne _) _
        _ = _ := by
          rw [← mul_assoc (ENNReal.ofReal E), ← mul_assoc 2, ← mul_assoc 2, ← add_mul]
          have hfirst : (2 : ℝ≥0∞) * ENNReal.ofReal E = ENNReal.ofReal (2*E) := by
            rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
            norm_num
          rw [hfirst, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * E),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          dsimp [J]
          ring
    exact (ENNReal.div_le_iff (cube_volume_ne_zero Q) (cube_volume_ne_top Q)).2 hbox
  change poissonCarlesonSq b ^ (1/2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt (J+1)) * cubeBMOENorm b
  have hsq' : poissonCarlesonSq b ≤ ENNReal.ofReal ((Real.sqrt (J+1) * M)^2) := by
    refine hsq.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg M)
  have hr : 0 ≤ Real.sqrt (J+1) * M := by positivity
  rw [hMs, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
  rw [← ENNReal.rpow_mul, show (1/2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two, ← ENNReal.ofReal_pow hr]
  exact hsq'

end FourierAN06.Hardy
