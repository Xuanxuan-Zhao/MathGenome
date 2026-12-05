import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.WaveletTestExpansion
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.WaveletCoefficients
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Schwartz reconstruction from the Meyer orthonormal bases. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace FourierAN06.Scales

open _root_.Specs.AN06.Fourier
open Meyer.Spec
  (BinaryType Translation WaveletType HomogeneousIndex InhomogeneousIndex
    EuclideanL2 TensorMultiresolution dyadicSchwartz translationVector)

abbrev waveletTestPairing := @Specs.FourierAN06.Scales.waveletTestPairing

private theorem dyadicSchwartz_iteratedFDeriv {d : ℕ} (u : Schwartz d)
    (j : ℤ) (k : Translation d) (b : ℕ) (x : Euclidean d) :
    iteratedFDeriv ℝ b (dyadicSchwartz j k u) x =
      ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2)) •
        (((2 : ℝ) ^ j) ^ b • iteratedFDeriv ℝ b u ((2 : ℝ) ^ j • x - translationVector k)) := by
  have heq : (⇑(dyadicSchwartz j k u) : Euclidean d → ℂ) =
      fun x => ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2)) •
        u ((2 : ℝ) ^ j • x - translationVector k) :=
    funext (Meyer.dyadicSchwartz_apply j k u)
  have ht : ContDiff ℝ b (fun y => u (y - translationVector k)) :=
    (u.smooth b).comp (contDiff_id.sub contDiff_const)
  have hg : ContDiff ℝ b (fun y : Euclidean d => u ((2 : ℝ) ^ j • y - translationVector k)) :=
    ht.comp (contDiff_id.const_smul ((2 : ℝ) ^ j))
  rw [heq, iteratedFDeriv_const_smul_apply' hg.contDiffAt]
  rw [iteratedFDeriv_comp_const_smul (f := fun y => u (y - translationVector k)) _ ht]
  simp only [iteratedFDeriv_comp_sub]

private theorem two_zpow_le_natAbs (j : ℤ) :
    (2 : ℝ) ^ j ≤ (2 : ℝ) ^ j.natAbs := by
  rw [← Real.rpow_intCast, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (Int.le_natAbs (a := j))

theorem dyadicSchwartz_seminormGrowth :
    Specs.FourierAN06.Scales.dyadicSchwartzSeminormGrowthType := by
  classical
  intro d U a b
  let p := (Finset.Iic (a, b)).sup (schwartzSeminormFamily ℂ (Euclidean d) ℂ)
  let C : ℝ := ∑ ε : BinaryType d, (2 : ℝ) ^ a * p (U ε)
  have hC : 0 ≤ C := Finset.sum_nonneg fun ε _ => by positivity
  refine ⟨C, d + b + a, hC, fun j ε k => ?_⟩
  let A : ℝ := (2 : ℝ) ^ j.natAbs
  let s : ℝ := (2 : ℝ) ^ j
  have hs : 0 < s := by dsimp [s]; positivity
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hsA : s ≤ A := two_zpow_le_natAbs j
  have hsinvA : s⁻¹ ≤ A := by
    simpa only [A, s, Int.natAbs_neg, zpow_neg] using two_zpow_le_natAbs (-j)
  have hnormal : (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2) ≤ A ^ d := by
    dsimp [A]
    rw [← pow_mul, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hj : (j : ℝ) ≤ j.natAbs := by simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (Int.le_natAbs (a := j))
    have hpos : 0 ≤ (j.natAbs : ℝ) * d := by positivity
    push_cast
    have := mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg d)
    linarith
  apply SchwartzMap.seminorm_le_bound ℂ a b _ (by positivity)
  intro x
  let y : Euclidean d := s • x - translationVector k
  have hx : ‖x‖ ≤ A * ((1 + ‖y‖) * (1 + ‖translationVector k‖)) := by
    have heq : x = s⁻¹ • (y + translationVector k) := by
      simp [y, smul_smul, hs.ne']
    calc
      ‖x‖ = s⁻¹ * ‖y + translationVector k‖ := by
        calc
          ‖x‖ = ‖s⁻¹ • (y + translationVector k)‖ := congrArg norm heq
          _ = _ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      _ ≤ A * (‖y‖ + ‖translationVector k‖) := by
        gcongr
        exact norm_add_le _ _
      _ ≤ _ := by
        gcongr
        have : 0 ≤ ‖y‖ * ‖translationVector k‖ := by positivity
        nlinarith
  have hy : (1 + ‖y‖) ^ a * ‖iteratedFDeriv ℝ b (U ε) y‖ ≤ C := by
    refine (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (a, b)) le_rfl le_rfl
      (U ε) y).trans ?_
    exact Finset.single_le_sum (f := fun ε => (2 : ℝ) ^ a * p (U ε))
      (fun ε _ => by positivity) (Finset.mem_univ ε)
  have hk : (1 + ‖translationVector k‖) ^ a ≤
      (1 + ‖translationVector k‖) ^ (d + b + a) :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.le_add_left _ _)
  rw [dyadicSchwartz_iteratedFDeriv, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (pow_nonneg hs.le _)]
  change ‖x‖ ^ a * ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2) *
    (s ^ b * ‖iteratedFDeriv ℝ b (U ε) y‖)) ≤ _
  calc
    _ ≤ (A * ((1 + ‖y‖) * (1 + ‖translationVector k‖))) ^ a *
        (A ^ d * (A ^ b * ‖iteratedFDeriv ℝ b (U ε) y‖)) := by gcongr
    _ = A ^ (d + b + a) * (1 + ‖translationVector k‖) ^ a *
        ((1 + ‖y‖) ^ a * ‖iteratedFDeriv ℝ b (U ε) y‖) := by
      simp only [mul_pow, pow_add]
      ring
    _ ≤ A ^ (d + b + a) * (1 + ‖translationVector k‖) ^ (d + b + a) * C := by gcongr
    _ = _ := by rw [← pow_mul]; ring

set_option maxHeartbeats 700000 in
private theorem diagonal_multilinear_moments {d m : ℕ}
    (v : Specs.FourierAN06.Scales.momentTests d)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Euclidean d) ℂ) :
    Integrable (fun x => (v : Schwartz d) x * A (fun _ => x)) volume ∧
      (∫ x, (v : Schwartz d) x * A (fun _ => x)) = 0 := by
  classical
  let e := PiLp.basisFun 2 ℝ (Fin d)
  let α (r : Fin m → Fin d) (i : Fin d) := (Finset.univ.filter (fun l => r l = i)).card
  let z (r : Fin m → Fin d) : ℂ := A (fun l => e (r l))
  have heq (x : Euclidean d) : A (fun _ => x) =
      ∑ r : Fin m → Fin d, z r * Specs.FourierAN06.Scales.monomial (α r) x := by
    have hx : ∑ i : Fin d, x i • e i = x := by
      simpa only [e, PiLp.basisFun_repr] using e.sum_repr x
    conv_lhs => rw [← hx, A.map_sum (α := fun _ => Fin d)]
    apply Finset.sum_congr rfl
    intro r _
    rw [A.map_smul_univ, Complex.real_smul, mul_comm]
    simp only [z, Specs.FourierAN06.Scales.monomial, α,
      ← Finset.prod_fiberwise' Finset.univ r (fun i => x i), Finset.prod_const]
    push_cast
    rfl
  have hp (r : Fin m → Fin d) :
      Integrable (fun x => z r * (Specs.FourierAN06.Scales.monomial (α r) x *
        (v : Schwartz d) x)) volume :=
    (integrable_monomial_mul (α r) (v : Schwartz d)).const_mul (z r)
  have hfun : (fun x => (v : Schwartz d) x * A (fun _ => x)) =
      fun x => ∑ r : Fin m → Fin d, z r * (Specs.FourierAN06.Scales.monomial (α r) x *
        (v : Schwartz d) x) := by
    funext x
    rw [heq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hfun]
  refine ⟨integrable_finsetSum _ (fun r _ => hp r), ?_⟩
  rw [integral_finsetSum _ (fun r _ => hp r)]
  apply Finset.sum_eq_zero
  intro r _
  rw [integral_const_mul, (mem_momentTests_iff (v : Schwartz d)).mp v.property (α r), mul_zero]

private theorem iteratedDeriv_schwartz_line {d : ℕ} (w : Schwartz d)
    (c y : Euclidean d) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun t : ℝ => w (t • y - c)) t =
      iteratedFDeriv ℝ m w (t • y - c) (fun _ => y) := by
  let L : ℝ →L[ℝ] Euclidean d := (ContinuousLinearMap.id ℝ ℝ).smulRight y
  have hw : ContDiff ℝ m (fun z => w (z - c)) :=
    (w.smooth m).comp (contDiff_id.sub contDiff_const)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ m ((fun z => w (z - c)) ∘ L) t (fun _ => 1) = _
  rw [L.iteratedFDeriv_comp_right hw t le_rfl, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [L, iteratedFDeriv_comp_sub]

private theorem integrable_schwartz_mul_affine {d : ℕ}
    (v w : Schwartz d) (s : ℝ) (c : Euclidean d) :
    Integrable (fun x => v x * w (s • x - c)) volume := by
  rw [show (fun x => v x * w (s • x - c)) = fun x => w (s • x - c) * v x by
    funext x; exact mul_comm _ _]
  have hA : Continuous (fun x : Euclidean d => s • x - c) :=
    (continuous_id.const_smul s).sub continuous_const
  refine v.integrable.bdd_mul (w.continuous.comp hA).aestronglyMeasurable
    (c := SchwartzMap.seminorm ℂ 0 0 w) (Eventually.of_forall fun x => ?_)
  exact SchwartzMap.norm_le_seminorm ℂ w (s • x - c)

set_option maxHeartbeats 700000 in
private theorem weighted_norm_schwartz_integrable {d : ℕ} (v : Schwartz d) (L J : ℕ) :
    Integrable (fun x => (1 + ‖x‖) ^ L * ‖x‖ ^ J * ‖v x‖) volume := by
  simp_rw [add_comm (1 : ℝ), add_pow, one_pow, mul_one, Finset.sum_mul]
  refine integrable_finsetSum _ (fun i _ => ?_)
  convert (v.integrable_pow_mul volume (i + J)).const_mul (L.choose i : ℝ) using 1
  funext x
  rw [pow_add]
  ring

private theorem one_add_norm_offset_le {d : ℕ} (x c : Euclidean d) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    1 + ‖c‖ ≤ (1 + ‖t • x - c‖) * (1 + ‖x‖) := by
  have h := norm_sub_le (t • x) (t • x - c)
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht₀] at h
  have hp := mul_le_of_le_one_left (norm_nonneg x) ht₁
  have hn : 0 ≤ ‖t • x - c‖ * ‖x‖ := by positivity
  nlinarith

private theorem schwartz_line_derivative_bound {d : ℕ} (w : Schwartz d)
    (x c : Euclidean d) (L J : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ‖iteratedDeriv J (fun t : ℝ => w (t • x - c)) t‖ ≤
      ((2 : ℝ) ^ L *
        ((Finset.Iic (L, J)).sup (schwartzSeminormFamily ℂ (Euclidean d) ℂ)) w) *
          ((1 + ‖x‖) ^ L * ‖x‖ ^ J) / (1 + ‖c‖) ^ L := by
  rw [iteratedDeriv_schwartz_line, le_div_iff₀ (by positivity)]
  have hop : ‖iteratedFDeriv ℝ J w (t • x - c) (fun _ => x)‖ ≤
      ‖iteratedFDeriv ℝ J w (t • x - c)‖ * ‖x‖ ^ J := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ J w (t • x - c)).le_opNorm (fun _ => x)
  calc
    _ ≤ (‖iteratedFDeriv ℝ J w (t • x - c)‖ * ‖x‖ ^ J) *
        (((1 + ‖t • x - c‖) * (1 + ‖x‖)) ^ L) := by
      gcongr
      exact one_add_norm_offset_le x c ht₀ ht₁
    _ = ((1 + ‖t • x - c‖) ^ L * ‖iteratedFDeriv ℝ J w (t • x - c)‖) *
        ((1 + ‖x‖) ^ L * ‖x‖ ^ J) := by rw [mul_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact SchwartzMap.one_add_le_sup_seminorm_apply
        (𝕜 := ℂ) (m := (L, J)) le_rfl le_rfl w (t • x - c)

set_option maxHeartbeats 1000000 in
private theorem small_scale_pairing_bound {d : ℕ}
    (v w : Schwartz d) (L J : ℕ)
    (hv : J = 0 ∨ v ∈ Specs.FourierAN06.Scales.momentTests d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Euclidean d) (s : ℝ), 0 < s → s ≤ 1 →
      ‖∫ x, v x * w (s • x - c)‖ ≤ C * s ^ J / (1 + ‖c‖) ^ L := by
  let D : ℝ := (2 : ℝ) ^ L *
    ((Finset.Iic (L, J)).sup (schwartzSeminormFamily ℂ (Euclidean d) ℂ)) w
  have hD : 0 ≤ D := by positivity
  let g : Euclidean d → ℝ := fun x => (1 + ‖x‖) ^ L * ‖x‖ ^ J * ‖v x‖
  have hg := weighted_norm_schwartz_integrable v L J
  refine ⟨D * (∫ x, g x), mul_nonneg hD (integral_nonneg fun x => by dsimp [g]; positivity), ?_⟩
  intro c s hs₀ hs₁
  have hder (x : Euclidean d) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
      ‖iteratedDeriv J (fun t : ℝ => w (t • x - c)) t‖ ≤
        D * ((1 + ‖x‖) ^ L * ‖x‖ ^ J) / (1 + ‖c‖) ^ L :=
    schwartz_line_derivative_bound w x c L J ht₀ ht₁
  let P : Euclidean d → ℂ := fun x => ∑ r ∈ Finset.range J,
    (((r.factorial : ℝ)⁻¹ * s ^ r) •
      iteratedFDeriv ℝ r w (-c) (fun _ => x))
  have hrem (x : Euclidean d) :
      ‖w (s • x - c) - P x‖ ≤ (D * s ^ J / (1 + ‖c‖) ^ L) *
        ((1 + ‖x‖) ^ L * ‖x‖ ^ J) := by
    cases J with
    | zero =>
      simpa [P, iteratedDeriv_zero, mul_div_assoc, div_mul_eq_mul_div] using hder x s hs₀.le hs₁
    | succ J =>
      let f : ℝ → ℂ := fun t => w (t • x - c)
      have hf (n : ℕ) : ContDiff ℝ n f :=
        (w.smooth n).comp ((contDiff_id.smul contDiff_const).sub contDiff_const)
      have hu := uniqueDiffOn_Icc (a := (0 : ℝ)) (b := s) hs₀
      have hT : taylorWithinEval f J (Icc 0 s) 0 s = P x := by
        rw [taylor_within_apply]
        apply Finset.sum_congr rfl
        intro r _
        rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv hu (hf r).contDiffAt
          (left_mem_Icc.mpr hs₀.le)]
        simp [f, iteratedDeriv_schwartz_line]
      have hT' := taylor_mean_remainder_bound (f := f) (n := J) hs₀.le
        (by simpa only [Nat.cast_succ] using (hf (J + 1)).contDiffOn)
        (right_mem_Icc.mpr hs₀.le) fun t ht => by
          rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf (J + 1)).contDiffAt ht]
          exact hder x t ht.1 (ht.2.trans hs₁)
      rw [hT, sub_zero] at hT'
      refine hT'.trans ((div_le_self (by positivity) ?_).trans_eq ?_)
      · exact_mod_cast Nat.factorial_pos J
      · ring
  have hpoly : Integrable (fun x => v x * P x) volume ∧ (∫ x, v x * P x) = 0 := by
    rcases hv with hJ | hv
    · simp [P, hJ]
    · have hterm (r : ℕ) :
          Integrable (fun x => v x * iteratedFDeriv ℝ r w (-c) (fun _ => x)) volume ∧
            (∫ x, v x * iteratedFDeriv ℝ r w (-c) (fun _ => x)) = 0 :=
        diagonal_multilinear_moments ⟨v, hv⟩ (iteratedFDeriv ℝ r w (-c))
      have hrewrite : (fun x => v x * P x) = fun x => ∑ r ∈ Finset.range J,
          ((r.factorial : ℝ)⁻¹ * s ^ r) •
            (v x * iteratedFDeriv ℝ r w (-c) (fun _ => x)) := by
        funext x
        dsimp only [P]
        simp only [Finset.mul_sum, Complex.real_smul]
        apply Finset.sum_congr rfl
        intro r _
        ring
      rw [hrewrite]
      have hterm' (r : ℕ) : Integrable (fun x => ((r.factorial : ℝ)⁻¹ * s ^ r) •
          (v x * iteratedFDeriv ℝ r w (-c) (fun _ => x))) volume :=
        (hterm r).1.smul ((r.factorial : ℝ)⁻¹ * s ^ r)
      refine ⟨integrable_finsetSum _ (fun r _ => hterm' r), ?_⟩
      rw [integral_finsetSum _ (fun r _ => hterm' r)]
      simp only [integral_smul, (hterm _).2, smul_zero, Finset.sum_const_zero]
  have heq : (∫ x, v x * (w (s • x - c) - P x)) = (∫ x, v x * w (s • x - c)) := by
    simp_rw [mul_sub]
    rw [integral_sub (integrable_schwartz_mul_affine v w s c) hpoly.1, hpoly.2, sub_zero]
  rw [← heq]
  calc
    _ ≤ ∫ x, (D * s ^ J / (1 + ‖c‖) ^ L) * g x := by
      refine norm_integral_le_of_norm_le (hg.const_mul _) (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hrem x) (norm_nonneg _)).trans_eq (by dsimp [g]; ring)
    _ = _ := by rw [integral_const_mul]; ring

private theorem waveletTestPairing_dyadic {d : ℕ} (v w : Schwartz d)
    (j : ℤ) (k : Translation d) :
    waveletTestPairing v (dyadicSchwartz j k w) =
      ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2)) •
        ∫ x, v x * w ((2 : ℝ) ^ j • x - translationVector k) := by
  change (∫ x, v x * dyadicSchwartz j k w x) = _
  rw [Complex.real_smul, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    calc
      _ = v x * (((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2)) •
          w ((2 : ℝ) ^ j • x - translationVector k)) :=
        congrArg (v x * ·) (Meyer.dyadicSchwartz_apply j k w x)
      _ = _ := by rw [Complex.real_smul]; ring

set_option maxHeartbeats 650000 in
private theorem waveletTestPairing_dyadic_changeVariables {d : ℕ} (v w : Schwartz d)
    (j : ℤ) (k : Translation d) :
    waveletTestPairing v (dyadicSchwartz j k w) =
      (((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2)) * (((2 : ℝ) ^ j) ^ d)⁻¹) •
        ∫ y, w y * v ((((2 : ℝ) ^ j)⁻¹) • y - -((((2 : ℝ) ^ j)⁻¹) • translationVector k)) := by
  let s : ℝ := (2 : ℝ) ^ j
  have hs : 0 < s := by dsimp [s]; positivity
  let c := translationVector k
  let F : Euclidean d → ℂ := fun y => w y * v (s⁻¹ • (y + c))
  have hpoint (x : Euclidean d) : v x * w (s • x - c) = F (s • x - c) := by
    change v x * w (s • x - c) = w (s • x - c) * v (s⁻¹ • (s • x - c + c))
    rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, mul_comm]
  rw [waveletTestPairing_dyadic]
  change _ • (∫ x, v x * w (s • x - c)) = _
  simp_rw [hpoint]
  have hsc : (∫ x, F (s • x - c)) = (s ^ d)⁻¹ • ∫ y, F (y - c) := by
    simpa only [finrank_euclideanSpace_fin] using Measure.integral_comp_smul_of_nonneg
      (volume : Measure (Euclidean d)) (fun y => F (y - c)) s (hR := hs.le)
  rw [hsc, integral_sub_right_eq_self F c, smul_smul]
  simp only [F, smul_add, sub_neg_eq_add]
  rfl

private theorem dyadic_coefficient_decay_low {d : ℕ} (v w : Schwartz d)
    (hv : v ∈ Specs.FourierAN06.Scales.momentTests d) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (k : Translation d), j ≤ 0 →
      ‖waveletTestPairing v (dyadicSchwartz j k w)‖ ≤
        C / ((2 : ℝ) ^ (j.natAbs * N) * (1 + ‖translationVector k‖) ^ N) := by
  obtain ⟨C, hC, h⟩ := small_scale_pairing_bound v w N N (Or.inr hv)
  refine ⟨C, hC, fun j k hj => ?_⟩
  let s : ℝ := (2 : ℝ) ^ j
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 := by
    dsimp [s]
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by exact_mod_cast hj)
  have hnormal : (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hj) (by positivity)
  rw [waveletTestPairing_dyadic, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) hnormal).trans
    ((h (translationVector k) s hs hs₁).trans_eq ?_)
  have hj' : j = -(j.natAbs : ℤ) := by
    rw [Int.ofNat_natAbs_of_nonpos hj, neg_neg]
  have hs' : s = ((2 : ℝ) ^ j.natAbs)⁻¹ := by
    change (2 : ℝ) ^ j = _
    conv_lhs => rw [hj', zpow_neg, zpow_natCast]
  rw [hs', inv_pow, ← pow_mul]
  ring

set_option maxHeartbeats 650000 in
private theorem dyadic_coefficient_decay_high {d : ℕ} (v w : Schwartz d)
    (hw : w ∈ Specs.FourierAN06.Scales.momentTests d) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (k : Translation d), 0 ≤ j →
      ‖waveletTestPairing v (dyadicSchwartz j k w)‖ ≤
        C / ((2 : ℝ) ^ (j.natAbs * N) * (1 + ‖translationVector k‖) ^ N) := by
  obtain ⟨C, hC, h⟩ := small_scale_pairing_bound w v N (N + N) (Or.inr hw)
  refine ⟨C, hC, fun j k hj => ?_⟩
  let s : ℝ := (2 : ℝ) ^ j
  let K := ‖translationVector k‖
  have hs₁ : 1 ≤ s := one_le_zpow₀ (by norm_num) hj
  have hs : 0 < s := zero_lt_one.trans_le hs₁
  have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs
  have hnormal : (2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2) ≤ s ^ d := by
    change (2 : ℝ) ^ ((j : ℝ) * d / 2) ≤ ((2 : ℝ) ^ j) ^ d
    rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hjd : 0 ≤ (j : ℝ) * (d : ℝ) := mul_nonneg (by exact_mod_cast hj) (by positivity)
    linarith
  have hn : ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ) / 2)) * (s ^ d)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (pow_pos hs _)).mpr hnormal
  have hk : 1 + K ≤ s * (1 + s⁻¹ * K) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    linarith only [hs₁]
  have hmove : (1 + K) ^ N ≤ s ^ N * (1 + s⁻¹ * K) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by dsimp [K]; positivity) hk _
  have hpos : 0 < (1 + s⁻¹ * K) ^ N := by dsimp [K]; positivity
  have hKpos : 0 < (1 + K) ^ N := by dsimp [K]; positivity
  rw [waveletTestPairing_dyadic_changeVariables, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) hn).trans ?_
  have hsmall := h (-(s⁻¹ • translationVector k)) s⁻¹ hs_inv ((inv_le_one₀ hs).mpr hs₁)
  rw [norm_neg, norm_smul, Real.norm_of_nonneg hs_inv.le] at hsmall
  refine hsmall.trans ?_
  change C * (s⁻¹) ^ (N + N) / (1 + s⁻¹ * K) ^ N ≤
    C / ((2 : ℝ) ^ (j.natAbs * N) * (1 + K) ^ N)
  have hpow : (2 : ℝ) ^ (j.natAbs * N) = s ^ N := by
    rw [pow_mul]
    apply congrArg (fun t : ℝ => t ^ N)
    calc
      (2 : ℝ) ^ j.natAbs = (2 : ℝ) ^ (j.natAbs : ℤ) := (zpow_natCast _ _).symm
      _ = s := by rw [Int.natAbs_of_nonneg hj]
  rw [hpow, div_le_div_iff₀ hpos (mul_pos (pow_pos hs _) hKpos)]
  calc
    C * (s⁻¹) ^ (N + N) * (s ^ N * (1 + K) ^ N) ≤
        C * (s⁻¹) ^ (N + N) * (s ^ N * (s ^ N * (1 + s⁻¹ * K) ^ N)) := by
      apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmove (by positivity)) (by positivity)
    _ = C * (1 + s⁻¹ * K) ^ N := by rw [pow_add, inv_pow]; field_simp

private theorem dyadic_coefficient_decay_zero {d : ℕ} (v w : Schwartz d) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Translation d,
      ‖waveletTestPairing v (dyadicSchwartz 0 k w)‖ ≤ C / (1 + ‖translationVector k‖) ^ N := by
  obtain ⟨C, hC, h⟩ := small_scale_pairing_bound v w N 0 (Or.inl rfl)
  refine ⟨C, hC, fun k => ?_⟩
  rw [waveletTestPairing_dyadic]
  simpa using h (translationVector k) 1 zero_lt_one le_rfl

theorem homogeneousTest_coefficientDecay :
    Specs.FourierAN06.Scales.homogeneousTestCoefficientDecayType := by
  classical
  intro d φ ψ U V _ h v N
  let test : Schwartz d := v
  choose Cₗ hCₗ hlow using fun ε : WaveletType d =>
    dyadic_coefficient_decay_low test (U ε) v.property N
  choose Cᵤ hCᵤ hhigh using fun ε : WaveletType d =>
    dyadic_coefficient_decay_high test (U ε) (h.moment_cancel ε) N
  let C : ℝ := ∑ ε : WaveletType d, (Cₗ ε + Cᵤ ε)
  have hC (ε : WaveletType d) : Cₗ ε + Cᵤ ε ≤ C :=
    Finset.single_le_sum (f := fun ε => Cₗ ε + Cᵤ ε)
      (fun ε _ => add_nonneg (hCₗ ε) (hCᵤ ε)) (Finset.mem_univ ε)
  refine ⟨C, Finset.sum_nonneg (fun ε _ => add_nonneg (hCₗ ε) (hCᵤ ε)), ?_⟩
  rintro ⟨j, ε, k⟩
  change ‖waveletTestPairing test (dyadicSchwartz j k (U ε))‖ ≤ _
  by_cases hj : j ≤ 0
  · exact (hlow ε j k hj).trans (div_le_div_of_nonneg_right
      ((le_add_of_nonneg_right (hCᵤ ε)).trans (hC ε)) (by positivity))
  · exact (hhigh ε j k (le_of_lt (lt_of_not_ge hj))).trans (div_le_div_of_nonneg_right
      ((le_add_of_nonneg_left (hCₗ ε)).trans (hC ε)) (by positivity))

theorem inhomogeneousTest_coefficientDecay :
    Specs.FourierAN06.Scales.inhomogeneousTestCoefficientDecayType := by
  classical
  intro d φ ψ U V _ h v N
  obtain ⟨C₀, hC₀, hlow⟩ := dyadic_coefficient_decay_zero v (U fun _ => false) N
  choose Cᵤ hCᵤ hhigh using fun ε : WaveletType d =>
    dyadic_coefficient_decay_high v (U ε) (h.moment_cancel ε) N
  let D : ℝ := ∑ ε : WaveletType d, Cᵤ ε
  have hD : 0 ≤ D := Finset.sum_nonneg (fun ε _ => hCᵤ ε)
  refine ⟨C₀ + D, add_nonneg hC₀ hD, ?_, ?_⟩
  · intro k
    exact (hlow k).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity))
  · intro j ε k
    have hε : Cᵤ ε ≤ D := Finset.single_le_sum (fun ε _ => hCᵤ ε) (Finset.mem_univ ε)
    apply (hhigh ε j k (Int.natCast_nonneg j)).trans
    simpa only [Int.natAbs_natCast] using div_le_div_of_nonneg_right
      (hε.trans (le_add_of_nonneg_left hC₀))
      (show 0 ≤ (2 : ℝ) ^ (j * N) * (1 + ‖translationVector k‖) ^ N by positivity)

private theorem summable_nonneg_product {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ}
    (hf₀ : ∀ i, 0 ≤ f i) (hg₀ : ∀ k, 0 ≤ g k) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ι × κ => f p.1 * g p.2) := by
  refine (summable_prod_of_nonneg (fun p => mul_nonneg (hf₀ p.1) (hg₀ p.2))).mpr
    ⟨fun i => hg.mul_left (f i), ?_⟩
  simpa only [tsum_mul_left] using hf.mul_right (∑' i, g i)

private theorem summable_fin_coordinates {g : ℤ → ℝ} (hg₀ : ∀ k, 0 ≤ g k) (hg : Summable g)
    (d : ℕ) : Summable (fun k : Translation d => ∏ i, g (k i)) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).summable_iff]
    exact (summable_nonneg_product hg₀ (fun k => Finset.prod_nonneg fun i _ => hg₀ (k i))
      hg ih).congr fun p => by
        simp [Fin.consEquiv_apply, Fin.prod_univ_succ]

private theorem summable_translation_decay (d : ℕ) :
    Summable (fun k : Translation d => ((1 + ‖translationVector k‖) ^ (d * 2))⁻¹) := by
  classical
  have hNat : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ (2 : ℕ))⁻¹) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
    simpa only [Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ), one_div]
      using (summable_nat_add_iff 1).mpr h
  have hInt : Summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ (2 : ℕ))⁻¹) := by
    have hpos (n : ℕ) : |(n : ℝ)| = n := abs_of_nonneg (by positivity)
    apply Summable.of_nat_of_neg
    · simpa only [Int.cast_natCast, hpos] using hNat
    · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, hpos] using hNat
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (summable_fin_coordinates (fun _ => by positivity) hInt d)
  intro k
  have hprod : (∏ i : Fin d, (1 + |(k i : ℝ)|) ^ (2 : ℕ)) ≤
      (1 + ‖translationVector k‖) ^ (d * 2) := by
    calc
      _ ≤ ∏ _i : Fin d, (1 + ‖translationVector k‖) ^ (2 : ℕ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => ?_)
        have h : |(k i : ℝ)| ≤ ‖translationVector k‖ :=
          PiLp.norm_apply_le (translationVector k) i
        gcongr
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  calc
    _ ≤ (∏ i : Fin d, (1 + |(k i : ℝ)|) ^ (2 : ℕ))⁻¹ := inv_anti₀ (by positivity) hprod
    _ = _ := (Finset.prod_inv_distrib (s := Finset.univ) _).symm

private theorem summable_scale_decay : Summable (fun j : ℤ => ((2 : ℝ) ^ j.natAbs)⁻¹) := by
  have h := summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  apply Summable.of_nat_of_neg
  · simpa only [Int.natAbs_natCast, inv_pow] using h
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast, inv_pow] using h

set_option maxHeartbeats 700000 in
private theorem summable_homogeneous_weight (d : ℕ) :
    Summable (fun i : HomogeneousIndex d =>
      ((2 : ℝ) ^ i.1.natAbs)⁻¹ * ((1 + ‖translationVector i.2.2‖) ^ (d * 2))⁻¹) := by
  classical
  have hk : Summable (fun i : WaveletType d × Translation d =>
      ((1 + ‖translationVector i.2‖) ^ (d * 2))⁻¹) := by
    have hf : Summable (fun _ : WaveletType d => (1 : ℝ)) := (hasSum_fintype _).summable
    simpa only [one_mul] using summable_nonneg_product (fun _ => zero_le_one)
      (fun _ => by positivity) hf (summable_translation_decay d)
  exact summable_nonneg_product (fun _ => by positivity) (fun _ => by positivity)
    summable_scale_decay hk

private theorem growth_mul_decay {C D A B x y : ℝ} {M L : ℕ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hy : 0 ≤ y)
    (hx' : x ≤ C / (A ^ (M + L + 1) * B ^ (M + L + 1)))
    (hy' : y ≤ D * A ^ M * B ^ M) :
    x * y ≤ (C * D) * (A⁻¹ * (B ^ L)⁻¹) := by
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hBp : 0 < B := zero_lt_one.trans_le hB
  calc
    _ ≤ (C / (A ^ (M + L + 1) * B ^ (M + L + 1))) * (D * A ^ M * B ^ M) :=
      mul_le_mul hx' hy' hy (by positivity)
    _ = (C * D) * ((A ^ (L + 1))⁻¹ * (B ^ (L + 1))⁻¹) := by
      rw [show M + L + 1 = M + (L + 1) by omega, pow_add A, pow_add B]
      field_simp
    _ ≤ _ := by
      have h₁ : A ≤ A ^ (L + 1) := by
        simpa only [pow_one] using pow_le_pow_right₀ hA (Nat.le_add_left 1 L)
      have h₂ : B ^ L ≤ B ^ (L + 1) := pow_le_pow_right₀ hB (Nat.le_succ L)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (inv_anti₀ hAp h₁) (inv_anti₀ (by positivity) h₂)
          (by positivity) (by positivity)) (mul_nonneg hC hD)

theorem homogeneousTest_seminorm_summable :
    Specs.FourierAN06.Scales.homogeneousTestSeminormSummableType := by
  intro d φ ψ U V hd h v a b
  obtain ⟨D, M, hD, hg⟩ := dyadicSchwartz_seminormGrowth U a b
  obtain ⟨C, hC, hc⟩ := homogeneousTest_coefficientDecay hd h v (M + d * 2 + 1)
  refine Summable.of_nonneg_of_le (fun _ => apply_nonneg _ _) ?_
    ((summable_homogeneous_weight d).mul_left (C * D))
  intro i
  rw [map_smul_eq_mul]
  apply growth_mul_decay hC hD (one_le_pow₀ (by norm_num)) (le_add_of_nonneg_right (norm_nonneg _))
    (apply_nonneg _ _)
  · simpa only [pow_mul] using hc i
  · simpa only [Specs.FourierAN06.Scales.homogeneousWavelet, pow_mul] using hg i.1 i.2.1 i.2.2

theorem inhomogeneousTest_seminorm_summable :
    Specs.FourierAN06.Scales.inhomogeneousTestSeminormSummableType := by
  intro d φ ψ U V hd h v a b
  obtain ⟨D, M, hD, hg⟩ := dyadicSchwartz_seminormGrowth U a b
  obtain ⟨C, hC, hlow, hhigh⟩ := inhomogeneousTest_coefficientDecay hd h v (M + d * 2 + 1)
  let f := fun i : InhomogeneousIndex d => SchwartzMap.seminorm ℂ a b
    (waveletTestPairing v (inhomogeneousWavelet U i) • inhomogeneousWavelet U i)
  have hlowS : Summable (f ∘ Sum.inl) := by
    refine Summable.of_nonneg_of_le (fun _ => apply_nonneg _ _) ?_
      ((summable_translation_decay d).mul_left (C * D))
    intro k
    change f (.inl k) ≤ _
    dsimp only [f]
    rw [map_smul_eq_mul]
    have hb := growth_mul_decay (L := d * 2) hC hD (A := 1) (le_rfl)
      (le_add_of_nonneg_right (norm_nonneg (translationVector k)))
      (apply_nonneg (SchwartzMap.seminorm ℂ a b) (inhomogeneousWavelet U (.inl k)))
      (by simpa only [one_pow, one_mul] using hlow k)
      (by simpa only [inhomogeneousWavelet, Specs.FourierAN06.Scales.inhomogeneousWavelet, Int.natAbs_zero, Nat.zero_mul, pow_zero, mul_one, one_pow]
        using hg 0 (fun _ => false) k)
    simpa only [inv_one, one_mul] using hb
  have hhighS : Summable (f ∘ Sum.inr) := by
    let emb : ℕ × (WaveletType d × Translation d) → HomogeneousIndex d :=
      fun i => ((i.1 : ℤ), i.2)
    have hinj : Function.Injective emb := by
      intro x y hy
      exact Prod.ext (Int.ofNat.inj (congrArg Prod.fst hy)) (congrArg (fun i : HomogeneousIndex d => i.2) hy)
    refine Summable.of_nonneg_of_le (fun _ => apply_nonneg _ _) ?_
      (((summable_homogeneous_weight d).comp_injective hinj).mul_left (C * D))
    rintro ⟨j, ε, k⟩
    change f (.inr (j, ε, k)) ≤ _
    dsimp only [f]
    rw [map_smul_eq_mul]
    apply growth_mul_decay hC hD (one_le_pow₀ (by norm_num))
      (le_add_of_nonneg_right (norm_nonneg _)) (apply_nonneg _ _)
    · simpa only [pow_mul, Int.natAbs_natCast, emb] using hhigh j ε k
    · simpa only [pow_mul, Int.natAbs_natCast, emb, inhomogeneousWavelet,
        Specs.FourierAN06.Scales.inhomogeneousWavelet, Specs.FourierAN06.Scales.homogeneousWavelet]
        using hg j ε k
  exact Summable.sum f hlowS hhighS

private theorem summable_schwartz_of_seminorm {d : ℕ} {ι : Type*}
    (f : ι → Schwartz d)
    (h : ∀ a b : ℕ, Summable (fun i => SchwartzMap.seminorm ℂ a b (f i))) :
    Summable f := by
  classical
  have hder (n : ℕ) (x : Euclidean d) (i : ι) :
      ‖iteratedFDeriv ℝ n (f i) x‖ ≤ SchwartzMap.seminorm ℂ 0 n (f i) :=
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (f i) n x
  have hsumder (n : ℕ) (x : Euclidean d) :
      iteratedFDeriv ℝ n (fun y => ∑' i, f i y) x =
        ∑' i, iteratedFDeriv ℝ n (f i) x :=
    iteratedFDeriv_tsum_apply (N := ⊤) (fun i => (f i).smooth ⊤)
      (fun k _ => h 0 k) (fun k i y _ => hder k y i) le_top x
  let g : Schwartz d :=
    { toFun := fun x => ∑' i, f i x
      smooth' := contDiff_tsum (fun i => (f i).smooth ⊤)
        (fun k _ => h 0 k) (fun k i x _ => hder k x i)
      decay' := by
        intro a b
        refine ⟨∑' i, SchwartzMap.seminorm ℂ a b (f i), fun x => ?_⟩
        rw [hsumder]
        have Hn := Summable.of_nonneg_of_le (fun i => norm_nonneg (iteratedFDeriv ℝ b (f i) x))
          (hder b x) (h 0 b)
        calc
          _ ≤ ‖x‖ ^ a * ∑' i, ‖iteratedFDeriv ℝ b (f i) x‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm Hn) (by positivity)
          _ = ∑' i, ‖x‖ ^ a * ‖iteratedFDeriv ℝ b (f i) x‖ := tsum_mul_left.symm
          _ ≤ _ := (Hn.mul_left _).tsum_le_tsum
            (fun i => SchwartzMap.le_seminorm ℂ a b (f i) x) (h a b) }
  refine ⟨g, ?_⟩
  rw [HasSum, (schwartz_withSeminorms ℂ (Euclidean d) ℂ).tendsto_nhds]
  rintro ⟨a, b⟩ ε hε
  have htail : ∀ᶠ s : Finset ι in atTop,
      (∑' i : {i // i ∉ s}, SchwartzMap.seminorm ℂ a b (f i)) < ε :=
    (tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun i => SchwartzMap.seminorm ℂ a b (f i)))).2 _ hε
  filter_upwards [htail] with s hs
  apply lt_of_le_of_lt _ hs
  apply SchwartzMap.seminorm_le_bound ℂ a b _ (tsum_nonneg fun _ => apply_nonneg _ _)
  intro x
  have Hn := Summable.of_nonneg_of_le (fun i => norm_nonneg (iteratedFDeriv ℝ b (f i) x))
    (hder b x) (h 0 b)
  have H : Summable (fun i => iteratedFDeriv ℝ b (f i) x) := .of_norm Hn
  have hfinite : iteratedFDeriv ℝ b (⇑(∑ i ∈ s, f i)) x =
      ∑ i ∈ s, iteratedFDeriv ℝ b (f i) x := by
    have heq : (⇑(∑ i ∈ s, f i) : Euclidean d → ℂ) =
        ∑ i ∈ s, (⇑(f i) : Euclidean d → ℂ) := by
      ext y
      simp [sum_apply]
    rw [heq]
    exact iteratedFDeriv_sum_apply (fun i _ => (f i).contDiffAt b)
  change ‖x‖ ^ a * ‖iteratedFDeriv ℝ b
    ((⇑(∑ i ∈ s, f i)) - (⇑g)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((∑ i ∈ s, f i).contDiffAt b) (g.contDiffAt b), hfinite]
  change ‖x‖ ^ a * ‖(∑ i ∈ s, iteratedFDeriv ℝ b (f i) x) -
    iteratedFDeriv ℝ b (fun y => ∑' i, f i y) x‖ ≤ _
  rw [hsumder, ← H.sum_add_tsum_subtype_compl s, sub_add_cancel_left, norm_neg]
  calc
    _ ≤ ‖x‖ ^ a * ∑' i : {i // i ∉ s}, ‖iteratedFDeriv ℝ b (f i) x‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (Hn.subtype _)) (by positivity)
    _ = ∑' i : {i // i ∉ s}, ‖x‖ ^ a * ‖iteratedFDeriv ℝ b (f i) x‖ := tsum_mul_left.symm
    _ ≤ _ := ((Hn.subtype _).mul_left _).tsum_le_tsum
      (fun i => SchwartzMap.le_seminorm ℂ a b (f i) x) ((h a b).subtype _)

private theorem testPairing_eq_inner {d : ℕ} (v w : Schwartz d)
    (hw : ∀ x, (w x).im = 0) :
    waveletTestPairing v w = inner ℂ (w.toLp 2) (v.toLp 2) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp w 2 volume, SchwartzMap.coeFn_toLp v 2 volume]
    with x hxw hxv
  rw [hxw, hxv, RCLike.inner_apply', Complex.conj_eq_iff_im.mpr (hw x), mul_comm]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Summability in the Schwartz seminorms and the Hilbert basis identity identify
the limit of the test expansion in the Schwartz topology. -/
theorem hasSum_test_of_hilbertBasis {d : ℕ} {ι : Type*}
    (w : ι → Schwartz d) (B : HilbertBasis ι ℂ (EuclideanL2 d))
    (hB : ∀ i, B i = (w i).toLp 2) (hw : ∀ i x, (w i x).im = 0)
    (v : Schwartz d) (h : ∀ a b : ℕ, Summable
      (fun i => SchwartzMap.seminorm ℂ a b (waveletTestPairing v (w i) • w i))) :
    HasSum (fun i => waveletTestPairing v (w i) • w i) v := by
  rcases summable_schwartz_of_seminorm _ h with ⟨g, hg⟩
  let L : Schwartz d →L[ℂ] EuclideanL2 d := SchwartzMap.toLpCLM ℂ ℂ 2 volume
  have hLp : HasSum (fun i => waveletTestPairing v (w i) • (w i).toLp 2) (g.toLp 2) := by
    have hm := L.hasSum hg
    change HasSum (fun i => waveletTestPairing v (w i) • L (w i)) (L g)
    simpa only [map_smul] using hm
  have hL2 : HasSum (fun i => waveletTestPairing v (w i) • (w i).toLp 2) (v.toLp 2) := by
    refine (B.hasSum_repr (v.toLp 2)).congr_fun fun i => ?_
    rw [B.repr_apply_apply, hB, testPairing_eq_inner v (w i) (hw i)]
  have hgv : g = v := SchwartzMap.injective_toLp 2 volume
    (hLp.unique hL2)
  exact hgv ▸ hg

theorem homogeneousTest_hasSum :
    Specs.FourierAN06.Scales.homogeneousTestHasSumType := by
  intro d φ ψ U V hd h v
  obtain ⟨B, hB⟩ := h.homogeneous_basis
  have hb : ∀ i : HomogeneousIndex d, B i = (homogeneousWavelet U i).toLp 2 := by
    rintro ⟨j, ε, k⟩
    exact hB j ε k
  have hv := hasSum_test_of_hilbertBasis (homogeneousWavelet U) B hb
    (homogeneousWavelet_real h) (v : Schwartz d) (homogeneousTest_seminorm_summable hd h v)
  rw [HasSum, tendsto_subtype_rng]
  simpa only [HasSum, Submodule.coe_sum, Submodule.coe_smul,
    Specs.FourierAN06.Scales.homogeneousMomentWavelet] using hv

theorem inhomogeneousTest_hasSum :
    Specs.FourierAN06.Scales.inhomogeneousTestHasSumType := by
  intro d φ ψ U V hd h v
  obtain ⟨B, hB₀, hB₁⟩ := h.inhomogeneous_basis
  have hb : ∀ i : InhomogeneousIndex d, B i = (inhomogeneousWavelet U i).toLp 2
    | .inl k => hB₀ k
    | .inr (j, ε, k) => hB₁ j ε k
  exact hasSum_test_of_hilbertBasis (inhomogeneousWavelet U) B hb
    (inhomogeneousWavelet_real h) v (inhomogeneousTest_seminorm_summable hd h v)

end FourierAN06.Scales
