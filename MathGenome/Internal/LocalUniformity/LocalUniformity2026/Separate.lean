import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Separate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ModelData
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeKernel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology

namespace LocalUniformity.Separate

noncomputable section

open scoped Classical

private def bump : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

private def test (x : ℝ) : ℂ := bump x

private theorem bump_support {x : ℝ} (hx : bump x ≠ 0) :
    x ∈ Ioo (1 / 2 : ℝ) 3 := by
  have h : x ∈ Function.support (bump : ℝ → ℝ) := hx
  rw [bump.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h
  change -(3 / 4 : ℝ) < x - 3 / 2 ∧ x - 3 / 2 < 3 / 4 at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem test_smooth : ContDiff ℝ ∞ test :=
  Complex.ofRealCLM.contDiff.comp bump.contDiff

private theorem test_support : tsupport test ⊆ Ioo (1 / 2 : ℝ) 3 := by
  have h : Function.support test = Function.support (bump : ℝ → ℝ) := by
    ext x
    simp [test]
  change closure (Function.support test) ⊆ _
  rw [h]
  change tsupport (bump : ℝ → ℝ) ⊆ _
  rw [bump.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
  change -(3 / 4 : ℝ) ≤ x - 3 / 2 ∧ x - 3 / 2 ≤ 3 / 4 at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem test_compact : HasCompactSupport test := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (K := Icc (1 / 2 : ℝ) 3)
  exact fun x hx => Ioo_subset_Icc_self (test_support (subset_closure hx))

private def mass : ℝ := ∫ x : ℝ, bump x

private theorem bump_integrable : Integrable (bump : ℝ → ℝ) :=
  bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport

private theorem mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_nonzero bump.continuous bump_integrable
    (fun _ => bump.nonneg) (x := (3 / 2 : ℝ))
    (by rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)]; norm_num)

private theorem mellin_one : GinvSpec.mellinTransform test 1 = (mass : ℂ) := by
  simp only [GinvSpec.mellinTransform, mellin, sub_self, Complex.cpow_zero, one_smul]
  unfold test mass
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_complex_ofReal]
  intro x hx
  by_contra hn
  exact hx ((show (0 : ℝ) < 1 / 2 by norm_num).trans (bump_support (by simpa using hn)).1)

private def phase (w P : ℝ) : ℂ :=
  Complex.exp ((Real.log P * w : ℝ) * Complex.I)

private theorem pole_div {q : ℕ} (χ : DirichletCharacter ℂ q) (P w : ℝ) (hP : 0 < P) :
    PrimeKernelSpec.poleTerm test χ P w / (P : ℂ) =
      (if χ = 1 then (1 : ℂ) else 0) * phase w P *
        GinvSpec.mellinTransform test (1 + (w : ℂ) * Complex.I) := by
  classical
  rw [PrimeKernelSpec.poleTerm, Complex.cpow_add _ _ (by exact_mod_cast hP.ne'),
    Complex.cpow_one]
  have hphase : (P : ℂ) ^ ((w : ℂ) * Complex.I) = phase w P := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hP.ne'),
      ← Complex.ofReal_log hP.le]
    simp only [phase, Complex.ofReal_mul]
    congr 1
    ring
  rw [hphase]
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  field_simp

-- A displacement of π / w in log-scale reverses the normalized pole term.
private theorem pole_cancel {q : ℕ} (χ : DirichletCharacter ℂ q) (u w : ℝ)
    (hw : w ≠ 0) :
    PrimeKernelSpec.poleTerm test χ (Real.exp u) w / (Real.exp u : ℂ) +
    PrimeKernelSpec.poleTerm test χ (Real.exp (u + Real.pi / w)) w /
      (Real.exp (u + Real.pi / w) : ℂ) = 0 := by
  rw [pole_div χ _ _ (Real.exp_pos _), pole_div χ _ _ (Real.exp_pos _)]
  have h : phase w (Real.exp (u + Real.pi / w)) = - phase w (Real.exp u) := by
    have hmul : (u + Real.pi / w) * w = u * w + Real.pi := by field_simp
    simp only [phase, Real.log_exp, hmul, Complex.ofReal_add, add_mul,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one]
  rw [h]
  ring

private theorem twist_mul_conj (s t : ℝ) (n : ℕ) :
    archimedeanTwist s n * conjugate (archimedeanTwist t n) =
      archimedeanTwist (s - t) n := by
  simp only [archimedeanTwist, conjugate, RCLike.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

private theorem twist_neg (t : ℝ) (n : ℕ) :
    archimedeanTwist (-t) n = conjugate (archimedeanTwist t n) := by
  simpa [archimedeanTwist] using (twist_mul_conj 0 t n).symm

private theorem twist_norm (v : ℝ) (p : ℕ) : ‖archimedeanTwist v p‖ = 1 := by
  simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, Real.exp_zero]

private theorem unit_twist {q p : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (hp : p.Prime) (hq : q < p) : ‖characterTwist ψ v p‖ = 1 := by
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_le_of_lt hq) (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) h))
  have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
  rw [characterTwist, norm_mul, twist_norm, mul_one]
  exact ψ.unit_norm_eq_one hu.unit

private theorem rough_as_distance (X R : ℝ) (f : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) :
    roughDistanceSq X R f ψ v =
      ∑ p ∈ (primesUpTo X).filter (fun p : ℕ => R < (p : ℝ)),
        (1 - (f p * conjugate (characterTwist ψ v p)).re) / (p : ℝ) := by
  unfold roughDistanceSq
  apply Finset.sum_congr rfl
  intro p _
  simp only [twist_neg, characterTwist, conjugate, RCLike.star_def, map_mul, mul_assoc]

private theorem point_triangle (u v w : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ ≤ 1) :
    1 - (u * conjugate v).re ≤
      2 * ((1 - (w * conjugate u).re) + (1 - (w * conjugate v).re)) := by
  have hp : 0 ≤ Complex.normSq (u + v - 2 * w) := Complex.normSq_nonneg _
  have hU : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hu, one_pow]
  have hV : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hv, one_pow]
  have hW : w.re * w.re + w.im * w.im ≤ 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    nlinarith [norm_nonneg w]
  simp only [conjugate, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [Complex.normSq_apply] at hp
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im] at hp
  norm_num at hp
  nlinarith only [hU, hV, hW, hp]

private theorem rough_triangle (X R : ℝ) {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂) (v₁ v₂ : ℝ)
    (hq₁ : (q₁ : ℝ) ≤ R) (hq₂ : (q₂ : ℝ) ≤ R)
    (f : ArithmeticSequence) (hf : OneBounded f) :
    roughDistanceSq X R (characterTwist ψ₁ v₁) ψ₂ v₂ ≤
      2 * (roughDistanceSq X R f ψ₁ v₁ + roughDistanceSq X R f ψ₂ v₂) := by
  simp only [rough_as_distance, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hr := (Finset.mem_filter.mp hp).2
  have hp' := ((mem_primesUpTo X p).mp (Finset.mem_filter.mp hp).1).1
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (point_triangle _ _ _ (unit_twist ψ₁ v₁ hp' (by exact_mod_cast hq₁.trans_lt hr))
      (unit_twist ψ₂ v₂ hp' (by exact_mod_cast hq₂.trans_lt hr)) (hf p hp'.pos))
    (Nat.cast_nonneg p)

-- Both smoothing windows fit inside the same prime block, and the blocks are disjoint.
private def block (n : ℕ) : Finset ℕ :=
  (primesUpTo (Real.exp (20 * ((n : ℝ) + 1)))).filter
    (fun p : ℕ => Real.exp (20 * (n : ℝ)) < (p : ℝ))

private theorem mem_block {n p : ℕ} :
    p ∈ block n ↔ p.Prime ∧
      Real.exp (20 * (n : ℝ)) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (20 * ((n : ℝ) + 1)) := by
  simp only [block, Finset.mem_filter, mem_primesUpTo _ p]
  tauto

private def deficit {q : ℕ} (χ : DirichletCharacter ℂ q) (w : ℝ) (p : ℕ) : ℝ :=
  1 - (χ p * (p : ℂ) ^ ((w : ℂ) * Complex.I)).re

private theorem twist_cpow {p : ℕ} (hp : 0 < (p : ℝ)) (w : ℝ) :
    archimedeanTwist w p = (p : ℂ) ^ ((w : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hp.le]
  unfold archimedeanTwist
  congr 1
  ring

private theorem deficit_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w : ℝ) {p : ℕ} (hp : p.Prime) : 0 ≤ deficit χ w p := by
  rw [deficit, ← twist_cpow (by exact_mod_cast hp.pos)]
  apply sub_nonneg.mpr
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, twist_norm, mul_one]
  exact χ.norm_le_one _

private theorem block_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (w u : ℝ) (n : ℕ)
    (hu : |u - (20 * (n : ℝ) + 10)| ≤ 4) :
    PrimeKernelSpec.primeSum test χ (Real.exp u) w =
      ∑ p ∈ block n, test ((p : ℝ) / Real.exp u) * (Real.log p : ℂ) * χ p *
        (p : ℂ) ^ ((w : ℂ) * Complex.I) := by
  have hlow : Real.exp (20 * (n : ℝ)) ≤ Real.exp u / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have he : (2 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
    calc _ ≤ Real.exp (20 * (n : ℝ)) * Real.exp 6 := by gcongr
         _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hu).1])
  have hhigh : 3 * Real.exp u ≤ Real.exp (20 * ((n : ℝ) + 1)) := by
    have he : (3 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
    calc _ ≤ Real.exp 6 * Real.exp u := by gcongr
         _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hu).2])
  unfold PrimeKernelSpec.primeSum
  rw [tsum_eq_sum (s := block n)]
  · exact Finset.sum_congr rfl (fun p hp => ite_eq_left (mem_block.mp hp).1)
  · intro p hp
    by_cases hpp : p.Prime
    · rw [ite_eq_left hpp]
      have hz : bump ((p : ℝ) / Real.exp u) = 0 := by
        by_contra hne
        have hs := bump_support hne
        refine hp (mem_block.mpr ⟨hpp, ?_, ?_⟩)
        · have h := (lt_div_iff₀ (Real.exp_pos u)).mp hs.1
          exact hlow.trans_lt (by linarith)
        · have h := (div_lt_iff₀ (Real.exp_pos u)).mp hs.2
          exact (h.le.trans hhigh)
      simp [test, hz]
    · simp [hpp]

private theorem normalized_difference {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w u : ℝ) (n : ℕ)
    (hu : |u - (20 * (n : ℝ) + 10)| ≤ 4) :
    (PrimeKernelSpec.primeSum test (1 : DirichletCharacter ℂ 1) (Real.exp u) 0 /
        (Real.exp u : ℂ) -
      PrimeKernelSpec.primeSum test χ (Real.exp u) w / (Real.exp u : ℂ)).re ≤
      60 * ((n : ℝ) + 1) * ∑ p ∈ block n, deficit χ w p / (p : ℝ) := by
  rw [block_sum _ _ _ _ hu, block_sum _ _ _ _ hu, ← sub_div, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  rw [Complex.re_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpp, _, hpmax⟩ := mem_block.mp hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
  have hre : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 := by
    rw [Subsingleton.elim (p : ZMod 1) 1, map_one]
  simp only [hre, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one]
  have hre' : ∀ z : ℂ, (((test ((p : ℝ) / Real.exp u) * (Real.log p : ℂ) -
      test ((p : ℝ) / Real.exp u) * (Real.log p : ℂ) * z) /
      (Real.exp u : ℂ))).re =
      bump ((p : ℝ) / Real.exp u) * Real.log p / Real.exp u * (1 - z.re) := by
    intro z
    rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    simp only [test, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero,
      div_eq_mul_inv]
    ring
  rw [mul_assoc (test _ * _), hre']
  change _ * deficit χ w p ≤ _
  have hlog : Real.log p ≤ 20 * ((n : ℝ) + 1) := by
    simpa using Real.log_le_log hp0 hpmax
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
  have hB : bump ((p : ℝ) / Real.exp u) * Real.log p * (p : ℝ) ≤
      (60 * ((n : ℝ) + 1)) * Real.exp u := by
    by_cases hb : bump ((p : ℝ) / Real.exp u) = 0
    · rw [hb, zero_mul, zero_mul]; positivity
    have hpP := (div_lt_iff₀ (Real.exp_pos u)).mp (bump_support hb).2
    have hle := mul_le_mul (mul_le_mul (bump.le_one (x := (p : ℝ) / Real.exp u)) hlog hlog0 (by norm_num)) hpP.le hp0.le
      (by positivity : 0 ≤ (1 : ℝ) * (20 * ((n : ℝ) + 1)))
    nlinarith only [hle]
  have hcoef : bump ((p : ℝ) / Real.exp u) * Real.log p / Real.exp u ≤
      (60 * ((n : ℝ) + 1)) / (p : ℝ) := by
    apply (div_le_div_iff₀ (Real.exp_pos u) hp0).mpr
    exact hB
  convert mul_le_mul_of_nonneg_right hcoef (deficit_nonneg χ w hpp) using 1
  ring

private theorem prime_error_normalized (C ρ : ℝ) {P : ℝ} (hP : 0 < P) (q : ℕ) (w : ℝ) :
    C * (P ^ (1 - ρ) * Real.log (2 * q * (3 + |w|)) +
          Real.sqrt P * Real.log (2 * P) ^ 2) / P =
      C * (P ^ (-ρ) * Real.log (2 * q * (3 + |w|)) +
          (Real.log (2 * P) * P ^ (-(1 / 4 : ℝ))) ^ 2) := by
  have h₁ : P ^ (1 - ρ) = P * P ^ (-ρ) := by
    rw [sub_eq_add_neg, Real.rpow_add hP, Real.rpow_one]
  have h₂ : Real.sqrt P = P * (P ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hP.le _ 2]
    nth_rw 2 [← Real.rpow_one P]
    rw [← Real.rpow_add hP]
    norm_num
  rw [h₁, h₂]
  field_simp

private theorem norm_error {q : ℕ} [NeZero q] (C ρ : ℝ)
    (χ : DirichletCharacter ℂ q) (P w : ℝ) (hP : 0 < P)
    (h : ‖PrimeKernelSpec.primeSum test χ P w - PrimeKernelSpec.poleTerm test χ P w‖ ≤
      C * (P ^ (1 - ρ) * Real.log (2 * q * (3 + |w|)) +
        Real.sqrt P * Real.log (2 * P) ^ 2)) :
    ‖PrimeKernelSpec.primeSum test χ P w / (P : ℂ) -
        PrimeKernelSpec.poleTerm test χ P w / (P : ℂ)‖ ≤
      C * (P ^ (-ρ) * Real.log (2 * q * (3 + |w|)) +
        (Real.log (2 * P) * P ^ (-(1 / 4 : ℝ))) ^ 2) := by
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP,
    ← prime_error_normalized C ρ hP q w]
  exact div_le_div_of_nonneg_right h hP.le

private def normalizedSum {q : ℕ} (χ : DirichletCharacter ℂ q) (w u : ℝ) : ℂ :=
  PrimeKernelSpec.primeSum test χ (Real.exp u) w / (Real.exp u : ℂ)

private def normalizedPole {q : ℕ} (χ : DirichletCharacter ℂ q) (w u : ℝ) : ℂ :=
  PrimeKernelSpec.poleTerm test χ (Real.exp u) w / (Real.exp u : ℂ)

private theorem block_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w : ℝ) (n : ℕ) (hsep : χ ≠ 1 ∨ 1 ≤ |w|)
    (h₀ : ∀ u : ℝ, |u - (20 * (n : ℝ) + 10)| ≤ 4 →
      ‖normalizedSum (1 : DirichletCharacter ℂ 1) 0 u -
        normalizedPole (1 : DirichletCharacter ℂ 1) 0 u‖ ≤ mass / 4)
    (hχ : ∀ u : ℝ, |u - (20 * (n : ℝ) + 10)| ≤ 4 →
      ‖normalizedSum χ w u - normalizedPole χ w u‖ ≤ mass / 4) :
    mass / 120 * ((n : ℝ) + 1)⁻¹ ≤
      ∑ p ∈ block n, deficit χ w p / (p : ℝ) := by
  classical
  let u : ℝ := 20 * (n : ℝ) + 10
  have hu : |u - (20 * (n : ℝ) + 10)| ≤ 4 := by simp [u]
  obtain ⟨v, hv, hcancel⟩ :
      ∃ v : ℝ, |v - (20 * (n : ℝ) + 10)| ≤ 4 ∧
        normalizedPole χ w u + normalizedPole χ w v = 0 := by
    rcases hsep with hne | hw
    · refine ⟨u, hu, ?_⟩
      simp [normalizedPole, PrimeKernelSpec.poleTerm, hne]
    · refine ⟨u + Real.pi / w, ?_, pole_cancel χ u w ?_⟩
      · have hp := Real.pi_pos
        simp only [← show u = 20 * (n : ℝ) + 10 from rfl, add_sub_cancel_left,
          abs_div, abs_of_pos hp]
        apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hw)).mpr
        linarith [Real.pi_lt_four]
      · intro hw0
        norm_num [hw0] at hw
  have hpole (t : ℝ) : normalizedPole (1 : DirichletCharacter ℂ 1) 0 t = (mass : ℂ) := by
    unfold normalizedPole
    rw [pole_div _ _ _ (Real.exp_pos _)]
    simp [phase, mellin_one]
  have hlow (t : ℝ) (ht : |t - (20 * (n : ℝ) + 10)| ≤ 4) :
      mass / 2 - (normalizedPole χ w t).re ≤
        (normalizedSum (1 : DirichletCharacter ℂ 1) 0 t - normalizedSum χ w t).re := by
    have hb := (Complex.re_le_norm _).trans (hχ t ht)
    have ha' := ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (h₀ t ht)
    simp only [hpole, Complex.sub_re, Complex.ofReal_re] at ha' hb ⊢
    linarith
  have hh := congrArg Complex.re hcancel
  simp only [Complex.add_re, Complex.zero_re] at hh
  have hsum := add_le_add ((hlow u hu).trans (normalized_difference χ w u n hu))
    ((hlow v hv).trans (normalized_difference χ w v n hv))
  have h : mass ≤ 120 * ((n : ℝ) + 1) * (∑ p ∈ block n, deficit χ w p / (p : ℝ)) := by
    linarith
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 120)).mpr
  linarith

private theorem kernel_small (C ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ P : ℝ in atTop,
      C * (P ^ (-(ρ / 2)) + (Real.log (2 * P) * P ^ (-(1 / 4 : ℝ))) ^ 2) < mass / 4 := by
  have ha := tendsto_rpow_neg_atTop (show 0 < ρ / 2 by positivity)
  have hb := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  have hc : Tendsto (fun P : ℝ => Real.log P * P ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    apply (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rw [Real.rpow_neg hP.le, div_eq_mul_inv]
  have hd := (tendsto_const_nhds (x := Real.log 2)).mul hb |>.add hc
  have he : Tendsto (fun P : ℝ => Real.log (2 * P) * P ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    apply (show Tendsto (fun P : ℝ =>
      Real.log 2 * P ^ (-(1 / 4 : ℝ)) + Real.log P * P ^ (-(1 / 4 : ℝ))) atTop (𝓝 0)
      from by simpa only [mul_zero, add_zero] using hd).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rw [Real.log_mul (by norm_num) hP.ne', add_mul]
  have hf := tendsto_const_nhds (x := C) |>.mul (ha.add (he.pow 2))
  have hg : Tendsto (fun P : ℝ =>
      C * (P ^ (-(ρ / 2)) + (Real.log (2 * P) * P ^ (-(1 / 4 : ℝ))) ^ 2)) atTop (𝓝 0) := by
    simpa using hf
  exact hg.eventually_lt_const (by linarith [mass_pos])

private theorem kernel_log_bound (X : ℝ) {q : ℕ} [NeZero q] (w : ℝ)
    (hq : (q : ℝ) ≤ modelCutoff X) (hw : |w| ≤ 2 * modelHeight X)
    (hL : 10 ≤ modelLog X) (hX : 0 < X) : Real.log (2 * q * (3 + |w|)) ≤ modelLog X ^ 4 := by
  let L := modelLog X
  let l := modelLogLog X
  have hL0 : 0 < L := by linarith
  have hl : 0 ≤ l := Real.log_nonneg (by linarith : 1 ≤ L)
  have hlL : l ≤ L := by
    have := Real.log_le_sub_one_of_pos hL0
    unfold l modelLogLog
    linarith
  have hheight : modelHeight X = Real.exp (L * l) := Real.rpow_def_of_pos hX _
  have hh1 : 1 ≤ modelHeight X := by rw [hheight, ← Real.exp_zero]; gcongr; positivity
  have hR : modelCutoff X = Real.exp (l ^ 2) := rfl
  have hR0 : 0 < modelCutoff X := Real.exp_pos _
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  calc
    _ ≤ Real.log (10 * modelCutoff X * modelHeight X) := by
      apply Real.log_le_log (by positivity)
      have hb : (3 : ℝ) + |w| ≤ 5 * modelHeight X := by linarith
      calc
        _ ≤ (2 * modelCutoff X) * (5 * modelHeight X) := by gcongr
        _ = _ := by ring
    _ = Real.log 10 + l ^ 2 + L * l := by
      rw [hR, hheight, Real.log_mul (by positivity) (Real.exp_ne_zero _),
        Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
    _ ≤ L ^ 4 := by
      have h10 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
      have hll : l ^ 2 ≤ L ^ 2 := by gcongr
      have hlm : L * l ≤ L * L := by gcongr
      have ha : 10 * L ≤ L ^ 2 := by nlinarith only [mul_nonneg hL0.le (show 0 ≤ L - 10 by linarith)]
      have hb : 10 * L ^ 2 ≤ L ^ 4 := by
        nlinarith only [mul_nonneg (sq_nonneg L) (show 0 ≤ L ^ 2 - 10 by nlinarith)]
      nlinarith only [h10, hll, hlm, ha, hb, hL, sq_nonneg L]

-- Using logarithmic scales from about √(log X) to log X retains harmonic mass ≫ log log X.
private theorem block_indices (X : ℝ) (hX : 0 < X)
    (hl : 1000 ≤ modelLogLog X) (hL0 : 0 < modelLog X) :
    let L := modelLog X
    let A := ⌊Real.sqrt L⌋₊
    let B := ⌊L / 20⌋₊
    A ≤ B ∧
    (∀ n ∈ Finset.Ico A B, modelCutoff X ≤ Real.exp (20 * (n : ℝ)) ∧
      Real.exp (20 * ((n : ℝ) + 1)) ≤ X) ∧
    modelLogLog X / 4 ≤ ∑ n ∈ Finset.Ico A B, ((n : ℝ) + 1)⁻¹ := by
  dsimp only
  let L := modelLog X
  let l := modelLogLog X
  let A := ⌊Real.sqrt L⌋₊
  let B := ⌊L / 20⌋₊
  have hL : 400 ≤ L := by
    have hh := Real.add_one_le_exp l
    rw [show Real.exp l = L from Real.exp_log hL0] at hh
    linarith
  have hL0 : 0 < L := hL0
  have hs : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
  have hs1 : 20 ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) hL0.le).2 (by norm_num; exact hL)
  have hAB : A ≤ B := by
    apply Nat.floor_mono
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 20)).mpr
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hs1) (le_trans (by norm_num) hs1)]
  refine ⟨hAB, ?_, ?_⟩
  · intro n hn
    have ha : Real.sqrt L < (n : ℝ) + 1 := by
      have h := Nat.lt_floor_add_one (Real.sqrt L)
      have hn' : (A : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      linarith
    have hlt : l ^ 2 ≤ Real.sqrt L := by
      have ht := Real.pow_div_factorial_le_exp (l / 2) (show 0 ≤ l / 2 by linarith) 3
      have he : Real.exp (l / 2) = Real.sqrt L := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hL0]
        congr 1
        change l / 2 = l * (1 / 2)
        ring
      rw [he] at ht
      norm_num [Nat.factorial] at ht
      nlinarith only [ht, mul_nonneg (sq_nonneg l) (show 0 ≤ l - 48 by linarith)]
    refine ⟨Real.exp_le_exp.mpr ?_, ?_⟩
    · change l ^ 2 ≤ 20 * (n : ℝ)
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith
    · have hb : (n : ℝ) + 1 ≤ L / 20 := by
        have hh : (n : ℝ) + 1 ≤ (B : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_Ico.mp hn).2
        exact hh.trans (Nat.floor_le (by positivity))
      rw [← Real.exp_log hX]
      apply Real.exp_le_exp.mpr
      change 20 * ((n : ℝ) + 1) ≤ L
      linarith
  · rw [Finset.sum_Ico_eq_sub _ hAB]
    have hcast (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹ = (harmonic n : ℝ) := by
      simp [harmonic]
    rw [hcast, hcast]
    have ha := harmonic_floor_le_one_add_log (Real.sqrt L) (by linarith)
    have hb := log_le_harmonic_floor (L / 20) (by positivity)
    rw [Real.log_sqrt hL0.le] at ha
    rw [Real.log_div hL0.ne' (by norm_num)] at hb
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20)
    change l / 4 ≤ (harmonic B : ℝ) - (harmonic A : ℝ)
    change (harmonic A : ℝ) ≤ 1 + l / 2 at ha
    change l - Real.log 20 ≤ (harmonic B : ℝ) at hb
    linarith

private theorem block_disjoint : Pairwise (fun i j => Disjoint (block i) (block j)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro p hi hj
  obtain ⟨_, hil, hiu⟩ := mem_block.mp hi
  obtain ⟨_, hjl, hju⟩ := mem_block.mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    exact (not_lt_of_ge hiu) (hjl.trans_le' (Real.exp_le_exp.mpr (by linarith)))
  · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    exact (not_lt_of_ge hju) (hil.trans_le' (Real.exp_le_exp.mpr (by linarith)))

private theorem common_character_eq {q₁ q₂ Q : ℕ} [NeZero Q]
    (d₁ : q₁ ∣ Q) (d₂ : q₂ ∣ Q)
    (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂)
    (h₁ : ψ₁.IsPrimitive) (h₂ : ψ₂.IsPrimitive)
    (h : ψ₁.changeLevel d₁ * (ψ₂.changeLevel d₂)⁻¹ = 1) :
    (⟨q₁, ψ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨q₂, ψ₂⟩ := by
  have he := mul_inv_eq_one.mp h
  have hq : q₁ = q₂ := by
    have hc := congrArg DirichletCharacter.conductor he
    rwa [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
      h₁, h₂] at hc
  subst q₂
  exact congrArg (Sigma.mk q₁) (DirichletCharacter.changeLevel_injective d₁ he)

private theorem rough_as_deficit (X R : ℝ) {q₁ q₂ Q : ℕ}
    [NeZero q₁] [NeZero q₂] [NeZero Q]
    (d₁ : q₁ ∣ Q) (d₂ : q₂ ∣ Q)
    (ψ₁ : DirichletCharacter ℂ q₁) (ψ₂ : DirichletCharacter ℂ q₂) (v₁ v₂ : ℝ)
    (hQ : (Q : ℝ) ≤ R) :
    roughDistanceSq X R (characterTwist ψ₁ v₁) ψ₂ v₂ =
      ∑ p ∈ (primesUpTo X).filter (fun p : ℕ => R < (p : ℝ)),
        deficit (ψ₁.changeLevel d₁ * (ψ₂.changeLevel d₂)⁻¹) (v₁ - v₂) p / (p : ℝ) := by
  rw [rough_as_distance]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpx, hpR⟩ := Finset.mem_filter.mp hp
  have hpp := ((mem_primesUpTo X p).mp hpx).1
  have hQp : Q < p := by exact_mod_cast hQ.trans_lt hpR
  have hcop : p.Coprime Q := hpp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_le_of_lt hQp) (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) h))
  have hz₁ : ψ₁.changeLevel d₁ (p : ZMod Q) = ψ₁ (p : ZMod q₁) := by
    simpa only [Int.cast_natCast] using ψ₁.changeLevel_eq_cast_of_dvd' d₁
      (Nat.isCoprime_iff_coprime.mpr hcop)
  have hz₂ : ψ₂.changeLevel d₂ (p : ZMod Q) = ψ₂ (p : ZMod q₂) := by
    simpa only [Int.cast_natCast] using ψ₂.changeLevel_eq_cast_of_dvd' d₂
      (Nat.isCoprime_iff_coprime.mpr hcop)
  have he :
      characterTwist ψ₁ v₁ p * conjugate (characterTwist ψ₂ v₂ p) =
        (ψ₁.changeLevel d₁ * (ψ₂.changeLevel d₂)⁻¹) (p : ZMod Q) *
          (p : ℂ) ^ ((↑(v₁ - v₂) : ℂ) * Complex.I) := by
    rw [MulChar.mul_apply, ← MulChar.star_apply', hz₁, hz₂, ← twist_cpow (by exact_mod_cast hpp.pos)]
    simp only [characterTwist, characterSequence, conjugate, RCLike.star_def, map_mul]
    have ht := twist_mul_conj v₁ v₂ p
    exact calc
      _ = (ψ₁ p * star (ψ₂ p)) *
          (archimedeanTwist v₁ p * conjugate (archimedeanTwist v₂ p)) := by
            unfold conjugate
            simp only [RCLike.star_def]
            ring
      _ = _ := by rw [ht]; rfl
  rw [he, deficit]

private theorem separation_from_prime_kernel
    (kernel : PrimeKernelSpec.smoothedEstimateStatement) :
    SeparateSpec.separationStatement := by
  let ρ := WidthSpec.rho0 WidthSpec.delta
  have hΔ : 0 < WidthSpec.delta := by norm_num [WidthSpec.delta]
  have hρ : 0 < ρ := by norm_num [ρ, WidthSpec.rho0, WidthSpec.delta]
  obtain ⟨C, hC, hkernel⟩ := kernel WidthSpec.delta hΔ le_rfl test
    test_smooth test_compact test_support
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (kernel_small C ρ hρ)
  let γ := min (1 / 200 : ℝ) (mass / 9600)
  have hγ : 0 < γ := lt_min (by norm_num) (by linarith [mass_pos])
  refine ⟨γ, hγ, ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (by norm_num)
  have hlog := Real.tendsto_log_atTop
  have hloglog := hlog.comp hlog
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlog.eventually_ge_atTop (max 10 P₀),
    hloglog.eventually_ge_atTop 1000, ModelData.cutoff_eventually_gt 1,
    ModelData.cutoff_eventually_gt (8 / ρ)] with X hX hL hl hR₁ hR₂
  change 1000 ≤ modelLogLog X at hl
  change max 10 P₀ ≤ modelLog X at hL
  have hL10 := (le_max_left 10 P₀).trans hL
  have hL0 : 0 < modelLog X := by linarith
  change modelLog X ^ (1 : ℝ) < modelCutoff X at hR₁
  have hR : modelLog X < modelCutoff X := by simpa only [Real.rpow_one] using hR₁
  have hR_two : (2 : ℝ) ≤ modelCutoff X :=
    (show (2 : ℝ) ≤ 10 by norm_num).trans (hL10.trans hR.le)
  have hheight : 0 ≤ modelHeight X := Real.rpow_nonneg hX.le _
  have herr (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (w u : ℝ)
      (hq : (q : ℝ) ≤ modelCutoff X) (hw : |w| ≤ 2 * modelHeight X)
      (hu : modelCutoff X ≤ Real.exp u) :
      ‖normalizedSum χ w u - normalizedPole χ w u‖ ≤ mass / 4 := by
    let P := Real.exp u
    have hP : 0 < P := Real.exp_pos _
    have hP2 : 2 ≤ P := hR_two.trans hu
    have hP' : P₀ ≤ P := (le_max_right 10 P₀).trans (hL.trans (hR.le.trans hu))
    have hlarge : modelLog X ^ 4 ≤ P ^ (ρ / 2) := by
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _)
        (hR₂.le.trans hu) (show 0 ≤ ρ / 2 by positivity)
      rw [← Real.rpow_mul hL0.le, show 8 / ρ * (ρ / 2) = 4 by field_simp; norm_num,
        show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at hh
      exact hh
    have hlarg := (kernel_log_bound X w hq hw hL10 hX).trans hlarge
    have hterm : P ^ (-ρ) * Real.log (2 * q * (3 + |w|)) ≤ P ^ (-(ρ / 2)) := by
      calc
        _ ≤ P ^ (-ρ) * P ^ (ρ / 2) := mul_le_mul_of_nonneg_left hlarg (by positivity)
        _ = _ := by rw [← Real.rpow_add hP]; congr 1; ring
    calc
      _ ≤ C * (P ^ (-ρ) * Real.log (2 * q * (3 + |w|)) +
          (Real.log (2 * P) * P ^ (-(1 / 4 : ℝ))) ^ 2) :=
        norm_error C ρ χ P w hP (hkernel q χ P w hP2)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add_left hterm _) hC).trans
        (hP₀ P hP').le
  intro q₁ q₂ _ _ ψ₁ ψ₂ hp₁ hp₂ hq₁ hq₂ v₁ v₂ hv₁ hv₂
  rw [hp₁] at hq₁
  rw [hp₂] at hq₂
  let Q := q₁ * q₂
  let _ : NeZero Q := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let d₁ : q₁ ∣ Q := Nat.dvd_mul_right _ _
  let d₂ : q₂ ∣ Q := Nat.dvd_mul_left _ _
  let χ := ψ₁.changeLevel d₁ * (ψ₂.changeLevel d₂)⁻¹
  let w := v₁ - v₂
  have hQ : (Q : ℝ) ≤ modelCutoff X := by
    rw [show (Q : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) by simp [Q], ← Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 2).trans hR_two)]
    rw [sq]
    exact mul_le_mul hq₁ hq₂ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hv : |w| ≤ 2 * modelHeight X := (abs_sub _ _).trans (by linarith)
  have hlower : ((⟨q₁, ψ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠ ⟨q₂, ψ₂⟩ ∨
      1 ≤ |w|) →
      20 * γ * modelLogLog X ≤ roughDistanceSq X (modelCutoff X) (characterTwist ψ₁ v₁) ψ₂ v₂ := by
    intro hs
    have hχ : χ ≠ 1 ∨ 1 ≤ |w| :=
      hs.imp_left (fun h hc => h (common_character_eq d₁ d₂ ψ₁ ψ₂ hp₁ hp₂ hc))
    let N := Finset.Ico ⌊Real.sqrt (modelLog X)⌋₊ ⌊modelLog X / 20⌋₊
    obtain ⟨_, hblocks, hharm⟩ := block_indices X hX hl hL0
    have hsubset : N.biUnion block ⊆ (primesUpTo X).filter (fun p : ℕ => modelCutoff X < (p : ℝ)) := by
      intro p hp
      obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hp', hmin, hmax⟩ := mem_block.mp hpn
      exact Finset.mem_filter.mpr ⟨(mem_primesUpTo X p).mpr
        ⟨hp', hmax.trans (hblocks n hn).2⟩, (hblocks n hn).1.trans_lt hmin⟩
    have hblock (n : ℕ) (hn : n ∈ N) : mass / 120 * ((n : ℝ) + 1)⁻¹ ≤
        ∑ p ∈ block n, deficit χ w p / (p : ℝ) := by
      have hu (u : ℝ) (ht : |u - (20 * (n : ℝ) + 10)| ≤ 4) : modelCutoff X ≤ Real.exp u :=
        (hblocks n hn).1.trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).1]))
      apply block_lower χ w n hχ
      · intro u ht
        exact herr 1 1 0 u (by simpa using ((by norm_num : (1 : ℝ) ≤ 2).trans hR_two))
          (by simp [hheight]) (hu u ht)
      · intro u ht
        exact herr Q χ w u hQ hv (hu u ht)
    have hco : 20 * γ ≤ mass / 480 := by
      have := min_le_right (1 / 200 : ℝ) (mass / 9600)
      change γ ≤ mass / 9600 at this
      linarith
    rw [rough_as_deficit X _ d₁ d₂ _ _ _ _ hQ]
    calc
      _ ≤ (mass / 120) * (modelLogLog X / 4) := by
        have := mul_le_mul_of_nonneg_right hco (show 0 ≤ modelLogLog X by linarith)
        linarith
      _ ≤ (mass / 120) * ∑ n ∈ N, ((n : ℝ) + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hharm (by linarith [mass_pos])
      _ ≤ ∑ n ∈ N, ∑ p ∈ block n, deficit χ w p / (p : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hblock
      _ = ∑ p ∈ N.biUnion block, deficit χ w p / (p : ℝ) :=
        (Finset.sum_biUnion (fun i _ j _ hij => block_disjoint hij)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun p hp _ =>
        div_nonneg (deficit_nonneg χ w ((mem_primesUpTo X p).mp (Finset.mem_filter.mp hp).1).1)
          (Nat.cast_nonneg _))
  refine ⟨hlower, ?_⟩
  intro f hf _ hf₁ hf₂
  have hsqrt : Real.sqrt (modelCutoff X) ≤ modelCutoff X :=
    Real.sqrt_le_self_iff.mpr (Or.inr ((by norm_num : (1 : ℝ) ≤ 2).trans hR_two))
  have hq₁' : (q₁ : ℝ) ≤ modelCutoff X := hq₁.trans hsqrt
  have hq₂' : (q₂ : ℝ) ≤ modelCutoff X := hq₂.trans hsqrt
  have htri := rough_triangle X (modelCutoff X) ψ₁ ψ₂ v₁ v₂ hq₁' hq₂' f hf
  have hbad : ¬ ((⟨q₁, ψ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠ ⟨q₂, ψ₂⟩ ∨ 1 ≤ |w|) := by
    intro hs
    have hh := hlower hs
    have hpos : 0 < γ * modelLogLog X :=
      mul_pos hγ (by linarith)
    linarith
  exact ⟨not_ne_iff.mp (fun h => hbad (Or.inl h)), lt_of_not_ge (fun h => hbad (Or.inr h))⟩

/-- Uniform separation of the primitive models and uniqueness of any close pair. -/
theorem separation : SeparateSpec.separationStatement :=
  separation_from_prime_kernel PrimeKernel.smoothedEstimate

end

end LocalUniformity.Separate
