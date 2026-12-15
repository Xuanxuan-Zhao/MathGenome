import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import Mathlib.NumberTheory.MulChar.Lemmas

open scoped BigOperators ContDiff
open LocalUniformity (primesUpTo)
open LocalUniformity.GramSpec (twist)

namespace OrdinaryV89

noncomputable section

namespace KernelDefs

abbrev rho0 := OrdinaryV89.rho0
abbrev thetaCircle := OrdinaryV89.thetaCircle
abbrev delta0 := OrdinaryV89.delta0
abbrev KernelCutoff := OrdinaryV89.KernelCutoff
abbrev GramCutoff := OrdinaryV89.GramCutoff
abbrev gramCutoff := OrdinaryV89.gramCutoff
abbrev primeKernel := @OrdinaryV89.primeKernel
abbrev TwistList := @OrdinaryV89.TwistList
abbrev primeVector := @OrdinaryV89.primeVector
abbrev primeInner := OrdinaryV89.primeInner
abbrev kernelLog := OrdinaryV89.kernelLog
abbrev kernelError := OrdinaryV89.kernelError
abbrev SparseTwistList := OrdinaryV89.SparseTwistList
abbrev primeBand := OrdinaryV89.primeBand
abbrev primeBandCard := OrdinaryV89.primeBandCard
abbrev bandSum := @OrdinaryV89.bandSum
abbrev bandAverage := @OrdinaryV89.bandAverage

end KernelDefs

theorem width_rho : KernelDefsSpec.widthRhoStatement := by
  unfold KernelDefsSpec.widthRhoStatement LocalUniformity.WidthSpec.rho0 delta0 rho0
  norm_num

theorem gramCutoff_valid : KernelDefsSpec.gramCutoffValidStatement := by
  unfold KernelDefsSpec.gramCutoffValidStatement gramCutoff GramCutoff
    LocalUniformity.GramSpec.Cutoff
  refine ⟨ContDiffBump.contDiff _, ContDiffBump.hasCompactSupport _, ?_,
    ContDiffBump.nonneg' _, ?_⟩
  · rw [ContDiffBump.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -(3 / 4 : ℝ) ≤ x - 3 / 2 ∧ x - 3 / 2 ≤ 3 / 4 at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    apply le_of_eq
    symm
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(1 / 2 : ℝ) ≤ x - 3 / 2 ∧ x - 3 / 2 ≤ 1 / 2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem gramCutoff_to_kernel : KernelDefsSpec.gramCutoffToKernelStatement := by
  intro Φ hΦ
  have hs : Function.support (fun x => (Φ x : ℂ)) = Function.support Φ := by
    ext x
    simp [Function.mem_support]
  have ht : tsupport (fun x => (Φ x : ℂ)) = tsupport Φ := congrArg closure hs
  refine ⟨Complex.ofRealCLM.contDiff.comp hΦ.1, ?_, ?_⟩
  · unfold HasCompactSupport
    rw [ht]
    exact hΦ.2.1
  · rw [ht]
    exact hΦ.2.2.1

private theorem mem_primesUpTo {X : ℝ} {p : ℕ} :
    p ∈ primesUpTo X ↔ p.Prime ∧ (p : ℝ) ≤ X := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hpX⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp hpX⟩
  · rintro ⟨hp, hpX⟩
    exact ⟨⟨hp.pos, Nat.le_floor hpX⟩, hp⟩

theorem mem_primeBand : KernelDefsSpec.memPrimeBandStatement := by
  intro P l r p
  simp only [primeBand, LocalUniformity.GramSpec.primeBand, Finset.mem_filter, mem_primesUpTo]
  constructor
  · rintro ⟨⟨hp, _⟩, h⟩
    exact ⟨hp, h⟩
  · rintro ⟨hp, hleft, hright⟩
    refine ⟨⟨hp, ?_⟩, hleft, hright⟩
    cases r
    · exact le_of_lt hright
    · exact hright

theorem primeInner_conj : KernelDefsSpec.primeInnerConjStatement := by
  intro P a w
  simp only [primeInner, star_sum, star_mul, star_star, mul_comm]

theorem primeKernel_finite : KernelDefsSpec.primeKernelFiniteStatement := by
  intro Φ hΦ q _ χ P w hP
  classical
  have hPpos : 0 < P := by linarith
  rw [primeKernel, LocalUniformity.PrimeKernelSpec.primeSum,
    tsum_eq_sum (s := primesUpTo (3 * P))]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [ite_eq_left (mem_primesUpTo.mp hp).1]
    rfl
  · intro p hp
    by_cases hprime : p.Prime
    · have hz : Φ ((p : ℝ) / P) = 0 := by
        by_contra hn
        have hsupport := hΦ.2.2 (subset_tsupport Φ
          (show (p : ℝ) / P ∈ Function.support Φ from hn))
        exact hp (mem_primesUpTo.mpr ⟨hprime, ((div_lt_iff₀ hPpos).mp hsupport.2).le⟩)
      simp [hz, hprime]
    · simp [hprime]

private theorem twist_eq_exp {p : ℕ} (hp : p ≠ 0) (t : ℝ) :
    twist p t = Complex.exp ((Real.log p : ℂ) * ((t : ℂ) * Complex.I)) := by
  rw [twist, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp), Complex.natCast_log]

private theorem twist_neg_conj {p : ℕ} (hp : p ≠ 0) (t : ℝ) :
    star (twist p (-t)) = twist p t := by
  rw [twist_eq_exp hp, twist_eq_exp hp]
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    map_neg, neg_mul, mul_neg, neg_neg]

private theorem twist_sub {p : ℕ} (hp : p ≠ 0) (s t : ℝ) :
    twist p (s - t) = twist p s * twist p (-t) := by
  rw [twist_eq_exp hp, twist_eq_exp hp, twist_eq_exp hp, ← Complex.exp_add]
  push_cast
  ring_nf

theorem gram_entry : KernelDefsSpec.gramEntryStatement := by
  intro Φ hΦ q _ χj χk P tj tk hP
  have hF := gramCutoff_to_kernel Φ hΦ
  rw [primeKernel_finite _ hF _ _ _ hP, primeInner]
  apply Finset.sum_congr rfl
  intro p hp
  have hprime := (mem_primesUpTo.mp hp).1
  have hnon : 0 ≤ Φ ((p : ℝ) / P) * Real.log p :=
    mul_nonneg (hΦ.2.2.2.1 _) (Real.log_natCast_nonneg p)
  have hsqrt :
      (Real.sqrt (Φ ((p : ℝ) / P) * Real.log p) : ℂ) *
        (Real.sqrt (Φ ((p : ℝ) / P) * Real.log p) : ℂ) =
        (Φ ((p : ℝ) / P) : ℂ) * (Real.log p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hnon
  have hreal (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  simp only [primeVector, LocalUniformity.GramSpec.primeVector, star_mul, hreal,
    twist_neg_conj hprime.ne_zero, twist_sub hprime.ne_zero, MulChar.star_apply',
    MulChar.mul_apply, inv_inv]
  linear_combination hsqrt * (χj⁻¹ p * χk p * twist p tk * twist p (-tj))

theorem sparse_kernelError : KernelDefsSpec.sparseKernelErrorStatement := by
  intro P q J V hP h
  obtain ⟨hlog, hJ⟩ := h
  have hPpos : 0 < P := by linarith
  have hpow : 0 ≤ P ^ (1 - 8 * rho0) := Real.rpow_nonneg hPpos.le _
  calc
    (J : ℝ) * kernelError P q V = P ^ (1 - 8 * rho0) * ((J : ℝ) * kernelLog q V) := by
      unfold kernelError
      ring
    _ ≤ P ^ (1 - 8 * rho0) * (P ^ thetaCircle * P ^ thetaCircle) := by
      apply mul_le_mul_of_nonneg_left _ hpow
      simpa only [mul_comm] using
        mul_le_mul hlog hJ (Nat.cast_nonneg _) (Real.rpow_nonneg hPpos.le thetaCircle)
    _ = P := by
      rw [← Real.rpow_add hPpos, ← Real.rpow_add hPpos,
        show 1 - 8 * rho0 + (thetaCircle + thetaCircle) = 1 by unfold thetaCircle; ring,
        Real.rpow_one]

end
end OrdinaryV89
