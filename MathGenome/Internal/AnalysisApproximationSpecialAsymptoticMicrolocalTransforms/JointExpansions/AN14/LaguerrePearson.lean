import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaguerrePearson
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LaguerreRodrigues

open MeasureTheory Set Polynomial Filter
open scoped Topology
noncomputable section
namespace JointExpansions.AN14

private lemma rawEquation (a : ℝ) (n : ℕ) :
    laguerreOp a (laguerreRaw n a) + C (n : ℝ) * laguerreRaw n a = 0 := by
  induction n generalizing a with
  | zero => simp [laguerreRaw, laguerreOp]
  | succ n ih =>
    have h := ih (a+1)
    simp only [laguerreOp, map_add, map_one] at h
    have hd : derivative (laguerreRaw (n+1) a) =
        -C ((n : ℝ)+1) * laguerreRaw n (a+1) := by
      simp only [laguerreRaw, map_sub, map_add, derivative_one, derivative_mul,
        derivative_X, map_one, derivative_C]
      linear_combination h
    rw [laguerreOp, hd, neg_mul, map_neg, derivative_C_mul, laguerreRaw, Nat.cast_succ]
    ring

private lemma opScale (a c : ℝ) (p : ℝ[X]) :
    laguerreOp a (C c * p) = C c * laguerreOp a p := by
  simp only [laguerreOp, derivative_C_mul]
  ring

theorem laguerre_equation (a : ℝ) (_ha : -1 < a) (n : ℕ) :
    laguerreOp a (laguerre a n) + C (n : ℝ) * laguerre a n = 0 := by
  unfold laguerre
  rw [opScale, mul_left_comm (C (n : ℝ)), ← mul_add, rawEquation, mul_zero]

private lemma diagonal (p : ℝ[X]) (m : ℕ) :
    (X * derivative p).coeff m = p.coeff m * m := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

private lemma eigenCoeff (a : ℝ) (n : ℕ) (p : ℝ[X])
    (h : laguerreOp a p + C (n : ℝ) * p = 0) (hp : p ≠ 0) : p.coeff n ≠ 0 := by
  have hc := congrArg (fun q : ℝ[X] => q.coeff p.natDegree) h
  have hz : (derivative p).coeff p.natDegree = 0 := by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul]
  simp only [laguerreOp, sub_mul, coeff_add, coeff_sub, diagonal, coeff_C_mul,
    hz, zero_mul, mul_zero, zero_add, coeff_zero] at hc
  have hl : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have he : ((n : ℝ) - p.natDegree) * p.coeff p.natDegree = 0 := by
    linear_combination hc
  have hn : n = p.natDegree := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hl)
  rwa [hn]

theorem laguerre_eigenspace (a : ℝ) (ha : -1 < a) (n : ℕ) (p : ℝ[X]) :
    laguerreOp a p + C (n : ℝ) * p = 0 ↔ ∃ c : ℝ, p = c • laguerre a n := by
  have hs (c : ℝ) : laguerreOp a (c • laguerre a n) + C (n : ℝ) * (c • laguerre a n) = 0 := by
    rw [smul_eq_C_mul, opScale, mul_left_comm (C (n : ℝ)), ← mul_add,
      laguerre_equation a ha, mul_zero]
  constructor
  · intro h
    have hl : laguerre a n ≠ 0 := by
      intro hz
      have hd := (laguerre_degree a n).1
      simp [hz] at hd
    have hn := eigenCoeff a n _ (laguerre_equation a ha n) hl
    let c := p.coeff n / (laguerre a n).coeff n
    refine ⟨c, sub_eq_zero.mp ?_⟩
    by_contra hne
    have he : laguerreOp a (p - c • laguerre a n) + C (n : ℝ) * (p - c • laguerre a n) = 0 := by
      have ht := hs c
      simp only [laguerreOp, map_sub] at h ht ⊢
      linear_combination h - ht
    apply eigenCoeff a n _ he hne
    rw [coeff_sub, smul_eq_C_mul, coeff_C_mul, div_mul_cancel₀ _ hn, sub_self]
  · rintro ⟨c,rfl⟩
    exact hs c

theorem laguerre_boundary (a : ℝ) (ha : -1 < a) (p q : ℝ[X]) :
    let f := fun x : ℝ => q.eval x * ((derivative p).eval x * (x ^ (a+1) * Real.exp (-x)))
    Tendsto f (𝓝[>] 0) (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  simpa only [iteratedDeriv_zero, Nat.cast_one, add_comm (1 : ℝ) a, eval_mul,
    mul_comm (Real.exp _) (_ ^ (a+1)), mul_assoc] using
    laguerre_endpoints a ha 1 0 (by decide) (q * derivative p)

private lemma polyInt (a : ℝ) (ha : -1 < a) (p q : ℝ[X]) :
    IntegrableOn (fun x => q.eval x * (p.eval x * (x ^ a * Real.exp (-x)))) (Ioi 0) := by
  simpa [laguerre, laguerreRaw, mul_assoc] using (laguerre_pairing a ha 0 (q*p)).1

private lemma flux (a : ℝ) (p : ℝ[X]) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => (derivative p).eval t * (t ^ (a+1) * Real.exp (-t)))
      ((laguerreOp a p).eval x * (x ^ a * Real.exp (-x))) x := by
  have h := ((derivative p).hasDerivAt x).mul
    ((Real.hasDerivAt_rpow_const (p := a+1) (Or.inl hx.ne')).mul
      (hasDerivAt_id' x).neg.exp)
  convert h using 1 <;> try rfl
  simp only [Pi.mul_apply, Pi.neg_apply, laguerreOp, eval_sub, eval_mul, eval_add, eval_C,
    eval_X, add_sub_cancel_right, Real.rpow_add_one hx.ne']
  ring

private lemma laguerreParts (a : ℝ) (ha : -1 < a) (p q : ℝ[X]) :
    (∫ x in Ioi (0 : ℝ), (laguerreOp a p).eval x * q.eval x * (x ^ a * Real.exp (-x))) =
    -(∫ x in Ioi (0 : ℝ), (derivative p).eval x * (derivative q).eval x *
      (x ^ (a+1) * Real.exp (-x))) := by
  obtain ⟨h0, ht⟩ := laguerre_boundary a ha p q
  have h := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun x => q.eval x) (u' := fun x => (derivative q).eval x)
    (v := fun x => (derivative p).eval x * (x ^ (a+1) * Real.exp (-x)))
    (v' := fun x => (laguerreOp a p).eval x * (x ^ a * Real.exp (-x)))
    (fun x _ => q.hasDerivAt x) (flux a p)
    (polyInt a ha _ _) (polyInt (a+1) (by linarith) _ _) h0 ht
  simpa only [sub_self, zero_sub, ← mul_assoc, mul_comm (q.eval _) ((laguerreOp a p).eval _),
    mul_comm ((derivative q).eval _) ((derivative p).eval _)] using h

theorem laguerre_symmetry (a : ℝ) (ha : -1 < a) (p q : ℝ[X]) :
    let B := fun p q : ℝ[X] => ∫ x in Ioi (0 : ℝ),
      (laguerreOp a p).eval x * q.eval x * (x ^ a * Real.exp (-x))
    B p q = -(∫ x in Ioi (0 : ℝ), (derivative p).eval x * (derivative q).eval x *
      (x ^ (a+1) * Real.exp (-x))) ∧ B p q = B q p := by
  refine ⟨laguerreParts a ha p q, ?_⟩
  dsimp only
  rw [laguerreParts a ha p q, laguerreParts a ha q p]
  simp_rw [mul_comm ((derivative p).eval _) ((derivative q).eval _)]

end JointExpansions.AN14
