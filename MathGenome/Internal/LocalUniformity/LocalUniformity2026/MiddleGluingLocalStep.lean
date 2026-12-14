import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MiddleGluingLocalStep
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluingScalar
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.NewtonGrids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.MvPolynomial.Degrees
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluingCoordinates

open scoped BigOperators Matrix

namespace LocalUniformity.MiddleGluingLocalStep

noncomputable section

open MiddleGluingSpec MiddleGluingCoordinatesSpec MiddleGluingLocalStepSpec BchSpec
open MiddleGluingScalar (commonApproximation eq_zero_of_small_rational)
open MiddleGluing (coefficientsBoundFromSamples evalArray coeffRescale)

universe u v

/-- Clear rational polynomial evaluation with no restriction on the
numerators of the input. The power of the input denominator uses the total
degree of the polynomial. -/
private theorem polynomialEvalDenominator {I : Type} (f : MvPolynomial I ℚ)
    (D q r : ℕ) (hD : f.totalDegree ≤ D) (hq : 0 < q) (hr : 0 < r)
    (hf : ∀ a, ∃ z : ℤ, f.coeff a = (z : ℚ) / q) (x : I → ℤ) :
    ∃ z : ℤ, ((q * r ^ D : ℕ) : ℝ) *
      f.eval₂ (Rat.castHom ℝ) (fun i => (x i : ℝ) / r) = (z : ℝ) := by
  classical
  choose c hc using hf
  let deg (a : I →₀ ℕ) := ∑ i ∈ a.support, a i
  refine ⟨∑ a ∈ f.support, c a * (r : ℤ) ^ (D - deg a) *
      ∏ i ∈ a.support, (x i) ^ a i, ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have had : deg a ≤ D := (MvPolynomial.le_totalDegree ha).trans hD
  simp only [hc a, Rat.coe_castHom, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    Nat.cast_mul, Nat.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_prod,
    div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  change (q : ℝ) * (r : ℝ) ^ D * (((c a : ℝ) / q) *
      ((∏ i ∈ a.support, (x i : ℝ) ^ a i) / (r : ℝ) ^ deg a)) =
    (c a : ℝ) * (r : ℝ) ^ (D - deg a) * ∏ i ∈ a.support, (x i : ℝ) ^ a i
  conv_lhs => rw [← Nat.sub_add_cancel had, pow_add]
  field_simp

/-- Convert a uniform denominator of the logarithmic samples into a
denominator of the ordinary coefficients. -/
private theorem coefficientsDenominatorFromSamples (k d q : ℕ) (hq : 0 < q)
    (a : Fin (k + 1) → Fin d → ℝ)
    (ha : ∀ (t : ℤ) (i : Fin d), ∃ z : ℤ,
      (q : ℝ) * (∑ j : Fin (k + 1), (t : ℝ) ^ (j : ℕ) * a j i) = (z : ℝ)) :
    ∀ (j : Fin (k + 1)) (i : Fin d), ∃ z : ℤ,
      ((q * k.factorial : ℕ) : ℝ) * a j i = (z : ℝ) := by
  let c (j : ℕ) : Fin d → ℝ := if hj : j < k + 1 then a ⟨j, hj⟩ else 0
  have hc (j : Fin (k + 1)) : c j = a j := dite_eq_left j.isLt
  have hs : ∀ (t : ℤ) (i : Fin d),
      (q : ℝ) * NewtonGridSpec.evalCoefficients k c (((1 : ℕ) : ℝ) * t) i ∈
        NewtonGridSpec.integerLattice := by
    intro t i
    obtain ⟨z, hz⟩ := ha t i
    refine ⟨z, ?_⟩
    change (z : ℝ) = _
    rw [← hz]
    congr 1
    simp only [NewtonGridSpec.evalCoefficients, Nat.cast_one, one_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [show (∑ j : Fin (k + 1), (t : ℝ) ^ (j : ℕ) * a j i) =
        ∑ j : Fin (k + 1), (t : ℝ) ^ (j : ℕ) * c j i by
      exact Finset.sum_congr rfl fun j _ => by rw [hc j]]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (t : ℝ) ^ j * c j i) (k + 1)
  intro j i
  have hh := NewtonGrids.coefficientDenominators k d q 1 c hq Nat.one_pos hs
    j (Nat.lt_succ_iff.mp j.isLt) i
  obtain ⟨z, hz⟩ := hh
  change (z : ℝ) = _ at hz
  exact ⟨z, by simpa only [one_pow, mul_one, hc j] using hz.symm⟩

section PolynomialBounds

open ChartSpec

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (Y : AdaptedIntegralBasis M d)

private theorem logCoordinatesOfAdapted {g : ℝ → N.G} (hg : M.IsAdapted g) :
    ∃ X : Fin (k + 1) → N.Algebra, ∀ t, N.log (g t) = evalArray X t := by
  obtain ⟨X, rfl⟩ := hg
  exact ⟨X.coefficient, fun t => (Bch.diffeomorphism N).1 _⟩

private theorem coeffLogCoords (X : Fin (k + 1) → N.Algebra) (t : ℝ) (i : Fin d) :
    Y.basis.repr (evalArray X t) i = ∑ j : Fin (k + 1), t ^ j.val * Y.basis.repr (X j) i := by
  simp [evalArray, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply]

private theorem smoothFromSamples (C : ℝ)
    (hC : ∀ (a : Fin (k + 1) → ℝ) (R : ℝ), 0 ≤ R →
      (∀ t : Fin (k + 1), |∑ i : Fin (k + 1), (t.val : ℝ) ^ i.val * a i| ≤ R) →
      ∀ i, |a i| ≤ C * R)
    (hC0 : 0 ≤ C) {g : ℝ → N.G} (hg : M.IsAdapted g) {H R : ℝ}
    (hH : 0 < H) (hR : 0 ≤ R) (hS : ∀ t : Fin (k + 1), ‖logCoords Y.basis (g (H * t.val))‖ ≤ R) :
    Y.smoothOn g (gridInterval H) (C * R) := by
  obtain ⟨X, hX⟩ := logCoordinatesOfAdapted hg
  let Z (j : Fin (k + 1)) := H ^ j.val • X j
  refine ⟨hg, hH, Z, ?_, ?_⟩
  · intro j
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hR)).2
    intro i
    apply hC (fun j => Y.basis.repr (Z j) i) R hR _ j
    intro t
    rw [← coeffLogCoords Y, ← coeffRescale]
    have hb := (norm_le_pi_norm _ i).trans (hS t)
    simpa [logCoords, hX] using hb
  · intro t
    change N.log (g t) = evalArray Z ((t - 0) / H)
    rw [sub_zero, ← coeffRescale, mul_div_cancel₀ t hH.ne', hX]

private theorem smoothSampleBound {g : ℝ → N.G} {H R K : ℝ} (hK : 1 ≤ K)
    (hg : Y.smoothOn g (gridInterval H) R) (s : ℝ) (hs : |s / H| ≤ K) :
    ‖logCoords Y.basis (g s)‖ ≤ (k + 1 : ℝ) * K ^ k * R := by
  obtain ⟨_, _, X, hX, hlog⟩ := hg
  have hR : 0 ≤ R := (norm_nonneg _).trans (hX 0)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  change |Y.basis.repr (N.log (g s)) i| ≤ _
  change ∀ t, N.log (g t) = evalArray X ((t - 0) / H) at hlog
  rw [hlog s, sub_zero, coeffLogCoords Y]
  calc
    _ ≤ ∑ j : Fin (k + 1), |(s / H) ^ j.val * Y.basis.repr (X j) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin (k + 1), K ^ k * R := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_pow]
      exact mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hs _).trans
        (pow_le_pow_right₀ hK (Nat.lt_succ_iff.mp j.isLt)))
        ((norm_le_pi_norm _ i).trans (hX j)) (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

private theorem denominatorFromSamples {g : ℝ → N.G} (hg : M.IsAdapted g)
    {q : ℕ} (hq : 0 < q) (hS : ∀ (s : ℤ) (i : Fin d),
      ∃ z : ℤ, (q : ℝ) * logCoords Y.basis (g s) i = (z : ℝ)) :
    Y.denominatorAtMost g ((q * k.factorial : ℕ) : ℝ) := by
  obtain ⟨X, hX⟩ := logCoordinatesOfAdapted hg
  have hsample (s : ℤ) (i : Fin d) :
      ∃ z : ℤ, (q : ℝ) * (∑ j : Fin (k + 1), (s : ℝ) ^ j.val * Y.basis.repr (X j) i) = (z : ℝ) := by
    simpa only [logCoords, hX, coeffLogCoords Y] using hS s i
  exact ⟨hg, q * k.factorial, by positivity, le_rfl, X,
    coefficientsDenominatorFromSamples k d q hq (fun j i => Y.basis.repr (X j) i) hsample, hX⟩

private theorem denominatorSamples {g : ℝ → N.G} {q : ℕ} {X : Fin (k + 1) → N.Algebra}
    (hX : ∀ i j, ∃ z : ℤ, (q : ℝ) * Y.basis.repr (X i) j = (z : ℝ))
    (hlog : ∀ t, N.log (g t) = evalArray X t) (t : ℤ) (i : Fin d) :
    ∃ z : ℤ, (q : ℝ) * logCoords Y.basis (g t) i = (z : ℝ) := by
  choose z hz using fun j => hX j i
  refine ⟨∑ j : Fin (k + 1), t ^ j.val * z j, ?_⟩
  rw [logCoords, hlog, coeffLogCoords Y, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul, Int.cast_pow, ← hz]
  ring


private def coordinatePair {d : ℕ} (x y : Fin d → ℝ) : Fin 2 × Fin d → ℝ :=
  fun a => if a.1 = 0 then x a.2 else y a.2

private theorem fromLogCoords (g : N.G) : fromCoords Y.basis (logCoords Y.basis g) = N.log g :=
  Y.basis.sum_repr _

theorem logProductBounds (k s : ℕ) :
    ∃ (K C : ℝ) (D J : ℕ), 0 < K ∧ 0 < C ∧
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) (d Q : ℕ)
      (Y : AdaptedIntegralBasis M d), N.lowerCentral (s + 1) = ⊥ →
      1 ≤ Q → Y.structureConstantsHeightAtMost Q →
      let R := RationalOpsSpec.iteratedBudget d Q J
      ∀ (g h : ℝ → N.G),
        (∀ H A : ℝ, 0 < H → 0 ≤ A → K * A ≤ Q →
          Y.smoothOn g (gridInterval H) A → Y.smoothOn h (gridInterval H) A →
          Y.smoothOn (g * h) (gridInterval H) (C * R)) ∧
        (∀ A B : ℝ, Y.denominatorAtMost g A → Y.denominatorAtMost h B →
          Y.denominatorAtMost (g * h) ((R : ℝ) * (A * B) ^ D * k.factorial)) := by
  obtain ⟨D, J, hlaw⟩ := Chart.multiplication s
  obtain ⟨C, hC, hcoeff⟩ := coefficientsBoundFromSamples k
  let K : ℝ := (k + 1 : ℝ) * (k + 1 : ℝ) ^ k
  refine ⟨K, C, D, J, by positivity, hC, ?_⟩
  intro N M d Q Y hs hQ hY R g h
  obtain ⟨⟨polys, hdeg, _, ⟨q, hq, hqR, hpolys⟩, hpoly, hnorm⟩, _⟩ :=
    hlaw N d Q Y.basis hs hQ hY
  let z (t : ℝ) := coordinatePair (logCoords Y.basis (g t)) (logCoords Y.basis (h t))
  have hfirst (t : ℝ) : fromCoords Y.basis (fun i => z t (0, i)) = N.log (g t) := by
    simpa [z, coordinatePair] using fromLogCoords Y (g t)
  have hsecond (t : ℝ) : fromCoords Y.basis (fun i => z t (1, i)) = N.log (h t) := by
    simpa [z, coordinatePair] using fromLogCoords Y (h t)
  have hidentity (t : ℝ) (a : Fin d) :
      logCoords Y.basis ((g * h) t) a = eval (polys a) (z t) := by
    have h := hpoly (z t) a
    dsimp only at h
    rw [hfirst, hsecond, (Bch.diffeomorphism N).2.1, (Bch.diffeomorphism N).2.1] at h
    exact h
  have hin (g h : ℝ → N.G) (hg : M.IsAdapted g) (hh : M.IsAdapted h) : M.IsAdapted (g * h) :=
    (Word.adaptedGroup N k M.toFilteredLieGroup).2.1 g h hg hh
  constructor
  · intro H A hH hA hk hg hh
    apply smoothFromSamples Y C hcoeff hC.le (hin g h hg.1 hh.1) hH (Nat.cast_nonneg R)
    intro t
    have harg : |H * (t.val : ℝ) / H| ≤ (k + 1 : ℝ) := by
      rw [mul_div_cancel_left₀ _ hH.ne', abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.le_of_lt t.isLt
    have hgn := smoothSampleBound Y (show (1 : ℝ) ≤ k + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]) hg _ harg
    have hhn := smoothSampleBound Y (show (1 : ℝ) ≤ k + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]) hh _ harg
    have hz : ‖z (H * t.val)‖ ≤ Q := by
      apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2
      rintro ⟨f, a⟩
      by_cases hf : f = 0
      · simp only [z, coordinatePair, hf, ite_true]
        exact ((norm_le_pi_norm _ a).trans hgn).trans hk
      · simp only [z, coordinatePair, hf, ite_false]
        exact ((norm_le_pi_norm _ a).trans hhn).trans hk
    have hb := (hnorm _ hz).1
    have he : (fun a => logCoords Y.basis ((g * h) (H * t.val)) a) =
        (fun a => logCoords Y.basis
          (N.exp (fromCoords Y.basis fun i => z (H * t.val) (0, i)) *
            N.exp (fromCoords Y.basis fun i => z (H * t.val) (1, i))) a) := by
      funext a
      rw [hfirst, hsecond, (Bch.diffeomorphism N).2.1, (Bch.diffeomorphism N).2.1]
      rfl
    change ‖(fun a => logCoords Y.basis ((g * h) (H * t.val)) a)‖ ≤ _
    rw [he]
    exact hb
  · intro A B hg hh
    obtain ⟨hg, a, ha, haA, X, hX, hglog⟩ := hg
    obtain ⟨hh, b, hb, hbB, Z, hZ, hhlog⟩ := hh
    have hden (t : ℤ) (i : Fin 2 × Fin d) :
        ∃ m : ℤ, ((a * b : ℕ) : ℝ) * z t i = (m : ℝ) := by
      rcases i with ⟨f, i⟩
      by_cases hf : f = 0
      · obtain ⟨m, hm⟩ := denominatorSamples Y hX hglog t i
        refine ⟨(b : ℤ) * m, ?_⟩
        simp only [z, coordinatePair, hf, ite_true, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
          ← hm]
        ring
      · obtain ⟨m, hm⟩ := denominatorSamples Y hZ hhlog t i
        refine ⟨(a : ℤ) * m, ?_⟩
        simp only [z, coordinatePair, hf, ite_false, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
          ← hm]
        ring
    have hab := Nat.mul_pos ha hb
    have hsamp (t : ℤ) (i : Fin d) : ∃ m : ℤ,
        ((q * (a * b) ^ D : ℕ) : ℝ) * logCoords Y.basis ((g * h) t) i = (m : ℝ) := by
      choose nums hnums using hden t
      have hz0 : ((a * b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hab.ne'
      have he : z t = fun i => (nums i : ℝ) / (a * b : ℕ) := by
        funext i
        exact (eq_div_iff hz0).2 (by rw [mul_comm]; exact hnums i)
      rw [hidentity, eval, he]
      exact polynomialEvalDenominator (polys i) D q (a * b) (hdeg i) hq hab (hpolys i) nums
    obtain ⟨had, m, hm, hmB, W, hW, hWlog⟩ :=
      denominatorFromSamples Y (hin g h hg hh) (q := q * (a * b) ^ D) (by positivity) hsamp
    refine ⟨had, m, hm, hmB.trans ?_, W, hW, hWlog⟩
    push_cast
    have ha0 : 0 ≤ A := (Nat.cast_nonneg _).trans haA
    have hb0 : 0 ≤ B := (Nat.cast_nonneg _).trans hbB
    have hqr : (q : ℝ) ≤ R := by exact_mod_cast hqR
    have hp : ((a : ℝ) * b) ^ D ≤ (A * B) ^ D :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul haA hbB (by positivity) ha0) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hqr hp (by positivity) (by positivity))
      (Nat.cast_nonneg _)

theorem smoothRestrict (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) (d : ℕ)
      (Y : AdaptedIntegralBasis M d) (g : ℝ → N.G)
      {P V A : ℝ} (_hP : 0 < P) (_hPV : P ≤ V) (_hA : 0 ≤ A)
      {p r : ℕ} (_hp : (p : ℝ) ≤ 2 * P) (_hr : r ≤ p),
      Y.smoothOn g (gridInterval V) A →
      Y.smoothOn (restrictGrid p r g) (gridInterval (V / P)) (C * A) := by
  obtain ⟨C, hC, hcoeff⟩ := coefficientsBoundFromSamples k
  let D : ℝ := (k + 1 : ℝ) * (2 * (k + 1 : ℝ)) ^ k
  refine ⟨C * D, by positivity, ?_⟩
  intro N M d Y g P V A hP hPV hA p r hp hr hg
  have hV := hP.trans_le hPV
  have hH := div_pos hV hP
  rw [mul_assoc]
  apply smoothFromSamples Y C hcoeff hC.le
    (by
      have he : restrictGrid p r g = fun t => g ((p : ℝ) * t + r) := by
        funext t
        exact congrArg g (add_comm _ _)
      rw [he]
      exact Word.affine N k M.toFilteredLieGroup p r g hg.1)
    hH (mul_nonneg (by positivity) hA)
  intro t
  have hpositive : 0 ≤ ((r : ℝ) + (p : ℝ) * (V / P * t.val)) / V := by positivity
  have harg : |((r : ℝ) + (p : ℝ) * (V / P * t.val)) / V| ≤ 2 * (k + 1 : ℝ) := by
    rw [abs_of_nonneg hpositive, add_div]
    have hrt : (r : ℝ) ≤ p := by exact_mod_cast hr
    have hratio : (r : ℝ) / V ≤ 2 := (div_le_iff₀ hV).2 (by linarith)
    have ht : (t.val : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp t.isLt
    have he : (p : ℝ) * (V / P * t.val) / V = ((p : ℝ) / P) * t.val := by
      field_simp
    rw [he]
    have hp2 : (p : ℝ) / P ≤ 2 := (div_le_iff₀ hP).2 hp
    nlinarith [mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg t.val)]
  exact smoothSampleBound Y (by linarith [Nat.cast_nonneg (α := ℝ) k]) hg _ harg

theorem denominatorRestrict {g : ℝ → N.G} {A : ℝ}
    (p r : ℕ) (hg : Y.denominatorAtMost g A) :
    Y.denominatorAtMost (restrictGrid p r g) (A * k.factorial) := by
  obtain ⟨had, q, hq, hqA, X, hX, hlog⟩ := hg
  have hh : M.IsAdapted (restrictGrid p r g) := by
    have he : restrictGrid p r g = fun t => g ((p : ℝ) * t + r) := by
      funext t
      exact congrArg g (add_comm _ _)
    rw [he]
    exact Word.affine N k M.toFilteredLieGroup p r g had
  have hs (t : ℤ) (i : Fin d) : ∃ z : ℤ,
      (q : ℝ) * logCoords Y.basis (restrictGrid p r g t) i = (z : ℝ) := by
    simpa [restrictGrid, Int.cast_add, Int.cast_mul] using
      denominatorSamples Y hX hlog ((r : ℤ) + (p : ℤ) * t) i
  obtain ⟨had, m, hm, hmB, W, hW, hWlog⟩ := denominatorFromSamples Y hh hq hs
  exact ⟨had, m, hm, hmB.trans (by push_cast; gcongr), W, hW, hWlog⟩

end PolynomialBounds

section Inversion

variable {N : NilpotentLieGroup.{u,v}} {k : ℕ}

open private exp_zero_and_neg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluingCoordinates in
theorem inverseBounds {d : ℕ} {M : FilteredNilmanifold N k}
    (Y : AdaptedIntegralBasis M d) (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) (g : ℝ → N.G) :
    (∀ H A, Y.smoothOn g (gridInterval H) A → Y.smoothOn g⁻¹ (gridInterval H) A) ∧
    (∀ A, Y.denominatorAtMost g A → Y.denominatorAtMost g⁻¹ A) := by
  have hlog (t : ℝ) : N.log (g⁻¹ t) = -N.log (g t) := by
    have he := (exp_zero_and_neg s hs).2 (N.log (g t))
    rw [(Bch.diffeomorphism N).2.1] at he
    exact (congrArg N.log he).symm.trans ((Bch.diffeomorphism N).1 _)
  have hin (h : M.IsAdapted g) := (Word.adaptedGroup N k M.toFilteredLieGroup).2.2 g h
  constructor
  · rintro H A ⟨h1, hH, X, hX, hh⟩
    refine ⟨hin h1, hH, fun i => -X i, fun i => ?_, fun t => ?_⟩
    · simpa only [map_neg, Finsupp.neg_apply, ← Pi.neg_def, norm_neg] using hX i
    · rw [hlog, hh]
      simp [smul_neg, Finset.sum_neg_distrib]
  · rintro A ⟨h1, q, hq, hqA, X, hx, hh⟩
    refine ⟨hin h1, q, hq, hqA, fun i => -X i, fun i j => ?_, fun t => ?_⟩
    · obtain ⟨z, hz⟩ := hx i j
      exact ⟨-z, by simp only [map_neg, Finsupp.neg_apply, mul_neg, hz, Int.cast_neg]⟩
    · rw [hlog, hh]
      simp [smul_neg, Finset.sum_neg_distrib]


end Inversion

/-- Pigeonhole the projected constants, allowing a factor of two to
absorb the integer rounding in the lower bound for the fiber. -/
private theorem constantOnLargeSubset {A J : Type*} [Fintype J] [Nonempty J]
    (S : Finset A) (f : A → J) (hS : 2 * Fintype.card J ≤ S.card) :
    ∃ T : Finset A, ∃ v : J, T ⊆ S ∧ (S.card : ℝ) / (2 * Fintype.card J) ≤ (T.card : ℝ) ∧
      ∀ x ∈ T, f x = v := by
  classical
  let n : ℝ := (S.card : ℝ) / Fintype.card J
  let m := ⌊n⌋₊
  have hJ : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : 2 ≤ n := (le_div_iff₀ hJ).2 (by exact_mod_cast hS)
  have hm : (m : ℝ) ≤ n := Nat.floor_le (by linarith)
  have hnum : Fintype.card J * m ≤ S.card := by
    have h : (m : ℝ) * Fintype.card J ≤ S.card := (le_div_iff₀ hJ).1 hm
    exact_mod_cast (mul_comm (Fintype.card J : ℝ) (m : ℝ)).le.trans h
  obtain ⟨v, -, hv⟩ :=
    Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := S) (t := Finset.univ) (f := f) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
      (by simpa using hnum)
  refine ⟨S.filter (fun x => f x = v), v, Finset.filter_subset _ _, ?_, ?_⟩
  · have hfloor := Nat.lt_floor_add_one n
    have hhalf : n / 2 ≤ (m : ℝ) := by change n < (m : ℝ) + 1 at hfloor; linarith
    calc
      (S.card : ℝ) / (2 * Fintype.card J) = n / 2 := by unfold n; ring
      _ ≤ (m : ℝ) := hhalf
      _ ≤ _ := by exact_mod_cast hv
  · intro x hx
    exact (Finset.mem_filter.mp hx).2

/-- A bounded rational coordinate has reduced height bounded by the product
of the value bound and the denominator bound. -/
private theorem rationalOfBoundedCoordinate (M : ℕ) (hM : 1 ≤ M) {x : ℝ}
    (hx : |x| ≤ M) {q : ℕ} (hq : 0 < q) (hqM : q ≤ M)
    (h : ∃ a : ℤ, (q : ℝ) * x = (a : ℝ)) :
    ∃ f : ℚ, (f : ℝ) = x ∧ RationalOpsSpec.height f ≤ M ^ 2 := by
  obtain ⟨a, ha⟩ := h
  let f : ℚ := Rat.divInt a (q : ℤ)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hf : (f : ℝ) = x := by
    dsimp [f]
    rw [Rat.divInt_eq_div]
    push_cast
    exact (div_eq_iff hq0).2 (by rw [mul_comm, ha])
  have hd : f.den ≤ q := Nat.le_of_dvd hq (Int.natCast_dvd_natCast.mp (Rat.den_dvd a q))
  have hfd : 0 < f.den := f.den_pos
  have hfd0 : (f.den : ℝ) ≠ 0 := by exact_mod_cast hfd.ne'
  have hn : (f.num : ℝ) = x * (f.den : ℝ) := by
    apply (div_eq_iff hfd0).mp
    calc
      (f.num : ℝ) / (f.den : ℝ) = (f : ℝ) := by
        have H := congrArg ((↑) : ℚ → ℝ) f.num_div_den
        simpa using H
      _ = x := hf
  have hnu : f.num.natAbs ≤ M ^ 2 := by
    have hb : |(f.num : ℝ)| ≤ (M : ℝ) ^ 2 := by
      rw [hn, abs_mul, abs_of_nonneg (show 0 ≤ (f.den : ℝ) from Nat.cast_nonneg _), pow_two]
      exact mul_le_mul hx (by exact_mod_cast hd.trans hqM) (by positivity) (by positivity)
    apply Nat.cast_le (α := ℝ) |>.mp
    simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow] using hb
  refine ⟨f, hf, max_le hnu ?_⟩
  exact (hd.trans hqM).trans (by nlinarith)

/-- Retain one value of an array of bounded rational constants. The bound
on the fiber count permits the number of coordinates to vary. -/
private theorem boundedRationalFiber {I D : Type} [Fintype D] (S : Finset I)
    (M : ℕ) (hM : 1 ≤ M) (x : I → D → ℝ)
    (hx : ∀ p ∈ S, ∀ a, |x p a| ≤ M ∧ ∃ q : ℕ, 0 < q ∧ q ≤ M ∧
      ∃ z : ℤ, (q : ℝ) * x p a = (z : ℝ))
    (hS : 2 * (((2 * M ^ 2 + 1) * M ^ 2) ^ Fintype.card D) ≤ S.card) :
    ∃ T : Finset I, ∃ p₀ ∈ T, T ⊆ S ∧
      (S.card : ℝ) / (2 * (((2 * M ^ 2 + 1) * M ^ 2) ^ Fintype.card D : ℕ)) ≤ (T.card : ℝ) ∧
      ∀ p ∈ T, x p = x p₀ := by
  classical
  let J := D → Fin (2 * M ^ 2 + 1) × Fin (M ^ 2)
  have hM0 : 0 < M := Nat.succ_le_iff.mp hM
  let hJ : Nonempty J := ⟨fun _ => (⟨0, by positivity⟩, ⟨0, by positivity⟩)⟩
  have hx' (p : I) (a : D) : ∃ f : ℚ, RationalOpsSpec.height f ≤ M ^ 2 ∧
      (p ∈ S → (f : ℝ) = x p a) := by
    by_cases hp : p ∈ S
    · obtain ⟨hxa, q, hq, hqM, hz⟩ := hx p hp a
      obtain ⟨f, hf, hfb⟩ := rationalOfBoundedCoordinate M hM hxa hq hqM hz
      exact ⟨f, hfb, fun _ => hf⟩
    · exact ⟨0, by simpa [RationalOpsSpec.height] using one_le_pow₀ hM (n := 2), fun hp' => (hp hp').elim⟩
  choose f hf hf' using hx'
  obtain ⟨enc⟩ := RationalOps.count (ι := D) (M ^ 2)
  let F (p : I) : J := enc ⟨f p, hf p⟩
  have hcard : Fintype.card J = (((2 * M ^ 2 + 1) * M ^ 2) ^ Fintype.card D) := by simp [J]
  obtain ⟨T, j, hT, hb, hF⟩ := constantOnLargeSubset S F (by rwa [hcard])
  have hcardJ : 0 < (Fintype.card J : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  have hcardS : 0 < (S.card : ℝ) := by
    have := (show 2 * Fintype.card J ≤ S.card by rwa [hcard])
    exact_mod_cast (Nat.mul_pos (by decide : 0 < 2) Fintype.card_pos).trans_le this
  have hcardT := (div_pos hcardS (mul_pos (by norm_num) hcardJ)).trans_le hb
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by exact_mod_cast hcardT)
  refine ⟨T, p₀, hp₀, hT, by rwa [hcard] at hb, fun p hp => ?_⟩
  have he := congrArg Subtype.val (enc.injective ((hF p hp).trans (hF p₀ hp₀).symm))
  funext a
  rw [← hf' p a (hT hp), ← hf' p₀ a (hT hp₀)]
  exact congrArg ((↑) : ℚ → ℝ) (congrFun he a)

/-- After choosing the same constant quotient value on the retained grids,
its lift can be absorbed on both sides without modifying the middle factor. -/
private theorem absorbConstant {G H J : Type*} [Group G] [Group H] [AddGroup J]
    (D : G →* H) (π : H →* Multiplicative J)
    (g s : G) (e b r : H) (h : D g = e * b * r)
    (hg : π (D g) = 1) (hb : π b = 1) (hs : π (D s) = π e) :
    D (s⁻¹ * g * s) = ((D s)⁻¹ * e) * b * (r * D s) ∧
      π ((D s)⁻¹ * e) = 1 ∧ π (r * D s) = 1 := by
  have heρ : π e * π r = 1 := by
    simpa only [map_mul, hb, mul_one] using (congrArg π h).symm.trans hg
  have hρe : π r * π e = 1 := by
    calc
      π r * π e = (π e)⁻¹ * (π e * π r) * π e := by simp
      _ = 1 := by rw [heρ, mul_one, inv_mul_cancel]
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_mul, map_inv, h, mul_assoc]
  · simp only [map_mul, map_inv, hs, inv_mul_cancel]
  · simpa only [map_mul, hs] using hρe

private theorem smoothMonotone {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (Y : AdaptedIntegralBasis M d)
    {g : ℝ → N.G} {H A A' : ℝ}
    (h : Y.smoothOn g (MiddleGluingSpec.gridInterval H) A) (hle : A ≤ A') :
    Y.smoothOn g (MiddleGluingSpec.gridInterval H) A' := by
  obtain ⟨ha, hH, X, hX, hx⟩ := h
  exact ⟨ha, hH, X, fun i => (hX i).trans hle, hx⟩

private theorem denominatorMonotone {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (Y : AdaptedIntegralBasis M d)
    {g : ℝ → N.G} {A A' : ℝ} (h : Y.denominatorAtMost g A) (hle : A ≤ A') :
    Y.denominatorAtMost g A' := by
  obtain ⟨ha, q, hq, hqA, X, hX, hx⟩ := h
  exact ⟨ha, q, hq, hqA.trans hle, X, hX, hx⟩


/-- Bounds for the products used before and after choosing the constant
quotient fiber. Each application may choose its own chart size. -/
theorem correctionBounds (k s : ℕ) :
    ∃ (K C F : ℝ) (D J : ℕ), 0 < K ∧ 0 < C ∧ 0 < F ∧
      ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k) (d Q : ℕ)
        (Y : AdaptedIntegralBasis M d), N.lowerCentral (s + 1) = ⊥ →
        1 ≤ Q → Y.structureConstantsHeightAtMost Q →
        let R := RationalOpsSpec.iteratedBudget d Q J
        ∀ (f g : ℝ → N.G),
          (∀ (P V A B U : ℝ) (p r : ℕ), 0 < P → P ≤ V → 0 ≤ A → (p : ℝ) ≤ 2 * P →
            r ≤ p → 0 ≤ U → K * U ≤ Q → F * A ≤ U → B ≤ U →
            Y.smoothOn f (gridInterval V) A → Y.smoothOn g (gridInterval (V / P)) B →
            Y.smoothOn ((restrictGrid p r f)⁻¹ * g) (gridInterval (V / P)) (C * R)) ∧
          (∀ (A B : ℝ) (p r : ℕ), Y.denominatorAtMost f A → Y.denominatorAtMost g B →
            Y.denominatorAtMost (g * (restrictGrid p r f)⁻¹)
              ((R : ℝ) * (B * (A * k.factorial)) ^ D * k.factorial)) ∧
          (∀ (H A B U : ℝ), 0 < H → 0 ≤ U → K * U ≤ Q → A ≤ U → B ≤ U →
            Y.smoothOn f (gridInterval H) A → Y.smoothOn g (gridInterval H) B →
            Y.smoothOn (f⁻¹ * g) (gridInterval H) (C * R)) ∧
          (∀ A B : ℝ, Y.denominatorAtMost f A → Y.denominatorAtMost g B →
            Y.denominatorAtMost (g * f) ((R : ℝ) * (B * A) ^ D * k.factorial)) := by
  obtain ⟨K, C, D, J, hK, hC, hProduct⟩ := logProductBounds.{u,v} k s
  obtain ⟨F, hF, hRestrict⟩ := smoothRestrict.{u,v} k
  refine ⟨K, C, F, D, J, hK, hC, hF, ?_⟩
  intro N M d Q Y hs hQ hY R f g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P V A B U p r hP hPV hA hp hr hU hKU hAU hBU hf hg
    have hV := hP.trans_le hPV
    have hf' := hRestrict N M d Y f hP hPV hA hp hr hf
    have hfInv := (inverseBounds Y s hs (restrictGrid p r f)).1 _ _ hf'
    exact (hProduct N M d Q Y hs hQ hY _ _).1 _ _ (div_pos hV hP) hU hKU
      (smoothMonotone Y hfInv hAU) (smoothMonotone Y hg hBU)
  · intro A B p r hf hg
    have hf' := denominatorRestrict Y p r hf
    have hfInv := (inverseBounds Y s hs (restrictGrid p r f)).2 _ hf'
    exact (hProduct N M d Q Y hs hQ hY _ _).2 _ _ hg hfInv
  · intro H A B U hH hU hKU hAU hBU hf hg
    have hfInv := (inverseBounds Y s hs f).1 _ _ hf
    exact (hProduct N M d Q Y hs hQ hY _ _).1 _ _ hH hU hKU
      (smoothMonotone Y hfInv hAU) (smoothMonotone Y hg hBU)
  · intro A B hf hg
    exact (hProduct N M d Q Y hs hQ hY g f).2 B A hg hf

section Stages

variable {N : NilpotentLieGroup.{u,v}} {k d Q : ℕ} {M : FilteredNilmanifold N k}
  {Y : AdaptedIntegralBasis M d} {B : GradedSubgroup M.toFilteredLieGroup}
  {L : LieFiltration N k} {j : ℕ} (U : Stages B L) (T : StageMatrices Y.basis B L j Q)

local notation "C" => projectedCoordinates U Y.basis T

private theorem coordinate_ofArray (X : Fin (k + 1) → N.Algebra) (hX) (i : Fin (k + 1)) :
    C (U.ofArray j X hX) i = realMatrix (T.project i) (Y.basis.equivFun (X i)) := by
  simp only [projectedCoordinates, U.ofArray_coefficients]

private theorem splitStageCoordinates
    (smooth : ∀ X hX (H A : ℝ), 0 < H →
      (∀ i : Fin (k + 1), ‖Y.basis.equivFun (X i)‖ ≤ A / H ^ i.val) →
      Y.smoothOn (U.ofArray j X hX).val (gridInterval H) A)
    (rational : ∀ X hX (r : ℕ), 0 < r →
      (∀ i a, ∃ z : ℤ, (r : ℝ) * Y.basis.equivFun (X i) a = (z : ℝ)) →
      Y.denominatorAtMost (U.ofArray j X hX).val r)
    (hQ : 1 ≤ Q) (g : U.group j) {H A : ℝ} (hH : 0 < H) (hA : 1 ≤ A)
    (hg : ∀ (i : Fin (k + 1)) a, MiddleGluingScalarSpec.Approximable i.val A H (C g i a)) :
    ∃ e r : U.group j,
      Y.smoothOn e.val (gridInterval H) ((d : ℝ) * Q * A) ∧
      Y.denominatorAtMost r.val ((Q : ℝ) ^ ((k + 1) * (d * d)) * A ^ ((k + 1) * d)) ∧
      C g = C e + C r := by
  let v := C g
  obtain ⟨q, z, hq, hqA, happrox⟩ := commonApproximation A H
    (fun x : Fin (k + 1) × Fin d => x.1.val) (fun x => v x.1 x.2) hA (fun x => hg x.1 x.2)
  let y (i : Fin (k + 1)) (a : Fin d) := (z (i, a) : ℝ) / q
  let x (i : Fin (k + 1)) := v i - y i
  let f (i : Fin (k + 1)) := realMatrix (T.lift i)
  let E (i : Fin (k + 1)) := Y.basis.equivFun.symm (f i (x i))
  let R (i : Fin (k + 1)) := Y.basis.equivFun.symm (f i (y i))
  have hE (i : Fin (k + 1)) : E i ∈ stageSpace B L j i := T.lift_mem i _
  have hR (i : Fin (k + 1)) : R i ∈ stageSpace B L j i := T.lift_mem i _
  obtain ⟨r, hr, hrQ, hbounds⟩ :=
    MiddleGluing.matrixFamilyBounds T.lift hQ T.lift_bound
  refine ⟨U.ofArray j E hE, U.ofArray j R hR, smooth E hE H _ hH ?_, ?_, ?_⟩
  · intro i
    rw [mul_div_assoc]
    have hnorm : ‖x i‖ ≤ A / H ^ i.val := (pi_norm_le_iff_of_nonneg (by positivity)).2
      fun a => happrox (i, a)
    change ‖Y.basis.equivFun (Y.basis.equivFun.symm (f i (x i)))‖ ≤ _
    rw [LinearEquiv.apply_symm_apply]
    exact ((hbounds x).1 i).trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  · have hsamp (i : Fin (k + 1)) (a : Fin d) :
        ∃ z : ℤ, ((r * q : ℕ) : ℝ) * Y.basis.equivFun (R i) a = (z : ℝ) := by
      change ∃ z : ℤ, ((r * q : ℕ) : ℝ) *
        Y.basis.equivFun (Y.basis.equivFun.symm (f i (y i))) a = (z : ℝ)
      rw [LinearEquiv.apply_symm_apply]
      apply (hbounds y).2 q _ i a
      intro i a
      refine ⟨z (i, a), ?_⟩
      dsimp only [y]
      field_simp
    apply denominatorMonotone Y (rational R hR (r * q) (Nat.mul_pos hr hq) hsamp)
    rw [Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hrQ) (by simpa using hqA) (Nat.cast_nonneg _) (by positivity)
  · funext i
    let P := realMatrix (T.project i)
    have hv : Y.basis.equivFun.symm (v i) ∈ stageSpace B L j i :=
      T.project_mem i _ (U.coefficients_mem j g i)
    have hvE : f i (v i) = v i := by
      simpa only [f, realMatrix, LinearEquiv.apply_symm_apply] using T.lift_fix i _ hv
    have he : P (v i) = v i := T.project_fix i _
    rw [Pi.add_apply, coordinate_ofArray, coordinate_ofArray]
    change v i = P (Y.basis.equivFun (Y.basis.equivFun.symm (f i (x i)))) +
      P (Y.basis.equivFun (Y.basis.equivFun.symm (f i (y i))))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← map_add, ← map_add]
    change v i = P (f i ((v i - y i) + y i))
    rw [sub_add_cancel, hvE, he]

private theorem stageConstantRepresentative
    (smooth : ∀ X hX (H A : ℝ), 0 < H →
      (∀ i : Fin (k + 1), ‖Y.basis.equivFun (X i)‖ ≤ A / H ^ i.val) →
      Y.smoothOn (U.ofArray j X hX).val (gridInterval H) A)
    (rational : ∀ X hX (r : ℕ), 0 < r →
      (∀ i a, ∃ z : ℤ, (r : ℝ) * Y.basis.equivFun (X i) a = (z : ℝ)) →
      Y.denominatorAtMost (U.ofArray j X hX).val r)
    (g : U.group j) {H A : ℝ} (hH : 0 < H) (hA : 0 ≤ A)
    (hq0 : ∀ (i : Fin (k + 1)), i ≠ 0 → C g i = 0)
    (hsize : ∀ a, |C g 0 a| ≤ A)
    (q : ℕ) (hq : 0 < q)
    (hden : ∀ a, ∃ z : ℤ, (q : ℝ) * C g 0 a = (z : ℝ)) :
    ∃ u : U.group j,
      (∀ p r, U.restrict j p r u = u) ∧
      Y.smoothOn u.val (gridInterval H) A ∧ Y.denominatorAtMost u.val q ∧ C u = C g := by
  let z := C g 0
  let Z := Y.basis.equivFun.symm z
  let X (i : Fin (k + 1)) := if i = 0 then Z else 0
  have hX (i : Fin (k + 1)) : X i ∈ stageSpace B L j i := by
    by_cases hi : i = 0
    · subst i
      simpa only [X, ite_true, Z, z, projectedCoordinates, realMatrix] using T.project_mem 0 _ (U.coefficients_mem j g 0)
    · simp [X, hi]
  let u := U.ofArray j X hX
  have hu (t : ℝ) : u.val t = N.exp Z := by
    rw [U.ofArray_value]
    simp [polynomialMap, X, smul_ite, Finset.sum_ite_eq']
  refine ⟨u, fun p r => ?_, smooth X hX H A hH ?_, rational X hX q hq ?_, ?_⟩
  · apply Subtype.ext
    rw [U.restrict_value]
    funext t
    change u.val ((r : ℝ) + (p : ℝ) * t) = u.val t
    rw [hu, hu]
  · intro i
    by_cases hi : i = 0
    · subst i
      rw [show X 0 = Z from ite_eq_left rfl]
      change ‖Y.basis.equivFun (Y.basis.equivFun.symm z)‖ ≤ A / H ^ (0 : ℕ)
      rw [LinearEquiv.apply_symm_apply, pow_zero, div_one]
      exact (pi_norm_le_iff_of_nonneg hA).2 hsize
    · simp only [X, ite_eq_right hi, map_zero, norm_zero]
      positivity
  · intro i a
    by_cases hi : i = 0
    · subst i
      rw [show X 0 = Z from ite_eq_left rfl]
      simpa only [Z, LinearEquiv.apply_symm_apply] using hden a
    · exact ⟨0, by simp [X, hi]⟩
  · funext i
    change C (U.ofArray j X hX) i = C g i
    rw [coordinate_ofArray]
    by_cases hi : i = 0
    · subst i
      rw [show X 0 = Z from ite_eq_left rfl]
      change realMatrix (T.project 0) (Y.basis.equivFun (Y.basis.equivFun.symm z)) = z
      rw [LinearEquiv.apply_symm_apply]
      exact T.project_fix 0 _
    · rw [hq0 i hi]
      simp [X, hi]

private theorem projectedPositiveDegreesVanish
    (sm : ∀ (g : U.group j) H A, Y.smoothOn g.val (gridInterval H) A →
      ∀ (i : Fin (k + 1)) a, |C g i a| ≤ ((d : ℝ) * Q * A) / H ^ i.val)
    (rat : ∀ (g : U.group j) R, Y.denominatorAtMost g.val R →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (Q : ℝ) ^ ((k + 1) * (d * d)) * R ∧
        ∀ i a, ∃ z : ℤ, (q : ℝ) * C g i a = (z : ℝ))
    (e ρ : U.group j) {A H W : ℝ} (hW : 0 < W)
    (hH : 1 ≤ H) (hgap : W * W < H)
    (he : Y.smoothOn e.val (gridInterval H) A) (hρ : Y.denominatorAtMost ρ.val A)
    (hsize : (d : ℝ) * Q * A ≤ W) (hden : (Q : ℝ) ^ ((k + 1) * (d * d)) * A ≤ W)
    (heq : C e +
      C ρ = 0) :
    (∀ i : Fin (k + 1), i ≠ 0 → C e i = 0) ∧
    (∀ a, |C e 0 a| ≤ W) ∧
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ W ∧
      ∀ a, ∃ z : ℤ, (q : ℝ) * C e 0 a = (z : ℝ) := by
  obtain ⟨q, hq, hqA, hqz⟩ := rat ρ A hρ
  have hz (i : Fin (k + 1)) (a : Fin d) :
      C e i a =
        -C ρ i a :=
    eq_neg_of_add_eq_zero_left (congrFun (congrFun heq i) a)
  have hzr (i : Fin (k + 1)) (a : Fin d) : ∃ z : ℤ,
      (q : ℝ) * C e i a = (z : ℝ) := by
    obtain ⟨z, hzq⟩ := hqz i a
    exact ⟨-z, by rw [hz, mul_neg, hzq, Int.cast_neg]⟩
  have hsm (i : Fin (k + 1)) (a : Fin d) :
      |C e i a| ≤ W / H ^ i.val :=
    (sm e H A he i a).trans
      (div_le_div_of_nonneg_right hsize (pow_nonneg (zero_le_one.trans hH) _))
  refine ⟨fun i hi => ?_, fun a => ?_, q, hq, hqA.trans hden, hzr 0⟩
  · funext a
    have hi' : 1 ≤ i.val := Nat.pos_of_ne_zero (fun hh => hi (Fin.ext hh))
    obtain ⟨z, hz'⟩ := hzr i a
    exact eq_zero_of_small_rational hi' hW hH hgap (hsm i a) ⟨z, q, hq, hqA.trans hden, hz'⟩
  · simpa only [Fin.val_zero, pow_zero, div_one] using hsm 0 a

end Stages

/-- Use the shared stage interface to perform the two quotient corrections. -/
theorem descendOneStage : descendOneStageStatement.{u,v} := by
  classical
  intro N k d Q M Y B L hL j T hQ X hX S r e ρ b V H A B₀ A₁ A₂ W
    hV hB₀ hW hH hgap hsize hden J hJ hWJ hS hcoeff hrel hsm hrad hsm' hrad'
  obtain ⟨U, hSmooth, hRat, hSystem⟩ := MiddleGluing.stageSystem Y B L hL
  obtain ⟨π, hπ, hker, _, hSmoothProj, hRatProj⟩ := hSystem j Q T
  let C := projectedCoordinates U Y.basis T
  let D (p : ℕ) := U.restrict j p (r p)
  let g := U.ofArray j X hX
  have hg : g.val = polynomialMap N X := U.ofArray_value j X hX
  have hcoeff' (i : Fin (k + 1)) (a : Fin d) :
      MiddleGluingScalarSpec.Approximable i.val B₀ V (C g i a) := by
    change MiddleGluingScalarSpec.Approximable i.val B₀ V (projectedCoordinates U Y.basis T
      (U.ofArray j X hX) i a)
    rw [coordinate_ofArray]
    exact hcoeff i a
  obtain ⟨E, R, hE, hR, hsplit⟩ :=
    splitStageCoordinates U T (hSmooth j) (hRat j) hQ g hV hB₀ hcoeff'
  let g₁ := E⁻¹ * g * R⁻¹
  have hsplit' : π g = π E * π R := by
    rw [hπ g, hπ E, hπ R, hsplit]
    rfl
  have hg₁ : π g₁ = 1 := by
    change π (E⁻¹ * g * R⁻¹) = 1
    rw [map_mul, map_mul, map_inv, map_inv, hsplit']
    simp
  have hD (p : ℕ) (f : U.group j) : (D p f).val = restrictGrid p (r p) f.val :=
    U.restrict_value j p (r p) f
  have hgD (p : ℕ) : π (D p g₁) = 1 := by
    apply (hker _).2
    rw [hD, ← U.restrict_value (j + 1) p (r p) ⟨g₁.val, (hker _).1 hg₁⟩]
    exact (U.restrict (j + 1) p (r p) ⟨g₁.val, (hker _).1 hg₁⟩).property
  let e₀ (p : ℕ) : U.group j := if hp : p ∈ S then
    ⟨e p, (U.mem_iff j _).2 (hrel p hp).1⟩ else 1
  let ρ₀ (p : ℕ) : U.group j := if hp : p ∈ S then
    ⟨ρ p, (U.mem_iff j _).2 (hrel p hp).2.1⟩ else 1
  let m (p : ℕ) : U.group j := if hp : p ∈ S then
    ⟨b p, U.middle j _ (hrel p hp).2.2.1⟩ else 1
  let e₁ (p : ℕ) := (D p E)⁻¹ * e₀ p
  let ρ₁ (p : ℕ) := ρ₀ p * (D p R)⁻¹
  have hnew (p : ℕ) (hp : p ∈ S) :
      Y.smoothOn (e₁ p).val (gridInterval H) A₁ ∧ Y.denominatorAtMost (ρ₁ p).val A₁ ∧
      (m p).val = b p ∧ π (m p) = 1 ∧ D p g₁ = e₁ p * m p * ρ₁ p := by
    obtain ⟨_, _, hb, he, hρ, heq⟩ := hrel p hp
    have he₀ : (e₀ p).val = e p := by simp [e₀, hp]
    have hρ₀ : (ρ₀ p).val = ρ p := by simp [ρ₀, hp]
    have hm : (m p).val = b p := by simp [m, hp]
    have hrel₀ : D p g = e₀ p * m p * ρ₀ p := by
      apply Subtype.ext
      change (D p g).val = (e₀ p).val * (m p).val * (ρ₀ p).val
      rw [hD, hg, he₀, hm, hρ₀]
      exact heq
    refine ⟨?_, ?_, hm, (hker _).2 (hm ▸ U.middle (j + 1) _ hb), ?_⟩
    · change Y.smoothOn ((D p E).val⁻¹ * (e₀ p).val) (gridInterval H) A₁
      rw [hD, he₀]
      exact hsm p hp _ _ hE he
    · change Y.denominatorAtMost ((ρ₀ p).val * (D p R).val⁻¹) A₁
      rw [hD, hρ₀]
      exact hrad p hp _ _ hR hρ
    · change D p (E⁻¹ * g * R⁻¹) = ((D p E)⁻¹ * e₀ p) * m p * (ρ₀ p * (D p R)⁻¹)
      rw [map_mul, map_mul, map_inv, map_inv, hrel₀]
      simp only [mul_assoc]
  let x (p : ℕ) := C (e₁ p) 0
  have hconst (p : ℕ) (hp : p ∈ S) :
      (∀ i : Fin (k + 1), i ≠ 0 → C (e₁ p) i = 0) ∧
      (∀ a, |x p a| ≤ W) ∧ ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ W ∧
        ∀ a, ∃ z : ℤ, (q : ℝ) * x p a = (z : ℝ) := by
    obtain ⟨he, hρ, _, hm, heq⟩ := hnew p hp
    have hmul : π (e₁ p) * π (ρ₁ p) = 1 := by
      simpa only [map_mul, hm, mul_one] using (congrArg π heq).symm.trans (hgD p)
    rw [hπ (e₁ p), hπ (ρ₁ p)] at hmul
    exact projectedPositiveDegreesVanish U T hSmoothProj (hRatProj hQ)
      (e₁ p) (ρ₁ p) hW hH hgap he hρ hsize hden (congrArg Multiplicative.toAdd hmul)
  obtain ⟨F, p₀, hp₀, hFS, hcard, hsame⟩ := boundedRationalFiber S J hJ x
    (fun p hp a => by
      obtain ⟨_, hn, q, hq, hqW, hz⟩ := hconst p hp
      exact ⟨(hn a).trans hWJ, q, hq, by exact_mod_cast hqW.trans hWJ, hz a⟩)
    (by simpa using hS)
  obtain ⟨hzero, hn, q, hq, hqW, hz⟩ := hconst p₀ (hFS hp₀)
  obtain ⟨u, hDu, hu, huq, huC⟩ :=
    stageConstantRepresentative U T (hSmooth j) (hRat j) (e₁ p₀)
      (zero_lt_one.trans_le hH) hW.le hzero hn q hq hz
  have huRat := denominatorMonotone Y huq hqW
  have hg₂ : π (u⁻¹ * g₁ * u) = 1 := by
    rw [map_mul, map_mul, map_inv, hg₁, mul_one, inv_mul_cancel]
  refine ⟨F, hFS, by simpa using hcard, (u⁻¹ * g₁ * u).val,
    (U.mem_iff _ _).1 ((hker _).1 hg₂), ?_⟩
  intro p hp
  obtain ⟨he, hρ, hmval, hm, heq⟩ := hnew p (hFS hp)
  have hDu' : D p u = u := hDu p (r p)
  have hsameC : C (e₁ p₀) = C (e₁ p) := by
    funext i
    by_cases hi : i = 0
    · subst i
      exact (hsame p hp).symm
    · rw [hzero i hi, (hconst p (hFS hp)).1 i hi]
  have hmatch : π (D p u) = π (e₁ p) := by
    rw [hDu', hπ u, hπ (e₁ p), huC]
    exact congrArg Multiplicative.ofAdd hsameC
  obtain ⟨heq', heker, hρker⟩ :=
    absorbConstant (D p) π g₁ u (e₁ p) (m p) (ρ₁ p) heq (hgD p) hm hmatch
  rw [hDu'] at heq' heker hρker
  refine ⟨(u⁻¹ * e₁ p).val, (ρ₁ p * u).val,
    (U.mem_iff _ _).1 ((hker _).1 heker), (U.mem_iff _ _).1 ((hker _).1 hρker),
    (hrel p (hFS hp)).2.2.1, hsm' _ _ hu he, hrad' _ _ huRat hρ, ?_⟩
  have hval := congrArg Subtype.val heq'
  change (D p (u⁻¹ * g₁ * u)).val =
    (u⁻¹ * e₁ p).val * (m p).val * (ρ₁ p * u).val at hval
  rwa [hD, hmval] at hval

end

end LocalUniformity.MiddleGluingLocalStep
