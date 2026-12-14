import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.DistinguishedFactors
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeK
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Group.Units.Equiv

open scoped BigOperators
open Finset

namespace LocalUniformity.DistinguishedFactors

open private expect_prod ofReal_expect expect_mul_conjugate faceProduct_cons faceProduct_zero
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeK
open private norm_expect_mul_star_sq_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

noncomputable section

private def derivative {A : Type*} [Add A] (f : A → ℂ) (d : A) (x : A) : ℂ :=
  f x * conjugate (f (x + d))

private theorem norm_derivative_le_one {A : Type*} [Add A] (f : A → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (d x : A) : ‖derivative f d x‖ ≤ 1 := by
  simpa [derivative, conjugate, norm_mul] using
    mul_le_mul (hf x) (hf (x + d)) (norm_nonneg _) zero_le_one

private theorem faceProduct_derivative {A : Type*} [AddCommGroup A] {n : ℕ}
    (f : A → ℂ) (d x : A) (h : Fin n → A) :
    CubeK.faceProduct (derivative f d) h x = CubeK.faceProduct f (Fin.cons d h) x := by
  rw [faceProduct_cons]
  simp only [CubeK.faceProduct, CubeKSpec.faceProduct, CubeSpec.cornerProduct, derivative]
  rw [show conjugate = (starRingEnd ℂ : ℂ → ℂ) from rfl, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  have hx : CubeSpec.position x h s + d = CubeSpec.position (x + d) h s := by
    unfold CubeSpec.position
    abel
  rw [hx]
  by_cases hs : Even s.card <;> simp [CubeSpec.conjugateAt, hs, conjugate]

variable {K : Type*} [Fintype K] [CommRing K]

private def shear (c : K) : K × K ≃ K × K where
  toFun p := (p.1 + c * p.2, p.2)
  invFun p := (p.1 - c * p.2, p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

private theorem expect_shear (c : K) (F : K × K → ℂ) :
    (𝔼 xy, F xy) = 𝔼 t, 𝔼 y, F (t - c * y, y) := by
  calc
    _ = 𝔼 p : K × K, F ((shear c).symm p) :=
      Fintype.expect_equiv (shear c) _ _ (fun p => by simp)
    _ = _ := expect_prod _

private theorem remove_factor (c : K) (g : K → ℂ) (hg : ∀ t, ‖g t‖ ≤ 1)
    (F : K × K → ℂ) :
    ‖𝔼 xy : K × K, g (xy.1 + c * xy.2) * F xy‖ ^ 2 ≤
      𝔼 h : K, ‖𝔼 xy : K × K, F xy * conjugate (F (xy.1 + -c * h, xy.2 + h))‖ := by
  let A : K → K → ℂ := fun t y => F (t - c * y, y)
  have hfirst : (𝔼 xy : K × K, g (xy.1 + c * xy.2) * F xy) =
      𝔼 t : K, g t * (𝔼 y : K, A t y) := by
    rw [expect_shear c]
    apply Finset.expect_congr rfl
    intro t _
    simp [A, Finset.mul_expect]
  have hcs : ‖𝔼 t : K, g t * (𝔼 y : K, A t y)‖ ^ 2 ≤
      𝔼 t : K, ‖𝔼 y : K, A t y‖ ^ 2 := by
    have h := norm_expect_mul_star_sq_le g (fun t => star (𝔼 y : K, A t y))
    simp only [star_star, norm_star] at h
    refine h.trans (mul_le_of_le_one_left (expect_nonneg fun _ _ => sq_nonneg _) ?_)
    rw [← Fintype.expect_const (ι := K) (1 : ℝ)]
    exact expect_le_expect fun t _ => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hg t) 2
  have hexpand : (↑(𝔼 t : K, ‖𝔼 y : K, A t y‖ ^ 2) : ℂ) =
      𝔼 h : K, 𝔼 xy : K × K, F xy * conjugate (F (xy.1 + -c * h, xy.2 + h)) := by
    rw [ofReal_expect]
    simp_rw [← expect_mul_conjugate]
    have htranslate (t y : K) :
        (𝔼 z : K, A t y * conjugate (A t z)) =
          𝔼 h : K, A t y * conjugate (A t (y + h)) := by
      exact Fintype.expect_equiv (Equiv.addLeft y).symm _ _ (fun z => by simp)
    simp_rw [htranslate]
    conv_lhs =>
      enter [2, t]
      rw [Finset.expect_comm]
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro h _
    rw [expect_shear c]
    apply Finset.expect_congr rfl
    intro t _
    apply Finset.expect_congr rfl
    intro y _
    dsimp [A]
    rw [show t - c * (y + h) = t - c * y + -c * h by ring]
  rw [hfirst]
  refine hcs.trans ?_
  have hn : 0 ≤ 𝔼 t : K, ‖𝔼 y : K, A t y‖ ^ 2 :=
    expect_nonneg fun _ _ => sq_nonneg _
  simpa only [← hexpand, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] using
    (RCLike.norm_expect_le (K := ℂ) (s := univ) (f := fun h : K =>
      𝔼 xy : K × K, F xy * conjugate (F (xy.1 + -c * h, xy.2 + h))))

private theorem expect_pow_two_pow {A : Type*} [Fintype A] [Nonempty A] (n : ℕ)
    (u : A → ℝ) :
    (𝔼 a, u a) ^ (2 ^ n : ℕ) ≤ 𝔼 a, u a ^ (2 ^ n : ℕ) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
      have h := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset A) u (fun _ => 1)
      simp only [mul_one, one_pow, Fintype.expect_const] at h
      rw [pow_succ, mul_comm (2 ^ n), pow_mul]
      calc
        _ ≤ (𝔼 a, u a ^ 2) ^ (2 ^ n : ℕ) :=
          pow_le_pow_left₀ (sq_nonneg _) h _
        _ ≤ _ := by simpa only [pow_mul] using ih (fun a => u a ^ 2)

private def correlation {n : ℕ} (c : Fin n → K)
    (f v : K → ℂ) (g : Fin n → K → ℂ) : ℂ :=
  𝔼 xy : K × K, f xy.1 * v xy.2 * ∏ i, g i (xy.1 + c i * xy.2)

private theorem correlation_succ {n : ℕ} (c : Fin (n + 1) → K)
    (f v : K → ℂ) (g : Fin (n + 1) → K → ℂ) (hg : ∀ z, ‖g 0 z‖ ≤ 1) :
    ‖correlation c f v g‖ ^ 2 ≤
      𝔼 d : K, ‖correlation (Fin.tail c) (derivative f (-c 0 * d)) (derivative v d)
        (fun i => derivative (g i.succ) ((c i.succ - c 0) * d))‖ := by
  let F : K × K → ℂ := fun xy =>
    f xy.1 * v xy.2 * ∏ i : Fin n, g i.succ (xy.1 + c i.succ * xy.2)
  have hB : correlation c f v g = 𝔼 xy : K × K, g 0 (xy.1 + c 0 * xy.2) * F xy := by
    apply Finset.expect_congr rfl
    intro xy _
    simp only [Fin.prod_univ_succ, F]
    ac_rfl
  rw [hB]
  refine (remove_factor (c 0) (g 0) hg F).trans_eq ?_
  apply Finset.expect_congr rfl
  intro d _
  congr 1
  apply Finset.expect_congr rfl
  intro xy _
  simp only [F, derivative, show conjugate = (starRingEnd ℂ : ℂ → ℂ) from rfl,
    map_mul, map_prod, Fin.tail]
  rw [Finset.prod_mul_distrib]
  have harg (i : Fin n) :
      xy.1 + -c 0 * d + c i.succ * (xy.2 + d) =
        xy.1 + c i.succ * xy.2 + (c i.succ - c 0) * d := by ring
  simp_rw [harg]
  ac_rfl

private def meanFaceNorm {n : ℕ} (f : K → ℂ) (h : Fin n → K) : ℝ :=
  ‖𝔼 x, CubeK.faceProduct f h x‖

private def slopeShifts {n : ℕ} (c : Fin n → K) (h : Fin n → K) : Fin n → K :=
  fun i => -c i * h i

private def pairedFaceAverage {n : ℕ} (c : Fin n → K) (f v : K → ℂ) : ℝ :=
  𝔼 h : Fin n → K, meanFaceNorm f (slopeShifts c h) * meanFaceNorm v h

private theorem pairedFaceAverage_succ {n : ℕ} (c : Fin (n + 1) → K) (f v : K → ℂ) :
    (𝔼 d : K, pairedFaceAverage (Fin.tail c) (derivative f (-c 0 * d)) (derivative v d)) =
      pairedFaceAverage c f v := by
  unfold pairedFaceAverage
  rw [← expect_prod (fun p : K × (Fin n → K) =>
    meanFaceNorm (derivative f (-c 0 * p.1)) (slopeShifts (Fin.tail c) p.2) *
      meanFaceNorm (derivative v p.1) p.2)]
  apply Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => K))
  rintro ⟨d, h⟩
  change meanFaceNorm (derivative f (-c 0 * d)) (slopeShifts (Fin.tail c) h) *
      meanFaceNorm (derivative v d) h =
    meanFaceNorm f (slopeShifts c (Fin.cons d h)) * meanFaceNorm v (Fin.cons d h)
  have hshifts : slopeShifts c (Fin.cons d h) =
      Fin.cons (-c 0 * d) (slopeShifts (Fin.tail c) h) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [slopeShifts, Fin.tail]
  rw [hshifts]
  simp only [meanFaceNorm, faceProduct_derivative]

/-- Successive Cauchy–Schwarz leaves two face averages with coupled shifts. -/
private theorem correlation_pow_le_faces {n : ℕ} (c : Fin n → K)
    (f v : K → ℂ) (g : Fin n → K → ℂ) (hg : ∀ i z, ‖g i z‖ ≤ 1) :
    ‖correlation c f v g‖ ^ (2 ^ n : ℕ) ≤ pairedFaceAverage c f v := by
  induction n generalizing f v with
  | zero =>
    classical
    simp only [correlation, pairedFaceAverage, meanFaceNorm, faceProduct_zero,
      Fintype.expect_const, pow_zero, pow_one, Finset.univ_eq_empty, prod_empty, mul_one]
    rw [expect_prod]
    simp_rw [← Finset.mul_expect]
    rw [← Finset.expect_mul, norm_mul]
  | succ n ih =>
    let u : K → ℝ := fun d =>
      ‖correlation (Fin.tail c) (derivative f (-c 0 * d)) (derivative v d)
        (fun i => derivative (g i.succ) ((c i.succ - c 0) * d))‖
    calc
      _ = (‖correlation c f v g‖ ^ 2) ^ (2 ^ n : ℕ) := by
        rw [← pow_mul, pow_succ, mul_comm (2 ^ n)]
      _ ≤ (𝔼 d, u d) ^ (2 ^ n : ℕ) :=
        pow_le_pow_left₀ (sq_nonneg _) (correlation_succ c f v g (hg 0)) _
      _ ≤ 𝔼 d, u d ^ (2 ^ n : ℕ) := expect_pow_two_pow n u
      _ ≤ 𝔼 d : K, pairedFaceAverage (Fin.tail c) (derivative f (-c 0 * d))
          (derivative v d) := by
        apply expect_le_expect
        intro d _
        exact ih _ _ _ _ (fun i => norm_derivative_le_one _ (hg i.succ) _)
      _ = _ := pairedFaceAverage_succ c f v

theorem twoDistinguishedFactors : DistinguishedFactorsSpec.twoDistinguishedFactorsStatement := by
  intro S _ r hr c f v g hg
  let b : Fin r → ZMod S := fun i => c i
  change ‖correlation b f v g‖ ≤ CubeSpec.groupGowers (r + 1) f * CubeSpec.groupGowers (r + 1) v
  have hnonneg (u : ZMod S → ℂ) : 0 ≤ CubeSpec.groupGowers (r + 1) u :=
    Real.rpow_nonneg (Box.groupCube_nonneg u (Nat.succ_pos r)).2 _
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (hnonneg f) (hnonneg v))
    (show (2 ^ (r + 1) : ℕ) ≠ 0 by positivity)).mp
  have hperm : (𝔼 h : Fin r → ZMod S, meanFaceNorm f (slopeShifts b h) ^ 2) =
      𝔼 h : Fin r → ZMod S, meanFaceNorm f h ^ 2 := by
    apply Fintype.expect_equiv (Equiv.piCongrRight fun i => (-c i).mulLeft)
    intro h
    rfl
  have hbound := correlation_pow_le_faces b f v g hg
  calc
    _ = (‖correlation b f v g‖ ^ (2 ^ r : ℕ)) ^ 2 := by rw [← pow_mul, pow_succ]
    _ ≤ pairedFaceAverage b f v ^ 2 := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hbound _
    _ ≤ (𝔼 h : Fin r → ZMod S, meanFaceNorm f (slopeShifts b h) ^ 2) *
        (𝔼 h : Fin r → ZMod S, meanFaceNorm v h ^ 2) :=
      Finset.expect_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
      rw [hperm, mul_pow]
      exact congrArg₂ (· * ·) (CubeK.parallelFaceSquare r hr f) (CubeK.parallelFaceSquare r hr v)

end

end LocalUniformity.DistinguishedFactors
