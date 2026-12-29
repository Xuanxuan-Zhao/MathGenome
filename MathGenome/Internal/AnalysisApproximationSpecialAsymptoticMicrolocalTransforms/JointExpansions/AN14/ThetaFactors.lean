import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ThetaFactors
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ThetaSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_EULER_PRODUCT
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.MetricSpace.Algebra
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex Filter MeasureTheory
open scoped Real
namespace JointExpansions.AN14
open private Durfee.term Durfee.invariant Durfee.majorant Durfee.factor_ne from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.DurfeeIdentity
namespace Triple
variable {q x : ℂ}

/- Group the Euler double sum by difference of indices and their minimum. -/
private def diag : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (p.1.toNat + p.2, (-p.1).toNat + p.2)
  invFun p := ((p.1 : ℤ) - p.2, min p.1 p.2)
  left_inv := by rintro ⟨j,k⟩; ext <;> simp <;> omega
  right_inv := by rintro ⟨j,k⟩; ext <;> simp <;> omega

/- The upstream Durfee proof gives invariance under changing the rectangular offset. -/
private lemma rect {Q : ℂ} (h : ‖Q‖ < 1) (n : ℕ) :
    HasSum (Durfee.term Q n) (1 / qProdInf Q Q) := by
  obtain ⟨b,hb,hle⟩ := Durfee.majorant h
  have hs : Summable (Durfee.term Q n) := .of_norm_bounded hb (hle n)
  have he : ∑' k, Durfee.term Q n k = 1 / qProdInf Q Q := by
    induction n with
    | zero =>
      simpa [Durfee.term, div_eq_mul_inv, sq, mul_assoc] using (durfeeIdentity h).1.tsum_eq
    | succ n ih =>
      rw [← Durfee.invariant h n]
      exact ih (.of_norm_bounded hb (hle n))
  exact he ▸ hs.hasSum

private def A (q x : ℂ) (n : ℕ) := q^(n^2) * x^n / qProd (q^2) (q^2) n

private lemma expansion (h : ‖q^2‖ < 1) (x : ℂ) :
    HasSum (A q x) (qProdInf (-(q*x)) (q^2)) := by
  convert (eulerProduct h (q*x)).1 using 1
  funext n
  have e : 2 * (n * (n-1) / 2) + n = n^2 := by
    have hd : 2 ∣ n * (n-1) := by
      rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
      · exact dvd_mul_of_dvd_left (by omega) _
      · exact dvd_mul_of_dvd_right (by omega) _
    rw [Nat.mul_div_cancel' hd]
    cases n <;> simp <;> ring
  rw [A, mul_pow, ← mul_assoc, ← pow_mul, ← pow_add, e]

private lemma pair (hx : x ≠ 0) (n k : ℕ) :
    A q x (n+k) * A q x⁻¹ k =
      q^(n^2) * x^n * Durfee.term (q^2) n k := by
  unfold A Durfee.term
  rw [← pow_mul, pow_add x, inv_pow, div_eq_mul_inv, div_eq_mul_inv]
  have he : q^((n+k)^2) * q^(k^2) = q^(n^2) * q^(2*(k^2+n*k)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  calc
    _ = (q^((n+k)^2) * q^(k^2)) * x^n * (x^k * (x^k)⁻¹) *
        (qProd (q^2) (q^2) k)⁻¹ * (qProd (q^2) (q^2) (n+k))⁻¹ := by ring
    _ = _ := by rw [he, mul_inv_cancel₀ (pow_ne_zero _ hx)]; ring

private lemma coeff (hx : x ≠ 0) (j : ℤ) (k : ℕ) :
    A q x (diag (j,k)).1 * A q x⁻¹ (diag (j,k)).2 =
    q^(j^2) * x^j * Durfee.term (q^2) j.natAbs k := by
  cases j with
  | ofNat n =>
    have hh : (-(Int.ofNat n)).toNat = 0 := by change (-(n : ℤ)).toNat = 0; omega
    simp only [diag, Equiv.coe_fn_mk, hh]
    change A q x (n+k) * A q x⁻¹ (0+k) = q^((n : ℤ)^2) * x^(n : ℤ) * Durfee.term (q^2) n k
    rw [zero_add, ← Nat.cast_pow, zpow_natCast, zpow_natCast, pair hx]
  | negSucc n =>
    rw [mul_comm]
    have hp := pair (q := q) (inv_ne_zero hx) (n+1) k
    rw [inv_inv] at hp
    change A q x⁻¹ (n+1+k) * A q x (0+k) = q^((-((n+1 : ℕ) : ℤ))^2) * x^(-((n+1 : ℕ) : ℤ)) * Durfee.term (q^2) (n+1) k
    rw [zero_add, neg_sq, ← Nat.cast_pow, zpow_natCast, zpow_neg, zpow_natCast, hp, inv_pow]

lemma series (h : ‖q^2‖ < 1) (hx : x ≠ 0) :
    HasSum (fun j : ℤ => q^(j^2) * x^j)
      (qProdInf (q^2) (q^2) * qProdInf (-(q*x)) (q^2) * qProdInf (-(q*x⁻¹)) (q^2)) := by
  have a := expansion h x
  have b := expansion h x⁻¹
  have d := diag.hasSum_iff.mpr (a.mul b (summable_mul_of_summable_norm
    a.summable.norm b.summable.norm))
  rw [mul_assoc]
  apply (d.mul_left _).prod_fiberwise
  intro j
  have hn : qProdInf (q^2) (q^2) ≠ 0 := qProdInf_ne_zero h fun i => by
    rw [← pow_succ']
    exact Durfee.factor_ne h i
  simp only [Function.comp_apply, coeff hx]
  convert ((rect h j.natAbs).mul_left (q^(j^2) * x^j)).mul_left (qProdInf (q^2) (q^2)) using 1
  field_simp

/- Restriction to the unit circle recovers each coefficient by Fourier orthogonality. -/
open AddCircle in
lemma extract {P : ℂ → ℂ} {c : ℤ → ℂ}
    (h : ∀ x : ℂ, x ≠ 0 → HasSum (fun j : ℤ => c j * x^j) (P x)) (n : ℤ) :
    fourierCoeff (fun t : AddCircle 1 => P t.toCircle) n = c n := by
  let F := fun j (t : AddCircle 1) => fourier (-n) t • (c j * fourier j t)
  have hi (j) : Integrable (F j) haarAddCircle :=
    (show Continuous (F j) by unfold F; fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Summable fun j => ∫ t, ‖F j t‖ ∂haarAddCircle := by
    simpa [F, norm_smul, norm_mul, fourier_apply, Circle.norm_coe] using
      (h 1 one_ne_zero).summable.norm
  have ht (t : AddCircle 1) : ∑' j, F j t = fourier (-n) t • P t.toCircle := by
    simpa only [F, fourier_apply, toCircle_zsmul, Circle.coe_zpow] using
      ((h t.toCircle (Circle.coe_ne_zero _)).const_smul (fourier (-n) t)).tsum_eq
  have he (j) : (∫ t, F j t ∂haarAddCircle) = c j * (Pi.single j 1 : ℤ → ℂ) n := by
    change fourierCoeff (fun t : AddCircle 1 => c j * fourier j t) n = _
    rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  have H := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [ht, he] at H
  rw [fourierCoeff, ← H, tsum_eq_single n]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]

def value (Q a x : ℂ) :=
  qProdInf Q Q * qProdInf (a*x) Q * qProdInf (a*x⁻¹) Q

lemma uniform {Q : ℂ} (h : ‖Q‖ < 1) (a : ℂ) (X : ℂ → ℂ)
    (hc : Continuous X) (hn : ∀ z, X z ≠ 0) :
    HasProdLocallyUniformlyOn
      (fun n z => (1 - Q * Q^n) * (1 - a*X z * Q^n) * (1 - a*(X z)⁻¹ * Q^n))
      (fun z => value Q a (X z)) Set.univ := by
  have hp (u : ℂ → ℂ) (hu : Continuous u) :=
    hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp ((qProd_hasProd h).comp u (Set.mapsTo_univ _ Set.univ) hu.continuousOn)
  have hd (u : ℂ → ℂ) (hu : Continuous u) :=
    ((qProdInf_entire h).continuous.comp hu).continuousOn (s := Set.univ)
  have ca : Continuous (fun z => a * X z) := continuous_const.mul hc
  have cb : Continuous (fun z => a * (X z)⁻¹) := continuous_const.mul (hc.inv₀ hn)
  have cq : Continuous (fun _ : ℂ => Q) := continuous_const
  have H := ((hp _ cq).mul₀ (hp _ ca) (hd _ cq) (hd _ ca)).mul₀
    (hp _ cb) ((hd _ cq).mul (hd _ ca)) (hd _ cb)
  unfold HasProdLocallyUniformlyOn
  simp only [Finset.prod_mul_distrib]
  exact H

lemma oddUniform (h : ‖q^2‖ < 1) (X : ℂ → ℂ)
    (hc : Continuous X) (hn : ∀ z, X z ≠ 0) :
    HasProdLocallyUniformlyOn (fun n z => tripleFactor q (X z) n)
      (fun z => value (q^2) (-q) (X z)) Set.univ := by
  convert uniform h (-q) X hc hn using 1
  funext n z
  unfold tripleFactor
  rw [pow_add, pow_add, pow_mul]
  ring

lemma evenUniform (h : ‖q^2‖ < 1) (X : ℂ → ℂ)
    (hc : Continuous X) (hn : ∀ z, X z ≠ 0) :
    HasProdLocallyUniformlyOn (fun n z => sineFactor q (X z) n)
      (fun z => value (q^2) (q^2) (X z)) Set.univ := by
  convert uniform h (q^2) X hc hn using 1
  funext n z
  unfold sineFactor
  rw [pow_add, pow_mul]
  ring

lemma small (h : ‖q‖ < 1) : ‖q^2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) h (by decide)

end Triple
open Triple

theorem tripleLaurent : Specs.tripleLaurent := by
  intro q _ h x hx
  rw [((oddUniform (small h) (fun _ => x) continuous_const (fun _ => hx)).hasProd
    (Set.mem_univ 0)).tprod_eq]
  simpa only [value, neg_mul] using series (small h) hx

theorem uniqueLaurent : Specs.uniqueLaurent := by
  intro q hq h c hc
  have he (j : ℤ) : c j = q^(j^2) :=
    (extract hc j).symm.trans (extract (P := fun x => ∏' n, tripleFactor q x n)
      (c := fun i => q^(i^2)) (fun _ hx => tripleLaurent hq h hx) j)
  exact ⟨by simp [he], he⟩

lemma nome_small {τ : ℂ} (h : 0 < τ.im) : ‖nome τ‖ < 1 := by
  rw [nome, norm_exp, Real.exp_lt_one_iff]
  simp [mul_re, mul_im, Real.pi_pos, h]

private lemma theta3_value {τ : ℂ} (h : 0 < τ.im) (z : ℂ) :
    theta3 τ z = value (nome τ ^ 2) (-nome τ) (thetaX z) := by
  have hs := (series (small (nome_small h)) (exp_ne_zero (2 * I * z))).tsum_eq
  unfold value thetaX
  simp only [neg_mul]
  rw [← hs]
  apply tsum_congr
  intro j
  rw [theta3Term, ← exp_int_mul (2 * I * z)]
  congr 2
  ring

theorem theta3Product : Specs.theta3Product := by
  intro τ h
  rw [funext (theta3_value h)]
  exact oddUniform (small (nome_small h)) thetaX (by unfold thetaX; fun_prop)
    (fun _ => exp_ne_zero _)

private lemma shift_value (hq : q ≠ 0) (h : ‖q^2‖ < 1) (x : ℂ) :
    value (q^2) (-q) (-q*x) = (1 - x⁻¹) * value (q^2) (q^2) x := by
  unfold value
  rw [show -q * (-q*x) = q^2*x by ring,
    show -q * (-q*x)⁻¹ = x⁻¹ by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr hq), one_mul],
    qProdInf_shift x⁻¹ h]
  ring

private lemma sine (z : ℂ) : -I * exp (I*z) * (1 - (thetaX z)⁻¹) = 2 * sin z := by
  rw [thetaX, ← exp_neg, mul_sub, mul_one, mul_assoc, ← exp_add,
    show I*z + -(2*I*z) = -z*I by ring, Complex.sin, mul_comm I z]
  ring

theorem theta1Product : Specs.theta1Product := by
  intro τ h
  have H := evenUniform (small (nome_small h)) thetaX (by unfold thetaX; fun_prop)
    (fun _ => exp_ne_zero _)
  have he (z : ℂ) : (∏' n, sineFactor (nome τ) (thetaX z) n) =
      value (nome τ ^ 2) (nome τ ^ 2) (thetaX z) :=
    (H.hasProd (Set.mem_univ z)).tprod_eq
  constructor
  · simp_rw [he]
    exact H
  intro z
  have hx : thetaX (z + π * τ / 2 + π / 2) = -nome τ * thetaX z := by
    unfold thetaX nome
    rw [show 2*I*(z + π*τ/2 + π/2) = (π*I*τ + π*I) + 2*I*z by ring,
      exp_add, exp_add, exp_pi_mul_I]
    ring
  rw [theta1_shifted, theta4, theta3_value h, hx,
    shift_value (q := nome τ) (exp_ne_zero _) (small (nome_small h)), exp_add, he, quarterNome]
  linear_combination exp (π*I*τ/4) * value (nome τ ^ 2) (nome τ ^ 2) (thetaX z) * sine z

end JointExpansions.AN14
