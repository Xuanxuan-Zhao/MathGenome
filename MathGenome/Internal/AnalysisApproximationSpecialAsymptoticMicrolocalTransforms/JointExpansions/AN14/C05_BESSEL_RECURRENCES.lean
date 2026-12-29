import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C05_BESSEL_RECURRENCES
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_SECOND
import Batteries.Tactic.OpenPrivate

open Complex Filter
open scoped Topology Real
noncomputable section
namespace JointExpansions.AN14
open private Joint Joint.arg Joint.ord localConv regular jJoint iJoint yJoint kJoint from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderRemoval
open private sum_step euler from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_FIRST

namespace Adjacent

private def Steps (F : ℂ → ℂ → ℂ) (s t a z : ℂ) : Prop :=
  z * deriv (F a) z - a * F a z = s * z * F (a+1) z ∧
  z * deriv (F a) z + a * F a z = t * z * F (a-1) z

private lemma finish {F : ℂ → ℂ → ℂ} {s t : ℂ}
    (hd : ∀ a z : ℂ, z ∈ slitPlane → DifferentiableAt ℂ (F a) z)
    (h : ∀ a z : ℂ, z ∈ slitPlane → Steps F s t a z) : Specs.adjacentOrders F s t := by
  intro a z hz
  obtain ⟨hp, hm⟩ := h a z hz
  have hn := slitPlane_ne_zero hz
  have aux (b c : ℂ) (he : z * deriv (F a) z + b * F a z = z * c) :
      HasDerivAt (fun w : ℂ => w ^ b * F a w) (z ^ b * c) z := by
    have d := ((hasDerivAt_id' z).cpow_const (c := b) hz).mul (hd a z hz).hasDerivAt
    convert d using 1
    rw [cpow_sub _ _ hn, cpow_one]
    field_simp
    linear_combination -z ^ b * he
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_left_comm]
    apply aux
    linear_combination hp
  · rw [mul_assoc, mul_left_comm]
    apply aux
    linear_combination hm
  · apply mul_left_cancel₀ hn
    linear_combination hp + hm
  · apply (div_eq_iff hn).mpr
    linear_combination hm - hp

private lemma up (s a z : ℂ) (hz : z ∈ slitPlane) (k : ℕ) :
    z * deriv (cylinderTerm s a (k+1)) z - a * cylinderTerm s a (k+1) z =
      s * z * cylinderTerm s (a+1) k z := by
  rw [euler s a _ z hz]
  have hp : (z/2)^((↑(2*(k+1)) : ℂ) + a) =
      (z/2)^((↑(2*k) : ℂ) + (a+1)) * (z/2) := by
    rw [show (↑(2*(k+1)) : ℂ) + a = (↑(2*k) : ℂ) + (a+1) + 1 by push_cast; ring,
      cpow_add _ _ (div_ne_zero (slitPlane_ne_zero hz) (by norm_num)), cpow_one]
  unfold cylinderTerm
  rw [hp, pow_succ, Nat.factorial_succ, Nat.cast_mul (k+1) k.factorial, Nat.cast_succ,
    show (k : ℂ) + 1 + a = k + (a + 1) by ring]
  push_cast
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [← sub_mul, add_sub_cancel_right]
  field_simp

private lemma down (s a z : ℂ) (hz : z ∈ slitPlane) (k : ℕ) :
    z * deriv (cylinderTerm s a k) z + a * cylinderTerm s a k z =
      1 * z * cylinderTerm s (a-1) k z := by
  rw [euler s a _ z hz]
  have hp : (z/2)^((↑(2*k) : ℂ) + a) =
      (z/2)^((↑(2*k) : ℂ) + (a-1)) * (z/2) := by
    conv => lhs; rw [show (↑(2*k) : ℂ) + a = (↑(2*k) : ℂ) + (a-1) + 1 by ring,
      cpow_add _ _ (div_ne_zero (slitPlane_ne_zero hz) (by norm_num)), cpow_one]
  have hg : (Gamma (k+a))⁻¹ = (k+a) * (Gamma (k+a+1))⁻¹ := by
    by_cases hw : (k : ℂ)+a = 0
    · simp [hw]
    rw [Gamma_add_one _ hw, mul_inv, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
  unfold cylinderTerm
  rw [hp, show (k : ℂ) + (a-1) + 1 = k+a by ring]
  simp only [div_eq_mul_inv, mul_inv_rev, hg]
  push_cast
  ring

private lemma first (s : ℂ) (F : ℂ → ℂ → ℂ)
    (hs : ∀ a z : ℂ, z ∈ slitPlane → HasSum (fun k => cylinderTerm s a k z) (F a z))
    (a z : ℂ) (hz : z ∈ slitPlane) : Steps F s 1 a z := by
  have hd := sum_step s a 0 (F a) (by simpa using hs a) z hz
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hd
  have h := (hs a z hz).mul_left a
  constructor
  · have ht := (hasSum_nat_add_iff' 1).mpr ((hd.mul_left z).sub h)
    simp only [Finset.sum_range_one, up s a z hz, euler s a 0 z hz,
      mul_zero, Nat.cast_zero, zero_add, sub_self, sub_zero] at ht
    exact ht.unique ((hs (a+1) z hz).mul_left (s*z))
  · have ht := (hd.mul_left z).add h
    simp only [down s a z hz] at ht
    exact ht.unique ((hs (a-1) z hz).mul_left (1*z))

private lemma argDiff {F} (h : Joint F) (a z : ℂ) (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (F a) z :=
  (Joint.arg h a).differentiableAt (isOpen_slitPlane.mem_nhds hz)

private lemma extend {F} (h : Joint F) {s t : ℂ} (a z : ℂ) (hz : z ∈ slitPlane)
    (he : ∀ w, orderSin w ≠ 0 → Steps F s t w z) : Steps F s t a z := by
  have hu := localConv (F := F) isOpen_slitPlane a
    (nhdsWithin_le_nhds (s := {a}ᶜ)) fun w hw => (h (a,w) hw).continuousAt
  have hd := (hu.deriv (Eventually.of_forall (Joint.arg h)) isOpen_slitPlane).tendsto_at hz
  have ha : Tendsto (fun w => w) (𝓝[≠] a) (𝓝 a) := nhdsWithin_le_nhds
  have hc := fun b => (Joint.ord h hz b).continuousAt.tendsto
  have h₁ := hd.const_mul z
  have h₂ := ha.mul (hu.tendsto_at hz)
  constructor
  · exact tendsto_nhds_unique_of_eventuallyEq (h₁.sub h₂)
      (((hc (a+1)).comp (ha.add_const 1)).const_mul (s*z))
      ((regular a).mono fun w hw => (he w hw).1)
  · exact tendsto_nhds_unique_of_eventuallyEq (h₁.add h₂)
      (((hc (a-1)).comp (ha.sub_const 1)).const_mul (t*z))
      ((regular a).mono fun w hw => (he w hw).2)

private lemma jStep : ∀ a z, z ∈ slitPlane → Steps besselJ (-1) 1 a z := first (-1) besselJ (fun a z hz => (first_series a z hz).1)
private lemma iStep : ∀ a z, z ∈ slitPlane → Steps besselI 1 1 a z := first 1 besselI (fun a z hz => (first_series a z hz).2)

private lemma secondStep (a z : ℂ) (hz : z ∈ slitPlane) (ha : orderSin a ≠ 0) :
    Steps besselY (-1) 1 a z ∧ Steps besselK (-1) (-1) a z := by
  have hp : orderSin (a+1) = -orderSin a := by
    rw [orderSin, mul_add, mul_one, sin_add_pi, orderSin]
  have hm : orderSin (a-1) = -orderSin a := by
    rw [orderSin, mul_sub, mul_one, sin_sub_pi, orderSin]
  have qp (N : ℂ → ℂ → ℂ) : orderQuot N (a+1) z = -(N (a+1) z / orderSin a) := by
    simp [orderQuot, hp, ha, div_neg]
  have qm (N : ℂ → ℂ → ℂ) : orderQuot N (a-1) z = -(N (a-1) z / orderSin a) := by
    simp [orderQuot, hm, ha, div_neg]
  have q (N : ℂ → ℂ → ℂ) : orderQuot N a = fun w => N a w / orderSin a := by
    funext w
    simp [orderQuot, ha]
  have ep : -(a+1) = -a-1 := by ring
  have em : -(a-1) = -a+1 := by ring
  constructor
  · have d := ((((argDiff jJoint a z hz).hasDerivAt.const_mul (cos (π*a))).sub
      (argDiff jJoint (-a) z hz).hasDerivAt).div_const (orderSin a))
    unfold Steps besselY
    rw [q, qp, qm]
    unfold yNum
    simp only [Pi.sub_apply] at d
    rw [d.deriv, mul_add (π : ℂ) a, mul_one, cos_add_pi, mul_sub (π : ℂ) a, mul_one, cos_sub_pi, ep, em]
    constructor
    · linear_combination (cos (π*a) / orderSin a) * (jStep a z hz).1 -
        (1 / orderSin a) * (jStep (-a) z hz).2
    · linear_combination (cos (π*a) / orderSin a) * (jStep a z hz).2 -
        (1 / orderSin a) * (jStep (-a) z hz).1
  · have d := ((((argDiff iJoint (-a) z hz).hasDerivAt.sub
      (argDiff iJoint a z hz).hasDerivAt).const_mul (π/2 : ℂ)).div_const (orderSin a))
    unfold Steps besselK
    rw [q, qp, qm]
    unfold kNum
    simp only [Pi.sub_apply] at d
    rw [d.deriv, ep, em]
    constructor
    · linear_combination (π / 2 / orderSin a) * (iStep (-a) z hz).2 -
        (π / 2 / orderSin a) * (iStep a z hz).1
    · linear_combination (π / 2 / orderSin a) * (iStep (-a) z hz).1 -
        (π / 2 / orderSin a) * (iStep a z hz).2

private lemma yStep (a z : ℂ) (hz : z ∈ slitPlane) : Steps besselY (-1) 1 a z :=
  extend yJoint a z hz fun w hw => (secondStep w z hz hw).1

private lemma hankel (c : ℂ) :
    Specs.adjacentOrders (fun a z => besselJ a z + c * besselY a z) (-1) 1 := by
  apply finish
  · intro a z hz
    exact (argDiff jJoint a z hz).add ((argDiff yJoint a z hz).const_mul c)
  intro a z hz
  have d := (argDiff jJoint a z hz).hasDerivAt.add
    ((argDiff yJoint a z hz).hasDerivAt.const_mul c)
  unfold Steps
  erw [d.deriv]
  constructor
  · linear_combination (jStep a z hz).1 + c * (yStep a z hz).1
  · linear_combination (jStep a z hz).2 + c * (yStep a z hz).2

end Adjacent

open Adjacent in
theorem bessel_recurrences : Specs.bessel_recurrences := by
  refine ⟨finish (argDiff jJoint) jStep, finish (argDiff yJoint) yStep,
    hankel I, ?_, finish (argDiff iJoint) iStep, finish (argDiff kJoint) ?_⟩
  · simpa only [hankelH2, neg_mul, ← sub_eq_add_neg, show hankelH2 =
      (fun a z => besselJ a z - I * besselY a z) from rfl] using hankel (-I)
  · intro a z hz
    exact extend kJoint a z hz fun w hw => (secondStep w z hz hw).2

end JointExpansions.AN14
