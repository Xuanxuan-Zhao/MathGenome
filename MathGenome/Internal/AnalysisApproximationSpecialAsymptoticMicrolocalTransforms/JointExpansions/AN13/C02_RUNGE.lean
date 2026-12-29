import MathGenome.Internal.FourierSobolev.P102.Approximation.Runge
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RUNGE

namespace JointExpansions.AN13
open D12Complex Polynomial Set Filter
open Specs.D12Complex.Ch07.RationalInfinity.Objects (extension)
open scoped Topology

theorem runge : Specs.JointExpansions.AN13.runge_type :=
  P102.Approximation.Runge.runge_spherical_poles

/-- After cancellation, the identity between the numerator and the product
of the denominator with the filled function extends across all original
denominator zeros by continuity. Thus a reduced denominator root would
also be a numerator root, contradicting Bézout's identity. -/
theorem polynomial_of_no_finite_poles (P Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (hfin : ∀ z, extension P Q (sphereFinite z) ≠ sphereInfty) :
    ∃ R : Polynomial ℂ, ∀ z, finiteCoordinate (extension P Q (sphereFinite z)) = R.eval z := by
  let F := fun z => finiteCoordinate (extension P Q (sphereFinite z))
  have hm := RationalInfinity.meromorphic_extension P Q hQ
  have hc (z : ℂ) : ContinuousAt F z :=
    (scalarMeromorphicOn_finite_analytic univ (extension P Q ∘ sphereFinite)
      hm.1.2.1 z (mem_univ _) (hfin z)).continuousAt
  let d := GCDMonoid.gcd P Q
  let U := P / d
  let W := Q / d
  have hd : d ≠ 0 := gcd_ne_zero_of_right hQ
  have hP' : d * U = P := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left P Q)
  have hQ' : d * W = Q := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right P Q)
  have hprod (z : ℂ) : F z * W.eval z = U.eval z := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (((hc z).mul W.continuous.continuousAt).continuousWithinAt (s := {z}ᶜ))
      U.continuous.continuousAt.continuousWithinAt
    filter_upwards [(eventually_eval_ne_zero_cofinite hQ).filter_mono (nhdsNE_le_cofinite z)]
      with x hx
    have he : F x * Q.eval x = P.eval x := by
      change finiteCoordinate (RationalInfinity.extension P Q (sphereFinite x)) * _ = _
      rw [hm.2 x hx, finiteCoordinate_sphereFinite, div_mul_cancel₀ _ hx]
    rw [← hQ', eval_mul] at hx he
    rw [← hP', eval_mul, mul_left_comm] at he
    exact mul_left_cancel₀ (left_ne_zero_of_mul hx) he
  have hn (z : ℂ) : W.eval z ≠ 0 := by
    intro hz
    have hu : U.eval z = 0 := by rw [← hprod, hz, mul_zero]
    have hcop : IsCoprime U W := isCoprime_div_gcd_div_gcd hQ
    obtain ⟨a, b, hab⟩ := hcop
    have h := congrArg (Polynomial.eval z) hab
    simp [hz, hu] at h
  have hw : W.natDegree = 0 := by
    by_contra h
    obtain ⟨z, hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h))
    exact hn z hz
  refine ⟨U * C (W.coeff 0)⁻¹, fun z => ?_⟩
  have he : W.eval z = W.coeff 0 := by
    exact (congrArg (Polynomial.eval z) (eq_C_of_natDegree_eq_zero hw)).trans eval_C
  change F z = _
  rw [eval_mul, eval_C, ← he, ← hprod, mul_inv_cancel_right₀ (hn z)]

theorem rungePolynomial : Specs.JointExpansions.AN13.rungePolynomial_type := by
  intro K V f hK hV hKV hf hconn ε hε
  have hi : sphereInfty ∈ (sphereFinite '' K)ᶜ := by
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨P, Q, hQ, hp, _, _, herr⟩ :=
    runge K V f {sphereInfty} hK hV hKV hf (singleton_subset_iff.mpr hi)
      (fun _ hx => ⟨sphereInfty, hconn.2.subset_connectedComponentIn hx
        Subset.rfl hi, rfl⟩) ε hε
  obtain ⟨R, hR⟩ := polynomial_of_no_finite_poles P Q hQ
    (fun z hz => OnePoint.coe_ne_infty z (hp _ hz))
  exact ⟨R, by simpa only [hR] using herr⟩

end JointExpansions.AN13
