import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CylinderLaurent
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_FIRST
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselSeries

open Complex Filter
open scoped Topology
noncomputable section
namespace JointExpansions.AN14

theorem cylinder_symmetry : Specs.cylinder_symmetry := by
  intro n z
  refine ⟨by simpa using besselJ_neg_int (n : ℤ) z, ?_⟩
  have h : (z/2)^(n : ℂ) = (z/2)^(-n : ℂ) * ((z/2)^2)^n := by
    by_cases hz : z = 0
    · by_cases hn : n = 0 <;> simp [hz, hn]
    rw [← pow_mul, ← cpow_natCast, ← cpow_add _ _ (by simpa using hz)]
    push_cast
    ring_nf
  unfold besselI cylinderCore
  rw [regularizedHGFun_zero_singleton_neg_nat_add_one, one_mul, h]
  ring

theorem cylinder_entire : Specs.cylinder_entire := by
  intro m z
  refine ⟨analyticAt_besselJ_int m z, ?_⟩
  have h (n : ℕ) : AnalyticAt ℂ (besselI n) z := by
    have hc := (cylinder_core 1 n).1 z (Set.mem_univ z)
    simp only [show besselI n = fun w => (w/2)^n * cylinderCore 1 n w by
      ext1 w; simp [besselI]]
    exact AnalyticAt.mul (by fun_prop) hc
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa using h n
  · rw [Int.cast_neg, Int.cast_natCast, show besselI (-↑n) = besselI ↑n from
        funext fun w => (cylinder_symmetry n w).2]
    exact h n

private def term (s z : ℂ) (n k : ℕ) :=
  s^k * (z/2)^(n+2*k) / (k.factorial * ((n+k).factorial : ℂ))

private lemma posSum (s z : ℂ) (n : ℕ) :
    HasSum (term s z n) ((z/2)^(n : ℂ) * cylinderCore s n z) := by
  refine ((cylinder_core s n).2.2 z |>.mul_left _).congr_fun ?_
  intro k
  unfold term coreTerm
  rw [cpow_natCast, show (k : ℂ) + n = ↑(n+k : ℕ) by push_cast; ring,
    Gamma_nat_eq_factorial, pow_add]
  ring

private lemma jSum (z : ℂ) (n : ℕ) : HasSum (term (-1) z n) (besselJ n z) := by
  simpa only [cylinderCore, neg_one_mul, besselJ] using posSum (-1) z n

theorem cylinder_integer_series : Specs.cylinder_integer_series := by
  intro n z
  refine ⟨(jSum z n).tsum_eq.symm, ?_⟩
  refine (posSum 1 z n).congr_fun ?_
  intro k
  simp [term]

private def degrees : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (p.1.toNat + p.2, (-p.1).toNat + p.2)
  invFun q := ((q.1 : ℤ) - q.2, min q.1 q.2)
  left_inv := by rintro ⟨m,k⟩; ext <;> dsimp <;> omega
  right_inv := by rintro ⟨i,j⟩; ext <;> dsimp <;> omega

private def pairTerm (a b : ℂ) (q : ℕ × ℕ) :=
  a^q.1 / q.1.factorial * (b^q.2 / q.2.factorial)

private lemma exponentialSum (x : ℂ) :
    HasSum (fun k : ℕ => x^k / k.factorial) (exp x) := by
  rw [exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma pairSummable (a b : ℂ) : Summable (pairTerm a b) := by
  apply Summable.of_norm
  exact Summable.mul_norm (f := fun k : ℕ => a^k / k.factorial)
    (g := fun k : ℕ => b^k / k.factorial)
    (exponentialSum a).summable.norm (exponentialSum b).summable.norm

private lemma pairSum (a b : ℂ) : HasSum (pairTerm a b) (exp (a+b)) := by
  rw [exp_add]
  have h := (exponentialSum a).mul (exponentialSum b) (pairSummable a b)
  exact h

private lemma diagonal (s z t : ℂ) (ht : t ≠ 0) (F : ℂ → ℂ → ℂ)
    (hp : ∀ n : ℕ, HasSum (term s z n) (F n z))
    (hn : ∀ n : ℕ, F (-↑n) z = s^n * F n z) (m : ℤ) :
    HasSum (fun k => pairTerm (z/2*t) (s*(z/2)*t⁻¹) (degrees (m,k)))
      (F m z * t^m) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [Int.cast_natCast, zpow_natCast]
    refine ((hp n).mul_right _).congr_fun ?_
    intro k
    have hd : degrees ((n : ℤ),k) = (n+k,k) := by
      change (((n : ℤ)).toNat + k, (- (n : ℤ)).toNat + k) = _
      ext <;> dsimp <;> omega
    rw [hd]
    simp only [pairTerm, term, pow_add, mul_pow, inv_pow, two_mul]
    have ht' : t^k ≠ 0 := pow_ne_zero _ ht
    field_simp
  · rw [Int.cast_neg, Int.cast_natCast, hn, zpow_neg, zpow_natCast]
    refine (((hp n).mul_left _).mul_right _).congr_fun ?_
    intro k
    have hd : degrees (-(n : ℤ),k) = (k,n+k) := by
      change ((-(n : ℤ)).toNat + k, (- -(n : ℤ)).toNat + k) = _
      ext <;> dsimp <;> omega
    rw [hd]
    simp only [pairTerm, term, pow_add, mul_pow, inv_pow, two_mul]
    have ht' : t^k ≠ 0 := pow_ne_zero _ ht
    field_simp

private lemma jDiag (z t : ℂ) (ht : t ≠ 0) (m : ℤ) :
    HasSum (fun k => pairTerm (z/2*t) (-1*(z/2)*t⁻¹) (degrees (m,k)))
      (besselJ m z * t^m) :=
  diagonal (-1) z t ht besselJ (jSum z) (fun n => (cylinder_symmetry n z).1) m

private lemma iDiag (z t : ℂ) (ht : t ≠ 0) (m : ℤ) :
    HasSum (fun k => pairTerm (z/2*t) (1*(z/2)*t⁻¹) (degrees (m,k)))
      (besselI m z * t^m) :=
  diagonal 1 z t ht besselI (posSum 1 z) (fun n => by
    rw [(cylinder_symmetry n z).2, one_pow, one_mul]) m

theorem cylinder_laurent : Specs.cylinder_laurent := by
  intro z t ht
  constructor
  · rw [show z/2 * (t-t⁻¹) = z/2*t + -1*(z/2)*t⁻¹ by ring]
    exact (degrees.hasSum_iff.mpr (pairSum _ _)).prod_fiberwise (jDiag z t ht)
  · rw [show z/2 * (t+t⁻¹) = z/2*t + 1*(z/2)*t⁻¹ by ring]
    exact (degrees.hasSum_iff.mpr (pairSum _ _)).prod_fiberwise (iDiag z t ht)

private lemma pairBound {a b A B : ℂ} (ha : ‖a‖ ≤ ‖A‖) (hb : ‖b‖ ≤ ‖B‖)
    (q : ℕ × ℕ) : ‖pairTerm a b q‖ ≤ ‖pairTerm A B q‖ := by
  simp only [pairTerm, norm_mul, norm_div, norm_pow]
  gcongr

theorem cylinder_laurent_normal : Specs.cylinder_laurent_normal := by
  intro p hp
  let a (q : ℂ × ℂ) := q.1/2*q.2
  let b (q : ℂ × ℂ) := q.1/2*q.2⁻¹
  let A : ℂ := ↑(‖a p‖ + 1)
  let B : ℂ := ↑(‖b p‖ + 1)
  have ha : ContinuousAt a p := by unfold a; fun_prop
  have hb : ContinuousAt b p := by unfold b; fun_prop (disch := exact hp)
  have ea : ‖a p‖ < ‖A‖ := by
    unfold A
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have eb : ‖b p‖ < ‖B‖ := by
    unfold B
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have hs := degrees.summable_iff.mpr (pairSum A B).summable.norm
  refine ⟨_, hs.prod, ?_⟩
  filter_upwards [ha.norm.eventually (gt_mem_nhds ea), hb.norm.eventually (gt_mem_nhds eb),
    (continuous_snd.continuousAt : ContinuousAt Prod.snd p).eventually (eventually_ne_nhds hp)] with q h₁ h₂ ht
  change ‖a q‖ < ‖A‖ at h₁
  change ‖b q‖ < ‖B‖ at h₂
  change q.2 ≠ 0 at ht
  intro m
  constructor
  · apply (jDiag _ _ ht m).norm_le_of_bounded (hs.prod_factor m).hasSum
    intro k
    exact pairBound h₁.le (by simpa [b] using h₂.le) _
  · apply (iDiag _ _ ht m).norm_le_of_bounded (hs.prod_factor m).hasSum
    intro k
    exact pairBound h₁.le (by simpa [b] using h₂.le) _

end JointExpansions.AN14
