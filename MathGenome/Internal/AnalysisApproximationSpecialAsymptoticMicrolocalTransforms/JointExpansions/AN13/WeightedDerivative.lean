import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.WeightedDerivative
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.CosineSpace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.TrigBernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.HahnBanach

noncomputable section
namespace JointExpansions.AN13
open Polynomial Periodic
variable {𝕂 : Type*} [RCLike 𝕂]

private def projectWave (L : 𝕂 →L[ℝ] ℝ) (a : 𝕂) (f : C(AngleCircle, 𝕂)) :
    C(AngleCircle, ℝ) := ⟨fun x => L (a * f x), by fun_prop⟩

private lemma project_mem (L : 𝕂 →L[ℝ] ℝ) (m : ℕ) (f : C(AngleCircle, 𝕂))
    (hf : f ∈ Submodule.span 𝕂 (cosineWave 𝕂 '' Set.Iic m)) :
    ∀ a : 𝕂, projectWave L a f ∈ realTrigDegree m := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,hk,rfl⟩ := hf
    intro a
    have hw : cosineWave ℝ k ∈ Submodule.span ℝ (cosineWave ℝ '' Set.Iic m) :=
      Submodule.subset_span ⟨k,hk,rfl⟩
    rw [← cosineSpan, cosineReal] at hw
    have he : projectWave L a (cosineWave 𝕂 k) = L a • cosineWave ℝ k := by
      ext x
      change L (a * (cosMode k x : 𝕂)) = L a * cosMode k x
      rw [mul_comm a, ← RCLike.real_smul_eq_coe_mul, map_smul, smul_eq_mul, mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ hw.1
  | zero =>
    intro a
    rw [show projectWave L a 0 = 0 by ext; simp [projectWave]]
    exact Submodule.zero_mem _
  | add f g _ _ ih jh =>
    intro a
    rw [show projectWave L a (f + g) = projectWave L a f + projectWave L a g by
      ext; simp [projectWave, mul_add]]
    exact Submodule.add_mem _ (ih a) (jh a)
  | smul c f _ ih =>
    intro a
    rw [show projectWave L a (c • f) = projectWave L (a*c) f by
      ext; simp [projectWave, mul_assoc]]
    exact ih _

private lemma firstBound (m : ℕ) (hm : 1 ≤ m) (P : 𝕂[X]) (hp : P.degree ≤ m)
    (x : SymmInterval) :
    endpointWeight x * ‖P.derivative.eval (x.val : 𝕂)‖ ≤
      10 * m * ‖intervalRestrict 𝕂 (-1) 1 P‖ := by
  let t := Real.arccos x.val
  let F := cosineLift 𝕂 (intervalRestrict 𝕂 (-1) 1 P)
  have hf : F ∈ Submodule.span 𝕂 (cosineWave 𝕂 '' Set.Iic m) := by
    rw [← cosineSpan]
    exact ⟨_, ⟨P, mem_degreeLE.mpr hp, rfl⟩, rfl⟩
  have hcos : HasDerivAt (fun s : ℝ => (Real.cos s : 𝕂)) (↑(-Real.sin t)) t :=
    (RCLike.ofRealCLM (K := 𝕂)).hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
  let v := (↑(-Real.sin t) : 𝕂) * P.derivative.eval (Real.cos t : 𝕂)
  have hd : HasDerivAt (fun s : ℝ => F (s : AngleCircle)) v t := by
    have e : (fun s : ℝ => F (s : AngleCircle)) =
        (fun z : 𝕂 => P.eval z) ∘ (fun s : ℝ => (Real.cos s : 𝕂)) := by
      funext s
      change P.eval ((cosPoint (s : AngleCircle)).val : 𝕂) = _
      rw [cosineAngle]; rfl
    rw [e]
    exact (P.hasDerivAt _).scomp t hcos
  obtain ⟨L,hL,hv⟩ := exists_dual_vector' ℝ v
  let T := projectWave L 1 F
  have he (s : ℝ) : T (s : AngleCircle) = L (F (s : AngleCircle)) := by
    simp [T, projectWave]
  have hd' : HasDerivAt (fun s : ℝ => T (s : AngleCircle)) (L v) t := by
    simp_rw [he]
    exact L.hasFDerivAt.comp_hasDerivAt t hd
  have ht : ‖T‖ ≤ ‖intervalRestrict 𝕂 (-1) 1 P‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro y
    change ‖L (1 * F y)‖ ≤ _
    rw [one_mul]
    exact (L.le_opNorm _).trans (by rw [hL, one_mul]
                                    exact (intervalRestrict 𝕂 (-1) 1 P).norm_coe_le_norm (cosPoint y))
  obtain ⟨D,hD,hb,_⟩ := realTrigBernstein m 1 hm le_rfl T (project_mem L m F hf 1)
  rw [pow_one] at hb
  have h := (D.norm_coe_le_norm (t : AngleCircle)).trans
    (hb.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
  rw [← hD, iteratedDeriv_one, hd'.deriv, hv] at h
  simpa [v, t, norm_mul, RCLike.norm_ofReal, Real.sin_arccos,
    Real.cos_arccos x.property.1 x.property.2, endpointWeight, abs_of_nonneg] using h

private lemma sq_interval (x : SymmInterval) : x.val ^ 2 ≤ 1 := by
  nlinarith [x.property.1, x.property.2]

private lemma weight_sq (x : SymmInterval) :
    endpointWeight x ^ 2 = 1 - x.val ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (sq_interval x))

-- On [-a,a] the old weight stays large, and the new interval's weight
-- at x is comparable to the original one.
private lemma stepBound (m j : ℕ) (hm : 1 ≤ m) (P : 𝕂[X]) (hp : P.degree ≤ m)
    (B : ℝ) (hB : 0 ≤ B)
    (ih : ∀ z : SymmInterval, endpointWeight z ^ j * ‖P.eval (z.val : 𝕂)‖ ≤ B)
    (x : SymmInterval) :
    endpointWeight x ^ (j+1) * ‖P.derivative.eval (x.val : 𝕂)‖ ≤
      20 * 2 ^ j * m * B := by
  let a := Real.sqrt ((1 + x.val ^ 2) / 2)
  have ha : 0 < a := by unfold a; positivity
  have ha2 : a ^ 2 = (1 + x.val ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have hx := sq_interval x
  have hu : (x.val / a) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith
  let u : SymmInterval := ⟨x.val / a, by constructor <;> nlinarith⟩
  have hau : a * u.val = x.val := mul_div_cancel₀ _ ha.ne'
  have hw : 0 ≤ endpointWeight x := Real.sqrt_nonneg _
  have hw' : 0 ≤ endpointWeight u := Real.sqrt_nonneg _
  have hux : endpointWeight x ≤ 2 * endpointWeight u * a := by
    have e : (endpointWeight u * a) ^ 2 = a ^ 2 - x.val ^ 2 := by
      rw [mul_pow, weight_sq, sub_mul, one_mul, ← mul_pow, mul_comm u.val, hau]
    nlinarith [weight_sq x, mul_nonneg hw' ha.le]
  let Q := P.comp (C (a : 𝕂) * X)
  have hq : Q.degree ≤ m := by
    apply degree_le_of_natDegree_le
    unfold Q
    rw [natDegree_comp]
    exact (Nat.mul_le_mul (natDegree_le_of_degree_le hp)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans (by simp)
  have hfirst := firstBound m hm Q hq u
  have eq : Q.derivative.eval (u.val : 𝕂) =
      (a : 𝕂) * P.derivative.eval (x.val : 𝕂) := by
    simp [Q, derivative_comp, eval_comp, ← RCLike.ofReal_mul, hau]
  rw [eq, norm_mul, RCLike.norm_ofReal, abs_of_pos ha] at hfirst
  have hnorm : endpointWeight x ^ j * ‖intervalRestrict 𝕂 (-1) 1 Q‖ ≤ 2 ^ j * B := by
    have hwj := pow_nonneg hw j
    rcases hwj.eq_or_lt with hz | hpos
    · rw [← hz, zero_mul]
      positivity
    rw [mul_comm, ← le_div_iff₀ hpos]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    have hy : (a * y.val) ^ 2 ≤ a ^ 2 := by
      rw [mul_pow]
      simpa using mul_le_mul_of_nonneg_left (sq_interval y) (sq_nonneg a)
    let z : SymmInterval := ⟨a * y.val, by constructor <;> nlinarith⟩
    have hz : 0 ≤ endpointWeight z := Real.sqrt_nonneg _
    have hxz : endpointWeight x ≤ 2 * endpointWeight z := by
      have hzy : z.val ^ 2 ≤ a ^ 2 := hy
      nlinarith [weight_sq x, weight_sq z]
    rw [le_div_iff₀ hpos, mul_comm]
    have ev : intervalRestrict 𝕂 (-1) 1 Q y = P.eval (z.val : 𝕂) := by
      simp [Q, eval_comp, z]
    rw [ev]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hxz j) (norm_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih z) (by positivity)
  rw [pow_succ, mul_assoc]
  calc
    _ ≤ endpointWeight x ^ j *
        (2 * endpointWeight u * a * ‖P.derivative.eval (x.val : 𝕂)‖) := by gcongr
    _ = endpointWeight x ^ j *
        (2 * (endpointWeight u * (a * ‖P.derivative.eval (x.val : 𝕂)‖))) := by ring
    _ ≤ endpointWeight x ^ j * (2 * (10 * m * ‖intervalRestrict 𝕂 (-1) 1 Q‖)) := by gcongr
    _ = 20 * m * (endpointWeight x ^ j * ‖intervalRestrict 𝕂 (-1) 1 Q‖) := by ring
    _ ≤ 20 * m * (2 ^ j * B) := by gcongr
    _ = _ := by ring

theorem weightedDerivative : Expected.weightedDerivative := by
  intro r hr
  clear hr
  induction r with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro K _ m hm P hp x
    simpa using (intervalRestrict K (-1) 1 P).norm_coe_le_norm x
  | succ j ih =>
    obtain ⟨A,hA,h⟩ := ih
    refine ⟨20 * 2 ^ j * A, by positivity, ?_⟩
    intro K _ m hm P hp x
    have hd : ∀ i : ℕ, ((derivative^[i]) P).degree ≤ m := by
      intro i
      induction i with
      | zero => exact hp
      | succ i hi =>
        rw [Function.iterate_succ_apply']
        exact degree_derivative_le.trans hi
    rw [Function.iterate_succ_apply']
    refine (stepBound m j hm _ (hd j) _ (by positivity : 0 ≤ A * (m : ℝ) ^ j *
      ‖intervalRestrict K (-1) 1 P‖) (h K m hm P hp) x).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

end JointExpansions.AN13
