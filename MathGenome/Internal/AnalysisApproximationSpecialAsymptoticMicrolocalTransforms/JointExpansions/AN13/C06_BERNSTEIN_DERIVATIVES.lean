import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.TrigBernstein
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.CosineSpace
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C06_BERNSTEIN_DERIVATIVES

noncomputable section
namespace JointExpansions.AN13
open Polynomial Polynomial.Chebyshev Real

private lemma angleEstimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (hg : Differentiable ℝ g) (h0 : g 0 = 0) (hp : g π = 0)
    {B : ℝ} (hb : 0 ≤ B) (hd : ∀ t, ‖deriv g t‖ ≤ B)
    {t : ℝ} (ht : 0 < t) (ht' : t < π) :
    ‖g t‖ ≤ B * (π / 2 * sin t) := by
  have aux (a : ℝ) (ha : g a = 0) (h : |t - a| ≤ π / 2 * sin t) :
      ‖g t‖ ≤ B * (π / 2 * sin t) := by
    have l := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hg x) (fun x _ => hd x) (Set.mem_univ a) (Set.mem_univ t)
    rw [ha, sub_zero, Real.norm_eq_abs] at l
    exact l.trans (mul_le_mul_of_nonneg_left h hb)
  have jordan (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ π / 2) : x ≤ π / 2 * sin x := by
    calc
      x = π / 2 * (2 / π * x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_sin hx hx') (by positivity)
  by_cases h : t ≤ π / 2
  · apply aux 0 h0
    rw [sub_zero, abs_of_pos ht]
    exact jordan _ ht.le h
  · apply aux π hp
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht')]
    simpa only [sin_pi_sub] using jordan (π - t) (by linarith) (by linarith)

private lemma intervalFromAngle (𝕂 : Type) [RCLike 𝕂]
    (hc : ∀ t, HasDerivAt (fun u => (cos u : 𝕂)) ((-sin t : ℝ) : 𝕂) t)
    (hs : ∀ t, HasDerivAt (fun u => (sin u : 𝕂)) (cos t : 𝕂) t)
    (bound : ∀ n : ℕ, 1 ≤ n → ∀ F ∈ (intervalPoly 𝕂 (-1) 1 n).map (cosineLift 𝕂),
      ∀ r : ℕ, 1 ≤ r → ∀ t : ℝ,
      ‖iteratedDeriv r (fun u : ℝ => F (u : AngleCircle)) t‖ ≤
        (10 * (n : ℝ)) ^ r * ‖F‖) : Expected.intervalDerivatives 𝕂 := by
  intro n P hP
  by_cases hn : n = 0
  · subst n
    rw [eq_C_of_degree_le_zero (show P.degree ≤ 0 from hP)]
    simp
  let M := ‖intervalRestrict 𝕂 (-1) 1 P‖
  let F := cosineLift 𝕂 (intervalRestrict 𝕂 (-1) 1 P)
  have hm : F ∈ (intervalPoly 𝕂 (-1) 1 n).map (cosineLift 𝕂) :=
    ⟨_, ⟨P, mem_degreeLE.mpr hP, rfl⟩, rfl⟩
  have he : ‖F‖ = M := (cosineIsometry 𝕂).norm_map_of_map_zero (map_zero _) _
  let g := fun t : ℝ => (derivative P).eval (cos t : 𝕂) * ((-sin t : ℝ) : 𝕂)
  have hder : deriv (fun u : ℝ => F (u : AngleCircle)) = g := by
    have e : (fun u : ℝ => F (u : AngleCircle)) =
        (fun x => P.eval x) ∘ (fun u : ℝ => (cos u : 𝕂)) := by
      funext u
      change P.eval ((cosPoint (u : AngleCircle)).val : 𝕂) = P.eval (cos u : 𝕂)
      rw [cosineAngle]
    rw [e]
    exact funext fun t => ((P.hasDerivAt _).comp t (hc t)).deriv
  have hg : Differentiable ℝ g := by
    intro t
    simp only [g, RCLike.ofReal_neg]
    exact (((derivative P).hasDerivAt _).comp t (hc t)).differentiableAt.mul
      (hs t).differentiableAt.neg
  have gn (x : ℝ) (hx : x ∈ CosInterval) :
      ‖g (arccos x)‖ = √(1 - x ^ 2) * ‖(derivative P).eval (x : 𝕂)‖ := by
    dsimp only [g]
    rw [norm_mul, RCLike.norm_ofReal, abs_neg, sin_arccos, abs_of_nonneg (sqrt_nonneg _),
      cos_arccos hx.1 hx.2, mul_comm]
  constructor
  · intro x hx
    have h := bound n (by omega) F hm 1 le_rfl (arccos x)
    rw [iteratedDeriv_one, hder, gn x hx, pow_one, he] at h
    exact h
  have hd (t : ℝ) : ‖deriv g t‖ ≤ (10 * (n : ℝ)) ^ 2 * M := by
    have h := bound n (by omega) F hm 2 (by decide) t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hder, he] at h
    exact h
  have interior (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
      ‖(derivative P).eval (x : 𝕂)‖ ≤ 50 * π * (n : ℝ) ^ 2 * M := by
    have h1 := arccos_pos.mpr hx.2
    have h2 := arccos_lt_pi.mpr hx.1
    have h := angleEstimate g hg (by simp [g]) (by simp [g])
      (by unfold M; positivity) hd h1 h2
    apply le_of_mul_le_mul_left _ (sin_pos_of_pos_of_lt_pi h1 h2)
    rw [gn x ⟨hx.1.le,hx.2.le⟩, ← sin_arccos] at h
    exact h.trans_eq (by ring)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  exact le_on_closure interior
    (((derivative P).continuous.comp RCLike.continuous_ofReal).norm.continuousOn)
    continuousOn_const (x := x.val) (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact x.property)

theorem bernsteinDerivatives : Expected.bernsteinDerivatives := by
  refine ⟨Periodic.realTrigBernstein, Periodic.complexTrigBernstein, ?_, ?_, ?_⟩
  · apply intervalFromAngle ℝ Real.hasDerivAt_cos Real.hasDerivAt_sin
    intro n hn F hF r hr t
    rw [cosineReal] at hF
    obtain ⟨D, e, h, _⟩ := Periodic.realTrigBernstein n r hn hr F hF.1
    rw [e]
    exact (D.norm_coe_le_norm _).trans h
  · apply intervalFromAngle ℂ (fun t => (Real.hasDerivAt_cos t).ofReal_comp)
      (fun t => (Real.hasDerivAt_sin t).ofReal_comp)
    intro n hn F hF r hr t
    rw [cosineComplex] at hF
    obtain ⟨D, e, h, _⟩ := Periodic.complexTrigBernstein n r hn hr F hF.1
    rw [e]
    exact (D.norm_coe_le_norm _).trans h
  · intro 𝕂 _ n
    obtain ⟨hd, he⟩ := cosineChebyshev 𝕂 n
    have wave (t : ℝ) : cosineWave 𝕂 n (t : AngleCircle) = (cos (n * t) : 𝕂) := by
      change (Specs.JointExpansions.AN13.Periodic.cosMode n (t : AngleCircle) : 𝕂) = _
      rw [cosMode_coe]
    refine ⟨hd, ?_, ?_, by rw [derivative_T_eval_one, Int.cast_natCast]⟩
    · intro t
      rw [← wave, ← he]
      change _ = (T 𝕂 n).eval ((cosPoint (t : AngleCircle)).val : 𝕂)
      rw [cosineAngle]
    · rw [← (cosineIsometry 𝕂).norm_map_of_map_zero (map_zero _), he]
      apply le_antisymm
      · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x => ?_
        induction x using QuotientAddGroup.induction_on with
        | _ t =>
          rw [wave, RCLike.norm_ofReal]
          exact abs_cos_le_one _
      · have h := (cosineWave 𝕂 n).norm_coe_le_norm ((0 : ℝ) : AngleCircle)
        rw [wave, mul_zero, cos_zero, RCLike.ofReal_one, norm_one] at h
        exact h

end JointExpansions.AN13
