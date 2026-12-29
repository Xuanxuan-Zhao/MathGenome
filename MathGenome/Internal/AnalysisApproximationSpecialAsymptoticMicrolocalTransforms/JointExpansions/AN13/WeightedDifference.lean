import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.WeightedDifference
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.WeightedModulus
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

noncomputable section
namespace JointExpansions.AN13
open Polynomial Set
variable {𝕂 : Type*} [RCLike 𝕂]

private lemma diffDeriv {f g : ℝ → 𝕂} (hd : ∀ x, HasDerivAt f (g x) x)
    (n : ℕ) (x : ℝ) :
    HasDerivAt ((fwdDiff 1)^[n] f) ((fwdDiff 1)^[n] g x) x := by
  induction n generalizing x with
  | zero => exact hd x
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hh := (ih (x+1)).scomp x ((hasDerivAt_id' x).add_const 1)
    rw [one_smul] at hh
    exact hh.sub (ih x)

private lemma halfBound {f g : ℝ → 𝕂} (hd : ∀ x, HasDerivAt f (g x) x)
    {a M : ℝ} (hb : ∀ u ∈ Icc (0:ℝ) 1, ∀ b : ℝ,
      a + u^2/2 ≤ b → b ≤ a + 1 - u^2/2 → u * ‖g b‖ ≤ M)
    (q d : ℝ → ℝ) (hq : ∀ u, HasDerivAt q (d u) u)
    (hs : ∀ u ∈ Icc (0:ℝ) 1, a + u^2/2 ≤ q u ∧ q u ≤ a + 1 - u^2/2 ∧ |d u| = u) :
    ‖f (q 1) - f (q 0)‖ ≤ M := by
  apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f := f ∘ q)
    (f' := fun u => d u • g (q u))
  · exact fun u _ => ((hd _).scomp u (hq u)).hasDerivWithinAt
  intro u hu
  have h : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.le⟩
  obtain ⟨l,r,e⟩ := hs u h
  rw [norm_smul, Real.norm_eq_abs, e]
  exact hb u h _ l r

private lemma stepBound {f g : ℝ → 𝕂} (hd : ∀ x, HasDerivAt f (g x) x)
    {a M : ℝ} (hb : ∀ u ∈ Icc (0:ℝ) 1, ∀ b : ℝ,
      a + u^2/2 ≤ b → b ≤ a + 1 - u^2/2 → u * ‖g b‖ ≤ M) :
    ‖f (a+1) - f a‖ ≤ 2*M := by
  have l := halfBound hd hb (fun u => a + u^2/2) (fun u => u)
    (by
      intro u
      convert ((((hasDerivAt_id' u).pow 2).div_const 2).const_add a) using 1
      norm_num)
    (by
      intro u hu
      exact ⟨le_rfl, by nlinarith [hu.1, hu.2], abs_of_nonneg hu.1⟩)
  have r := halfBound hd hb (fun u => a + 1 - u^2/2) (fun u => -u)
    (by
      intro u
      convert ((((hasDerivAt_id' u).pow 2).div_const 2).const_sub (a+1)) using 1
      norm_num)
    (by
      intro u hu
      exact ⟨by nlinarith [hu.1, hu.2], le_rfl, by rw [abs_neg, abs_of_nonneg hu.1]⟩)
  norm_num at l r
  rw [show a + 1 - 1 / 2 = a + 1 / 2 by ring, norm_sub_rev] at r
  rw [two_mul]
  simp only [← dist_eq_norm] at l r ⊢
  exact (dist_triangle _ (f (a+1/2)) _).trans (add_le_add r l)

/-- The two quadratic paths contribute one factor of u each time a
difference is removed. The largest such parameter controls all factors. -/
private lemma diffBound (F : ℕ → ℝ → 𝕂)
    (hd : ∀ k x, HasDerivAt (F k) (F (k+1) x) x)
    (n k : ℕ) (a M : ℝ) (hm : 0 ≤ M)
    (hb : ∀ y s : ℝ, 0 ≤ s → s ≤ 1 → a + s^2/2 ≤ y → y ≤ a + n - s^2/2 →
      s^n * ‖F (k+n) y‖ ≤ M) :
    ‖(fwdDiff 1)^[n] (F k) a‖ ≤ 2^n * M := by
  induction n generalizing k a M with
  | zero => simpa using hb a 0 le_rfl zero_le_one (by simp) (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    apply stepBound (diffDeriv (hd k) n)
    intro u hu b hl hr
    rcases hu.1.eq_or_lt with e | hp
    · rw [← e, zero_mul]; positivity
    rw [mul_comm, ← le_div_iff₀ hp, mul_div_assoc]
    apply ih (k+1) b (M/u) (by positivity)
    intro y s hs hs1 l r
    rw [le_div_iff₀ hp, show k+1+n = k+n.succ by omega]
    have he := hb y (max s u) (le_max_of_le_left hs) (max_le hs1 hu.2)
      (by rcases le_total s u with h|h
          · rw [max_eq_right h]; linarith [sq_nonneg s]
          · rw [max_eq_left h]; linarith [sq_nonneg u])
      (by push_cast
          rcases le_total s u with h|h
          · rw [max_eq_right h]; linarith [sq_nonneg s]
          · rw [max_eq_left h]; linarith [sq_nonneg u])
    refine le_trans ?_ he
    rw [pow_succ, mul_right_comm (s^n)]
    gcongr
    · exact le_max_left _ _
    · exact le_max_right _ _

private lemma weightBound {x w r y s : ℝ} (hr : 1 ≤ r) (hw : 0 ≤ w)
    (hl : -1 ≤ x-r*w/2) (hu : x+r*w/2 ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hy : s^2/2 ≤ y) (hy' : y ≤ r-s^2/2) :
    let z := x+(y-r/2)*w
    z ∈ SymmInterval ∧ s * endpointWeight x ≤ r * endpointWeight z := by
  intro z
  have h : 0 ≤ r - s^2 := by nlinarith only [hr, mul_le_mul_of_nonneg_left hs1 hs, hs1]
  have l : s^2 * (1+x) ≤ r * (1+z) := by
    dsimp [z]
    linarith only [mul_nonneg h (sub_nonneg.mpr hl),
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ r) hw) (sub_nonneg.mpr hy)]
  have u : s^2 * (1-x) ≤ r * (1-z) := by
    dsimp [z]
    linarith only [mul_nonneg h (sub_nonneg.mpr hu),
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ r) hw) (sub_nonneg.mpr hy')]
  have pr : 0 < r := by linarith
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> linarith [mul_nonneg pr.le hw]
  have hz : z ∈ SymmInterval := by
    dsimp [z]
    constructor
    · linarith [mul_nonneg (show 0 ≤ y by nlinarith) hw]
    · linarith [mul_nonneg (show 0 ≤ r-y by nlinarith) hw]
  refine ⟨hz, ?_⟩
  have ex : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have ez : 0 ≤ 1-z^2 := by nlinarith [hz.1,hz.2]
  unfold endpointWeight
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt ex, Real.sq_sqrt ez]
  have aux : s^2 * (1-x^2) ≤ r * (1-z^2) := by
    rcases le_total x z with e|e
    · linarith only [mul_le_mul u (add_le_add_right e 1)
        (by linarith : 0 ≤ 1+x) (mul_nonneg pr.le (by linarith [hz.2] : 0 ≤ 1-z))]
    · linarith only [mul_le_mul l (sub_le_sub_left e 1)
        (by linarith : 0 ≤ 1-x) (mul_nonneg pr.le (by linarith [hz.1] : 0 ≤ 1+z))]
  exact aux.trans (mul_le_mul_of_nonneg_right (by nlinarith) ez)

private def gridPoly (P : 𝕂[X]) (x w : ℝ) (r k : ℕ) (y : ℝ) : 𝕂 :=
  (w : 𝕂)^k * (derivative^[k] P).eval ((x+(y-r/2)*w : ℝ) : 𝕂)

private lemma gridDeriv (P : 𝕂[X]) (x w : ℝ) (r k : ℕ) (y : ℝ) :
    HasDerivAt (gridPoly P x w r k) (gridPoly P x w r (k+1) y) y := by
  have ha : HasDerivAt (fun z : ℝ => x+(z-r/2)*w) w y := by
    simpa using (((hasDerivAt_id' y).sub_const ((r:ℝ)/2)).mul_const w).const_add x
  have hc : HasDerivAt (fun z : ℝ => ((x+(z-r/2)*w : ℝ) : 𝕂)) (w : 𝕂) y := by
    have H := (RCLike.ofRealCLM (K := 𝕂)).hasDerivAt.scomp y ha
    simpa [Function.comp_def, RCLike.ofRealCLM_apply, RCLike.real_smul_eq_coe_mul] using H
  have hd := (((derivative^[k] P).hasDerivAt _).comp y hc).const_mul ((w : 𝕂)^k)
  unfold gridPoly
  rw [Function.iterate_succ_apply', pow_succ, mul_assoc, mul_comm (w : 𝕂)]
  exact hd

private lemma gridEq (P : 𝕂[X]) (r : ℕ) (t : ℝ) (x : SymmInterval) (h : ℝ)
    (ha : weightedAdmissible r t x h) :
    weightedDiff r (intervalRestrict 𝕂 (-1) 1 P) x h =
      (fwdDiff 1)^[r] (gridPoly P x (h*endpointWeight x) r 0) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply Finset.sum_congr rfl
  intro i hi
  have he := intervalPoint_weightedSample r t x h ha i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  change _ * P.eval (((intervalPoint _).val : ℝ) : 𝕂) = _
  dsimp only at he
  rw [he]
  simp only [gridPoly, pow_zero, one_mul, Function.iterate_zero_apply, nsmul_eq_mul,
    mul_one, zero_add, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, mul_assoc]

theorem weightedModulus_polynomial (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {𝕂 : Type*} [RCLike 𝕂] (P : 𝕂[X]) (t : ℝ), 0 < t →
      weightedModulus r (intervalRestrict 𝕂 (-1) 1 P) t ≤
        C * t ^ r * ‖weightedPolyDerivative r P‖ := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have pr : 0 < (r:ℝ) := by linarith
  refine ⟨2^r * (r:ℝ)^r, by positivity, ?_⟩
  intro 𝕂 inst P t ht
  apply (weightedModulus_isLUB _ _ _ ht).2
  rintro _ ⟨x,h,ha,rfl⟩
  have hp := ha.1
  have hw : 0 ≤ h * endpointWeight x := mul_nonneg hp.le (Real.sqrt_nonneg _)
  by_cases hz : h * endpointWeight x = 0
  · rw [weightedDiff_zero_step r hr _ _ _ hz, norm_zero]
    positivity
  rw [gridEq P r t x h ha, mul_assoc, mul_assoc]
  apply diffBound _ (gridDeriv P x (h*endpointWeight x) r) r 0 0 _ (by positivity)
  intro y s hs hs1 hy hy'
  simp only [zero_add] at hy hy' ⊢
  obtain ⟨hmem, hweight⟩ := weightBound hr' hw
    (by rw [← mul_assoc]; exact ha.2.2.1.1)
    (by rw [← mul_assoc]; exact ha.2.2.2.2) hs hs1 hy hy'
  let z : SymmInterval := ⟨_, hmem⟩
  have hb := (weightedPolyDerivative r P).norm_coe_le_norm z
  change ‖(endpointWeight z.val : 𝕂)^r * (derivative^[r] P).eval (z.val : 𝕂)‖ ≤ _ at hb
  have wz : 0 ≤ endpointWeight z := Real.sqrt_nonneg _
  rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg wz] at hb
  have cmp : s * (h * endpointWeight x) ≤ (r:ℝ) * t * endpointWeight z := by
    calc
      _ = h * (s * endpointWeight x) := by ring
      _ ≤ t * ((r:ℝ) * endpointWeight z) :=
        mul_le_mul ha.2.1 hweight (mul_nonneg hs (Real.sqrt_nonneg _)) ht.le
      _ = _ := by ring
  unfold gridPoly
  rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hw, ← mul_assoc, ← mul_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hs hw) cmp r)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)

end JointExpansions.AN13
