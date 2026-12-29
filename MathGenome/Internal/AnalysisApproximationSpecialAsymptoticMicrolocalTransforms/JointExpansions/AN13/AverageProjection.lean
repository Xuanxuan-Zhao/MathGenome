import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.AverageProjection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.CosineSpace
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN13
open Specs.JointExpansions.AN13.Periodic MeasureTheory
open scoped ComplexConjugate
open private sectionCos cos_section mode_flip from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.CosineSpace

namespace Rotation
local notation "A" => AngleCircle
local notation "I₀" => CosInterval
local notation "V" => C(A, ℂ)
local notation "W" => C(I₀, ℂ)
local notation "U" => C(I₀, ℝ)
local notation "ν₀" => Specs.JointExpansions.AN13.Periodic.haar

private lemma int_bound {g : A → ℂ} {b : ℝ} (h : ∀ t, ‖g t‖ ≤ b) :
    ‖∫ t, g t ∂ν₀‖ ≤ b := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν₀) (Filter.Eventually.of_forall h)

private def cf (k : ℤ) : V →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => coefficient f k
       map_add' := by
         intro f g
         simp only [coefficient, ContinuousMap.add_apply, add_mul]
         exact integral_add (Continuous.integrable_of_hasCompactSupport (by fun_prop)
           (HasCompactSupport.of_compactSpace _)) (Continuous.integrable_of_hasCompactSupport
           (by fun_prop) (HasCompactSupport.of_compactSpace _))
       map_smul' := by
         intro c f
         simp only [coefficient, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc,
           integral_const_mul, RingHom.id_apply] } : V →ₗ[ℂ] ℂ) 1 (by
    intro f
    rw [one_mul]
    apply int_bound (g := fun t => f t * conj (mode k t))
    intro t
    rw [norm_mul, RCLike.norm_conj]
    simpa [mode, fourier_norm] using mul_le_mul (f.norm_coe_le_norm t)
      ((mode k).norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

private lemma cf_mode (k j : ℤ) : cf k (mode j) = if k = j then 1 else 0 := by
  change P102.Periodic.coefficient (2 * Real.pi) (fourier j) k = _
  rw [P102.Periodic.coefficient_eq_fourierCoeff, fourierCoeff_fourier, Pi.single_apply]

private lemma cf_zero (f : V) : cf 0 f = ∫ t, f t ∂ν₀ := by
  change coefficient f 0 = _
  simp [coefficient, mode]

variable (P : U →L[ℝ] U)

private def rePart := Complex.reCLM.compLeftContinuous ℝ I₀
private def imPart := Complex.imCLM.compLeftContinuous ℝ I₀
private def extendP : W →L[ℂ] W where
  toFun f := ⟨fun y => (P (rePart f) y : ℂ) + Complex.I * P (imPart f) y, by fun_prop⟩
  map_add' f g := by
    ext1 y
    simp [map_add]
    ring
  map_smul' c f := by
    have hr : rePart (c • f) = c.re • rePart f - c.im • imPart f := by
      ext y
      exact Complex.mul_re c (f y)
    have hi : imPart (c • f) = c.re • imPart f + c.im • rePart f := by
      ext y
      exact Complex.mul_im c (f y)
    ext1 y
    simp [hr, hi, map_sub, map_add, map_smul]
    apply Complex.ext <;> simp
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    unfold Function.uncurry
    simp only [ContinuousMap.coe_mk]
    fun_prop

-- At a fixed output x, use t for the evaluation point and x - t for the rotation.
private def symmAt (x t : A) (f : V) : W :=
  ⟨fun y => (f (x + -t + sectionCos y) + f (x + -t + -sectionCos y)) / 2, by fun_prop⟩

private lemma symm_cont (x : A) :
    Continuous (fun p : V × A => symmAt x p.2 p.1) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  unfold Function.uncurry symmAt
  simp only [ContinuousMap.coe_mk]
  fun_prop

private def orbit (x : A) : V →L[ℂ] V where
  toFun f := ⟨fun t => extendP P (symmAt x t f) (cosPoint t), by
    have h : Continuous (fun t => symmAt x t f) :=
      (symm_cont x).comp (continuous_const.prodMk continuous_id)
    fun_prop⟩
  map_add' f g := by
    ext1 t
    have e : symmAt x t (f + g) = symmAt x t f + symmAt x t g := by
      ext1 y
      simp [symmAt]
      ring
    simp [e]
  map_smul' c f := by
    ext1 t
    have e : symmAt x t (c • f) = c • symmAt x t f := by
      ext1 y
      simp [symmAt]
      ring
    simp [e]
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    unfold Function.uncurry
    simp only [ContinuousMap.coe_mk]
    have h := symm_cont x
    fun_prop

private def emb {X : Type} [TopologicalSpace X] :=
  Complex.ofRealCLM.compLeftContinuous ℝ X

private lemma extend_real (g : U) (y : I₀) :
    extendP P (emb g) y = ↑(P g y) := by
  have e : imPart (emb g) = 0 := by ext; rfl
  change (P g y : ℂ) + Complex.I * P (imPart (emb g)) y = _
  rw [e, map_zero]
  simp

private lemma mode_plus (k : ℤ) (s t : A) : mode k (s + t) = mode k s * mode k t := by
  simp only [mode, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private lemma pair (k : ℤ) (s : A) :
    (mode k s + mode k (-s)) / 2 = (cosineWave ℝ k.natAbs s : ℂ) := by
  rw [mode_flip]
  change (mode k s + conj (mode k s)) / 2 = ((mode (k.natAbs : ℤ) s).re : ℂ)
  rw [Int.natCast_natAbs, abs_eq_max_neg]
  rcases le_total (-k) k with h|h
  · rw [max_eq_left h]
    apply Complex.ext <;> simp
  · rw [max_eq_right h, show mode (-k) s = conj (mode k s) from fourier_neg]
    apply Complex.ext <;> simp

private lemma wave_cf (k : ℤ) (j : ℕ) :
    cf k (emb (cosineWave ℝ j)) =
    ((if k = (j : ℤ) then 1 else 0) + (if k = -(j : ℤ) then 1 else 0) : ℂ) / 2 := by
  have e : emb (cosineWave ℝ j) = (2 : ℂ)⁻¹ • (mode j + mode (-↑j)) := by
    ext1 s
    have h := pair (j : ℤ) s
    rw [Int.natAbs_natCast, mode_flip] at h
    change (cosineWave ℝ j s : ℂ) = (2 : ℂ)⁻¹ * (mode j s + mode (-↑j) s)
    rw [← h, show mode (-↑j) s = conj (mode j s) from fourier_neg]
    ring
  rw [e, map_smul, map_add, cf_mode, cf_mode, smul_eq_mul]
  ring

private def input (j : ℕ) : U := (cosineWave ℝ j).comp sectionCos

private lemma input_mem {j n : ℕ} (h : j ≤ n) :
    input j ∈ intervalPoly ℝ (-1) 1 n ∧ cosineLift ℝ (input j) = cosineWave ℝ j := by
  have e : cosineWave ℝ j ∈ (intervalPoly ℝ (-1) 1 n).map (cosineLift ℝ) := by
    rw [cosineSpan]
    exact Submodule.subset_span ⟨j, h, rfl⟩
  obtain ⟨g, hg, he⟩ := e
  have eq : input j = g := by
    ext y
    change cosineWave ℝ j (sectionCos y) = _
    rw [← he]
    change g (cosPoint (sectionCos y)) = _
    rw [cos_section]
  rw [eq]
  exact ⟨hg, he⟩

private lemma outside {n : ℕ} {k : ℤ} (hk : ¬ k.natAbs ≤ n)
    {g : U} (hg : g ∈ intervalPoly ℝ (-1) 1 n) :
    cf k (emb (cosineLift ℝ g)) = 0 := by
  have h : cosineLift ℝ g ∈ (intervalPoly ℝ (-1) 1 n).map (cosineLift ℝ) :=
    ⟨g, hg, rfl⟩
  rw [cosineSpan] at h
  generalize cosineLift ℝ g = f at h ⊢
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, hj, rfl⟩ := hf
    change j ≤ n at hj
    rw [wave_cf, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | smul c f _ ih =>
    rw [map_smul]
    exact (map_smul ((cf k).restrictScalars ℝ) c (emb f)).trans
      ((congrArg (c • ·) ih).trans (smul_zero c))

private lemma orbit_mode (x : A) (k : ℤ) :
    cf 0 (orbit P x (mode k)) =
      mode k x * cf k (emb (cosineLift ℝ (P (input k.natAbs)))) := by
  rw [cf_zero]
  change _ = mode k x * coefficient _ k
  rw [coefficient, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have e : symmAt x t (mode k) = (mode k x * conj (mode k t)) • emb (input k.natAbs) := by
    ext1 y
    change (mode k (x + -t + sectionCos y) + mode k (x + -t + -sectionCos y)) / 2 =
      (mode k x * conj (mode k t)) * (cosineWave ℝ k.natAbs (sectionCos y) : ℂ)
    rw [mode_plus, mode_plus k (x + -t), mode_plus, ← pair, mode_flip k t]
    ring
  change extendP P (symmAt x t (mode k)) (cosPoint t) =
    mode k x * ((P (input k.natAbs) (cosPoint t) : ℂ) * conj (mode k t))
  rw [e, map_smul, ContinuousMap.smul_apply, extend_real, smul_eq_mul]
  ring

private def truncAt (n : ℕ) (x : A) : V →L[ℂ] ℂ :=
  ∑ j ∈ frequencies n, mode j x • cf j

private lemma trunc_apply (n : ℕ) (x : A) (f : V) :
    truncAt n x f = partialSum n f x := by
  simp only [truncAt, sum_apply, smul_apply,
    smul_eq_mul, partialSum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

private lemma trunc_mode (n : ℕ) (x : A) (k : ℤ) :
    truncAt n x (mode k) = if k.natAbs ≤ n then mode k x else 0 := by
  have h : k ∈ frequencies n ↔ k.natAbs ≤ n := by
    rw [frequencies, Finset.mem_Icc]
    omega
  simp only [truncAt, sum_apply, smul_apply,
    smul_eq_mul, cf_mode, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', h]

variable {n : ℕ}
  (hr : ∀ g, P g ∈ intervalPoly ℝ (-1) 1 n)
  (hf : ∀ g ∈ intervalPoly ℝ (-1) 1 n, P g = g)

include hr hf in
private lemma identity_at (x : A) (f : V) :
    partialSum n f x = 2 * cf 0 (orbit P x f) - cf 0 f := by
  have hd : Dense (Submodule.span ℂ (Set.range (mode)) : Set V) := by
    intro g
    change g ∈ (Submodule.span ℂ (Set.range (@fourier (2 * Real.pi)))).topologicalClosure
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  have eq : truncAt n x = (2 : ℂ) • ((cf 0).comp (orbit P x)) - cf 0 := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨k, rfl⟩
    simp only [trunc_mode, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, orbit_mode, cf_mode, smul_eq_mul]
    by_cases h : k.natAbs ≤ n
    · obtain ⟨hg, he⟩ := input_mem h
      rw [ite_eq_left h, hf _ hg, he, wave_cf]
      by_cases hz : k = 0
      · subst k
        simp [mode]
        norm_num
      · split_ifs <;> first | omega | ring
    · rw [ite_eq_right h, outside h (hr _), ite_eq_right (by omega)]
      ring
  rw [← trunc_apply, eq]
  rfl

private lemma orbit_bound (x t : A) (f : C(A, ℝ)) :
    ‖orbit P x (emb f) t‖ ≤ ‖P‖ * ‖f‖ := by
  let g : U := ⟨fun y => (f (x + -t + sectionCos y) + f (x + -t + -sectionCos y)) / 2,
    by fun_prop⟩
  have e : symmAt x t (emb f) = emb g := by
    ext1 y
    change ((f _ : ℂ) + (f _ : ℂ)) / 2 = (g y : ℂ)
    simp [g]
  have hg : ‖g‖ ≤ ‖f‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro y
    dsimp only [g, ContinuousMap.coe_mk]
    rw [norm_div, Real.norm_ofNat, div_le_iff₀ (by norm_num), mul_two]
    exact (norm_add_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  change ‖extendP P (symmAt x t (emb f)) (cosPoint t)‖ ≤ _
  rw [e, extend_real, Complex.norm_real]
  exact ((P g).norm_coe_le_norm _).trans ((P.le_opNorm g).trans
    (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))

end Rotation
open Rotation

theorem averageProjection (n : ℕ)
    (P : C(CosInterval, ℝ) →L[ℝ] C(CosInterval, ℝ))
    (hr : ∀ g, P g ∈ intervalPoly ℝ (-1) 1 n)
    (hf : ∀ g ∈ intervalPoly ℝ (-1) 1 n, P g = g)
    (f : C(AngleCircle, ℝ)) (x : AngleCircle) :
    ‖partialSum n (fun t => (f t : ℂ)) x‖ ≤ (2 * ‖P‖ + 1) * ‖f‖ := by
  change ‖partialSum n (emb f) x‖ ≤ _
  rw [identity_at P hr hf, cf_zero, cf_zero]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat, add_mul, one_mul, mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (int_bound fun t => orbit_bound P x t f)
    (by norm_num)) (int_bound fun t => ?_)
  change ‖(f t : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  exact f.norm_coe_le_norm t

end JointExpansions.AN13
