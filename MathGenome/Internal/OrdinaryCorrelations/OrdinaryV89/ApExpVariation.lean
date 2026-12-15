import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApExpVariation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApGroupFlow
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApMaurerCartan
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ExpDerivative
import Batteries.Tactic.OpenPrivate

open scoped Manifold ContDiff Topology
open LocalUniformity

namespace OrdinaryV89.ApExpVariation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open ApExpVariationSpec (surface parameterVelocity adjointOperator)

variable (N : NilpotentLieGroup)
local notation "I" => 𝓘(ℝ, N.Model)
local notation "P" => (ℝ × ℝ)
local notation "J" => 𝓘(ℝ, P)
local notation "R" => 𝓘(ℝ, ℝ)

private theorem surface_smooth (X V : N.Algebra) :
    ContMDiff J I ∞ (surface N X V) := by
  let x : N.Model := X
  let v : N.Model := V
  let arg (p : P) : N.Model := p.1 • (x + p.2 • v)
  have h : ContDiff ℝ ∞ arg :=
    contDiff_fst.smul (contDiff_const.add (contDiff_snd.smul contDiff_const))
  have hm : ContMDiff J I ∞ arg := h.contMDiff
  exact ((ApGroupFlow.nilpotentFlow.1 N).2.1).comp hm

private theorem slice_mfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → N.G} {p v : E} {t : ℝ} {line : ℝ → E}
    (hf : MDifferentiableAt 𝓘(ℝ, E) I f p) (hl : line t = p) (hd : HasDerivAt line v t) :
    mfderiv R I (f ∘ line) t ((NormedSpace.fromTangentSpace t).symm 1) =
      mfderiv 𝓘(ℝ, E) I f p v := by
  have h := mfderiv_comp_apply_of_eq (x := t) hf hd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hl
    ((NormedSpace.fromTangentSpace t).symm (1 : ℝ))
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h
  change mfderiv R I (f ∘ line) t ((NormedSpace.fromTangentSpace t).symm 1) =
    mfderiv 𝓘(ℝ, E) I f p ((1 : ℝ) • v) at h
  simpa only [one_smul] using h

theorem timeVelocity : ApExpVariationSpec.timeVelocityExpected := by
  intro N X V t w
  let Y : N.Algebra := X + w • V
  have hd : HasDerivAt (fun r : ℝ ↦ (r, w)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
  have h := slice_mfderiv N ((surface_smooth N X V).mdifferentiableAt (by simp)) rfl hd
  have hflow := ((ApGroupFlow.nilpotentFlow.2.1 N).1.2 Y).2 t
  unfold ApExpVariationSpec.timeVelocity ApMaurerCartanSpec.leftVelocity
  rw [← h]
  change ApVectorFieldsSpec.leftTrivialization (surface N X V (t, w))
    (mfderiv R 𝓘(ℝ, N.Model) (fun r : ℝ ↦ N.exp (r • Y)) t
      ((NormedSpace.fromTangentSpace t).symm 1)) = Y
  rw [hflow]
  exact ApVectorFields.leftTrivializationFrame (surface N X V (t, w)) Y

theorem initialParameterVelocity : ApExpVariationSpec.initialParameterVelocityExpected := by
  intro N X V w
  have hd : HasDerivAt (fun r : ℝ ↦ ((0 : ℝ), r)) (0, 1) w :=
    (hasDerivAt_const w (0 : ℝ)).prodMk (hasDerivAt_id w)
  have h := slice_mfderiv N ((surface_smooth N X V).mdifferentiableAt (by simp)) rfl hd
  have he : surface N X V ∘ (fun r : ℝ ↦ ((0 : ℝ), r)) = fun _ ↦ N.exp 0 := by
    funext r
    simp [surface]
  unfold parameterVelocity ApMaurerCartanSpec.leftVelocity
  rw [← h, he, mfderiv_const, zero_apply, map_zero]

open private chartForm differentiable_chartForm velocity_in_chart from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApMaurerCartan

private theorem parameterVelocity_differentiable (X V : N.Algebra) (p : P) :
    DifferentiableAt ℝ (fun q : P ↦ (parameterVelocity N X V q : N.Model)) p := by
  let z := surface N X V
  let f := extChartAt I (z p) ∘ z
  have hz := (surface_smooth N X V) p
  have hf : ContDiffAt ℝ ∞ f p := (contMDiffAt_extChartAt.comp p hz).contDiffAt
  have hB : DifferentiableAt ℝ (chartForm (z p) ∘ f) p :=
    (differentiable_chartForm (z p)).comp p (hf.differentiableAt (by simp))
  have hD : DifferentiableAt ℝ (fun q ↦ fderiv ℝ f q (0, 1)) p :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  exact (hB.clm_apply hD).congr_of_eventuallyEq (velocity_in_chart hz (0, 1))

theorem variationODE : ApExpVariationSpec.variationODEExpected := by
  intro N X V t
  let p : P := (t, 0)
  let a : P → N.Model := ApExpVariationSpec.timeVelocity N X V
  let b : P → N.Model := parameterVelocity N X V
  let x : N.Model := X
  let v : N.Model := V
  let affine (q : P) : N.Model := x + q.2 • v
  have ha : a = affine :=
    funext fun q ↦ timeVelocity N X V q.1 q.2
  have had : fderiv ℝ a p (0, 1) = v := by
    have hlin := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).smul_const
      v).const_add x
    rw [ha]
    change fderiv ℝ (fun q : P ↦ x + q.2 • v) p (0, 1) = _
    rw [hlin.fderiv]
    simp
  have h := ApMaurerCartan.surfaceIdentity
    (Module.finBasis ℝ N.Algebra) (surface N X V) p (surface_smooth N X V p)
  have hm : fderiv ℝ b p (1, 0) - fderiv ℝ a p (0, 1) =
      (-⁅ApExpVariationSpec.timeVelocity N X V p, parameterVelocity N X V p⁆ : N.Algebra) :=
    h.1.trans h.2
  rw [had] at hm
  have haq : ApExpVariationSpec.timeVelocity N X V p = X := by
    simpa [p] using timeVelocity N X V t 0
  rw [haq] at hm
  have hd : HasDerivAt (fun r : ℝ ↦ (r, (0 : ℝ))) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
  have hbDiff : DifferentiableAt ℝ b p := parameterVelocity_differentiable N X V p
  have hbDeriv : HasFDerivAt b (fderiv ℝ b p) p := hbDiff.hasFDerivAt
  have hb' : HasDerivAt (fun r : ℝ ↦ b (r, 0)) (fderiv ℝ b p (1, 0)) t :=
    hbDeriv.comp_hasDerivAt t hd
  let bracket : N.Algebra := ⁅X, parameterVelocity N X V p⁆
  let C : N.Model := bracket
  have hd' : fderiv ℝ b p (1, 0) = v - C := by
    change fderiv ℝ b p (1, 0) - v = -C at hm
    exact (sub_eq_iff_eq_add.mp hm).trans (by abel)
  change HasDerivAt (fun r : ℝ ↦ b (r, 0)) (v - C) t
  exact hb'.congr_deriv hd'

private theorem adjointOperator_pow (X W : N.Algebra) (j : ℕ) :
    (adjointOperator N X ^ j) W = ((LieAlgebra.ad ℝ N.Algebra X) ^ j) W := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ']
    exact congrArg (adjointOperator N X) ih

private theorem adjointOperator_nilpotent (X : N.Algebra) (s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) : adjointOperator N X ^ s = 0 := by
  ext W
  rw [adjointOperator_pow, ExpDerivative.ad_pow_eq_zero_of_lowerCentral N s hs X]
  rfl

theorem variationSeries : ApExpVariationSpec.variationSeriesExpected := by
  intro N s hs X V t
  let A := adjointOperator N X
  have heq := ExpDerivative.eq_sum_of_hasDerivAt_sub A s (adjointOperator_nilpotent N X s hs)
    V (fun r ↦ parameterVelocity N X V (r, 0)) (initialParameterVelocity N X V 0)
    (variationODE N X V) t
  refine heq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← neg_one_smul ℝ A, smul_pow, smul_apply, smul_smul,
    adjointOperator_pow]
  congr 1
  ring

open private hasDerivAt_factorial_term from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ExpDerivative

private theorem exp_adjoint_apply (X V : N.Algebra) (s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) (r : ℝ) :
    NormedSpace.exp ((-r) • adjointOperator N X) V =
      ∑ j ∈ Finset.range s, (r ^ j / (j.factorial : ℝ)) •
        ((-adjointOperator N X) ^ j) V := by
  let A := adjointOperator N X
  have hz : ((-r) • A) ^ s = 0 := by
    rw [smul_pow, adjointOperator_nilpotent N X s hs, smul_zero]
  rw [NormedSpace.exp_eq_tsum ℝ]
  change (∑' j : ℕ, ((j.factorial : ℝ)⁻¹) • ((-r) • A) ^ j) (V : N.Model) = _
  rw [tsum_eq_sum (s := Finset.range s)]
  · rw [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (-r) • A = r • (-A) by simp, smul_pow, smul_smul,
      smul_apply, div_eq_mul_inv, mul_comm]
  · intro j hj
    have hjs : s ≤ j := Nat.le_of_not_gt (fun h ↦ hj (Finset.mem_range.mpr h))
    have hp : ((-r) • A) ^ j = 0 := by
      rw [← Nat.sub_add_cancel hjs, pow_add, hz, mul_zero]
    rw [hp, smul_zero]

theorem variationIntegral : ApExpVariationSpec.variationIntegralExpected := by
  intro N X V t
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ N.Algebra N.Algebra).mp
    (ExpDerivative.nilpotentAlgebra N)
  have hs' : N.lowerCentral (s + 1) = ⊥ := by simpa [NilpotentLieGroup.lowerCentral] using hs
  let A := adjointOperator N X
  let H (r : ℝ) : N.Model := NormedSpace.exp ((-r) • A) V
  let Q (r : ℝ) : N.Model :=
    ∑ j ∈ Finset.range s, (r ^ (j + 1) / ((j + 1).factorial : ℝ)) • ((-A) ^ j) V
  have hQ (r : ℝ) : HasDerivAt Q (H r) r := by
    change HasDerivAt Q (NormedSpace.exp ((-r) • A) V) r
    rw [exp_adjoint_apply N X V s hs']
    exact HasDerivAt.fun_sum (u := Finset.range s)
      (fun j _ ↦ (hasDerivAt_factorial_term j r).smul_const (((-A) ^ j) V))
  have hH : Continuous H := by
    have he : H = fun r ↦ ∑ j ∈ Finset.range s, (r ^ j / (j.factorial : ℝ)) •
        ((-A) ^ j) V := funext (exp_adjoint_apply N X V s hs')
    rw [he]
    fun_prop
  have h0 : Q 0 = 0 := by simp [Q, zero_pow (Nat.succ_ne_zero _)]
  change parameterVelocity N X V (t, 0) = ∫ r in (0 : ℝ)..t, H (t - r)
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hQ r) (hH.intervalIntegrable 0 t),
    h0, sub_zero]
  exact ExpDerivative.eq_sum_of_hasDerivAt_sub A s (adjointOperator_nilpotent N X s hs')
    V (fun r ↦ parameterVelocity N X V (r, 0)) (initialParameterVelocity N X V 0)
    (variationODE N X V) t

theorem timeOne : ApExpVariationSpec.timeOneExpected := by
  intro N X V
  have hd : HasDerivAt (fun r : ℝ ↦ ((1 : ℝ), r)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk (hasDerivAt_id 0)
  have h := slice_mfderiv N ((surface_smooth N X V).mdifferentiableAt (by simp)) rfl hd
  let x : N.Model := X
  let v : N.Model := V
  let line (r : ℝ) : N.Model := x + r • v
  let expMap : N.Model → N.G := fun Y ↦ N.exp Y
  have he : surface N X V ∘ (fun r : ℝ ↦ ((1 : ℝ), r)) = expMap ∘ line := by
    funext r
    simp [surface, expMap, line, x, v]
  have hl : HasDerivAt line v 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hline : line 0 = x := by simp [line]
  have hExp : MDifferentiableAt 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) expMap x :=
    (ApGroupFlow.nilpotentFlow.1 N).2.1.mdifferentiableAt (by simp)
  unfold parameterVelocity ApMaurerCartanSpec.leftVelocity
  rw [← h, he, slice_mfderiv N hExp hline hl]
  have hz : surface N X V (1, 0) = N.exp X := by simp [surface]
  rw [hz]

/-- At time one the variation series computes the left-trivialized differential of exp. -/
theorem logarithmicDerivative : ApExpVariationSpec.logarithmicDerivativeExpected := by
  change ExpDerivativeSpec.logarithmicDerivativeStatement
  intro N s hs X V
  calc
    ApVectorFieldsSpec.leftTrivialization (N.exp X)
        (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model)
          (fun Y : N.Model ↦ N.exp Y) (X : N.Model) V) =
        parameterVelocity N X V (1, 0) := (timeOne N X V).symm
    _ = _ := by simpa only [one_pow, mul_one] using variationSeries N s hs X V 1

end

end OrdinaryV89.ApExpVariation
