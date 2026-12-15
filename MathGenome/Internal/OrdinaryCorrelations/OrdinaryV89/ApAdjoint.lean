import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApAdjoint
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApGroupFlow
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ExpDerivative
import Batteries.Tactic.OpenPrivate

open scoped Manifold ContDiff Topology
open LocalUniformity LocalUniformity.ExpDerivative

namespace OrdinaryV89.ApAdjoint

set_option backward.isDefEq.respectTransparency false

open private tendsto_endomorphism_of_basis radial_deriv_at_zero contMDiff_conjugation
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ExpDerivative

universe u v

variable (N : NilpotentLieGroup.{u, v})

local notation "I" => 𝓘(ℝ, N.Model)
local notation "J" => 𝓘(ℝ, ℝ)

noncomputable def adjointCurve (X : N.Algebra) (t : ℝ) : N.Model →L[ℝ] N.Model :=
  adjoint N (N.exp (t • X))

theorem adjointCurveAdd : ApAdjointSpec.addExpected.{u, v} := by
  intro N X t h
  change adjoint N (N.exp ((t + h) • X)) = _
  rw [(oneParameter N X).2 t h]
  exact adjoint_mul N _ _

theorem adjointCurveDerivative : ApAdjointSpec.derivativeExpected.{u, v} := by
  intro N X
  change HasDerivAt (adjointCurve N X) (ApAdjointSpec.infinitesimalAdjoint N X) 0
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simp only [zero_add]
  apply tendsto_endomorphism_of_basis
  intro V
  have hd := (hasDerivAt_adjoint_exp_zero N X V).tendsto_slope_zero
  change Filter.Tendsto _ _ (𝓝 (show N.Model from LieAlgebra.ad ℝ N.Algebra X V))
  simp only [zero_add] at hd
  refine hd.congr (fun t ↦ ?_)
  rw [smul_apply, sub_apply]
  rfl

private theorem infinitesimalAdjoint_pow (X : N.Algebra) (t : ℝ) (j : ℕ) (V : N.Model) :
    ((t • ApAdjointSpec.infinitesimalAdjoint N X) ^ j) V =
      (show N.Model from ((LieAlgebra.ad ℝ N.Algebra (t • X)) ^ j) V) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ']
    change (t • ApAdjointSpec.infinitesimalAdjoint N X)
      (((t • ApAdjointSpec.infinitesimalAdjoint N X) ^ j) V) =
        (show N.Model from LieAlgebra.ad ℝ N.Algebra (t • X)
          (((LieAlgebra.ad ℝ N.Algebra (t • X)) ^ j) V))
    rw [ih, map_smul (LieAlgebra.ad ℝ N.Algebra)]
    rfl

theorem adjointCurveFiniteExponential : ApAdjointSpec.finiteExponentialExpected.{u, v} := by
  intro N s hs X t
  ext V
  simp only [sum_apply, smul_apply, infinitesimalAdjoint_pow]
  exact adjointExponential N s hs (t • X) V

theorem adjointCurveExponential : ApAdjointSpec.exponentialExpected.{u, v} := by
  intro N X t
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ N.Algebra N.Algebra).mp (nilpotentAlgebra N)
  have hcentral : N.lowerCentral (s + 1) = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  let A := t • ApAdjointSpec.infinitesimalAdjoint N X
  have hpow : A ^ s = 0 := by
    ext V
    change ((t • ApAdjointSpec.infinitesimalAdjoint N X) ^ s) V = 0
    rw [infinitesimalAdjoint_pow,
      ad_pow_eq_zero_of_lowerCentral N s hcentral]
    rfl
  rw [adjointCurveFiniteExponential N s hcentral X t]
  change (∑ j ∈ Finset.range s, (1 / (j.factorial : ℝ)) • A ^ j) = NormedSpace.exp A
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  change _ = ∑' j : ℕ, ((j.factorial : ℝ)⁻¹) • A ^ j
  rw [tsum_eq_sum (s := Finset.range s)]
  · simp only [one_div]
  · intro j hj
    rw [pow_eq_zero_of_le (by simpa using hj) hpow, smul_zero]

/-- Differentiating the translated one-parameter law gives the invariant velocity. -/
private theorem integralCurve_of_oneParameter {γ : ℝ → N.G}
    (hs : ContMDiff J I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ t u : ℝ, γ (t + u) = γ t * γ u) {V : N.Algebra}
    (hv : mfderiv J I γ 0 (1 : ℝ) = V) :
    IsMIntegralCurve γ (mulInvariantVectorField V) := by
  intro t
  let shift (r : ℝ) := t + r
  let L (g : N.G) := γ t * g
  have heq : γ ∘ shift = L ∘ γ := funext (hmul t)
  have hshift : HasDerivAt shift 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t
  have hl : MDifferentiableAt I I L (1 : N.G) :=
    contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hleft := mfderiv_comp_apply_of_eq (x := (0 : ℝ))
    (hs.mdifferentiableAt (x := t) (by simp)) hshift.differentiableAt.mdifferentiableAt
    (show shift 0 = t by simp [shift]) (1 : ℝ)
  have hright := mfderiv_comp_apply_of_eq (x := (0 : ℝ))
    hl (hs.mdifferentiableAt (by simp)) h0 (1 : ℝ)
  have hshift' : (show ℝ from mfderiv J J shift 0 (1 : ℝ)) = 1 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ shift 0 1 = 1
    rw [hshift.hasFDerivAt.fderiv]
    simp
  have ht : (show N.Model from mfderiv J I γ t (1 : ℝ)) =
      mulInvariantVectorField V (γ t) := calc
    _ = mfderiv J I γ t (mfderiv J J shift 0 (1 : ℝ)) :=
      (congrArg (fun r : ℝ ↦ (show N.Model from mfderiv J I γ t r)) hshift').symm
    _ = mfderiv J I (γ ∘ shift) 0 (1 : ℝ) := hleft.symm
    _ = mfderiv J I (L ∘ γ) 0 (1 : ℝ) :=
      congrArg (fun f : ℝ → N.G ↦ (show N.Model from mfderiv J I f 0 (1 : ℝ))) heq
    _ = mfderiv I I L 1 (mfderiv J I γ 0 (1 : ℝ)) := hright
    _ = mulInvariantVectorField V (γ t) :=
      congrArg (fun w : N.Model ↦ (show N.Model from mfderiv I I L 1 w)) hv
  apply (hs.mdifferentiableAt (x := t) (by simp)).hasMFDerivAt.congr_mfderiv
  ext1
  exact ht.trans (one_smul ℝ _).symm

private theorem conjugation_exp (g : N.G) (Y : N.Algebra) :
    g * N.exp Y * g⁻¹ = N.exp (adjoint N g Y) := by
  let C (k : N.G) := g * k * g⁻¹
  let a (r : ℝ) := N.exp (r • Y)
  let γ := C ∘ a
  have hc : ContMDiff I I ∞ C := contMDiff_conjugation N g
  have ha : ContMDiff J I ∞ a := (oneParameter N Y).1
  have ha0 : a 0 = 1 := by simp [a, (exponential N).1.1]
  have h0 : γ 0 = 1 := by simp [γ, C, ha0]
  have hmul (t u : ℝ) : γ (t + u) = γ t * γ u := by
    change C (a (t + u)) = C (a t) * C (a u)
    rw [show a (t + u) = a t * a u from (oneParameter N Y).2 t u]
    simp [C, mul_assoc]
  have hv : mfderiv J I γ 0 (1 : ℝ) = adjoint N g Y := by
    have hd := mfderiv_comp_apply_of_eq (x := (0 : ℝ))
      (hc.mdifferentiableAt (x := (1 : N.G)) (by simp))
      (ha.mdifferentiableAt (by simp)) ha0 (1 : ℝ)
    change mfderiv J I γ 0 (1 : ℝ) = adjoint N g (mfderiv J I a 0 (1 : ℝ)) at hd
    exact hd.trans (congrArg (fun w : N.Model ↦ adjoint N g w) (radial_deriv_at_zero N Y))
  have hi := integralCurve_of_oneParameter N (hc.comp ha) h0 hmul hv
  have he := ((ApGroupFlow.nilpotentFlow.1 N).2.2 (adjoint N g Y)).2 1
  simpa [γ, C, a] using congrFun (he.2 γ h0 hi) 1

theorem exponentialConjugation : ApAdjointSpec.conjugationExpected.{u, v} := by
  intro N X Y t
  have hinv : N.exp ((-t) • X) = (N.exp (t • X))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← (oneParameter N X).2, add_neg_cancel, zero_smul, (exponential N).1.1]
  rw [hinv]
  exact conjugation_exp N (N.exp (t • X)) Y

end OrdinaryV89.ApAdjoint
