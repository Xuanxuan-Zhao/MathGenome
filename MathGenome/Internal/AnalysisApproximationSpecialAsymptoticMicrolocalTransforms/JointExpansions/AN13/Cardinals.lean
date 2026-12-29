import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Cardinals
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.IntervalPoly

noncomputable section
namespace JointExpansions.AN13
open Polynomial
variable (𝕂 : Type*) [RCLike 𝕂] {a b : ℝ} {n : ℕ} (x : Fin (n+1) → Set.Icc a b)

private theorem nodes_injOn (hx : Function.Injective x) :
    Set.InjOn (fun k => ((x k).val : 𝕂)) ↑(Finset.univ : Finset (Fin (n+1))) := by
  intro i _ j _ h
  exact hx (Subtype.ext (RCLike.ofReal_injective h))

theorem cardinalFun_product (j : Fin (n+1)) (t : Set.Icc a b) :
    cardinalFun 𝕂 x j t = ∏ k ∈ Finset.univ.erase j,
      ((t.val : 𝕂) - (x k).val) / (((x j).val : 𝕂) - (x k).val) := by
  rw [cardinalFun, intervalRestrict_apply, cardinalPoly, Lagrange.basis, eval_prod]
  apply Finset.prod_congr rfl
  intro k _
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, div_eq_mul_inv]
  exact mul_comm _ _

theorem cardinalPoly_eval (hx : Function.Injective x) (j k : Fin (n+1)) :
    (cardinalPoly 𝕂 x j).eval ((x k).val : 𝕂) = if j = k then 1 else 0 := by
  split
  · subst k
    exact Lagrange.eval_basis_self (nodes_injOn 𝕂 x hx) (Finset.mem_univ j)
  · rename_i h
    exact Lagrange.eval_basis_of_ne (v := fun i => ((x i).val : 𝕂)) h (Finset.mem_univ k)

theorem cardinalFun_node (hx : Function.Injective x) (j k : Fin (n+1)) :
    cardinalFun 𝕂 x j (x k) = if j = k then 1 else 0 := by
  exact cardinalPoly_eval 𝕂 x hx j k

theorem nodalInterpolant_iff (hx : Function.Injective x) (y : Fin (n+1) → 𝕂) (p : 𝕂[X]) :
    (p.degree ≤ n ∧ ∀ j, p.eval ((x j).val : 𝕂) = y j) ↔
      p = nodalInterpolant 𝕂 x y := by
  have h := Lagrange.eq_interpolate_iff y (f := p) (nodes_injOn 𝕂 x hx)
  simp only [Finset.card_univ, Fintype.card_fin, ← mem_degreeLT, degreeLT_succ_eq_degreeLE,
    mem_degreeLE, Finset.mem_univ, forall_true_left] at h
  exact h

theorem nodalInterpolant_reproduce (hx : Function.Injective x) (p : 𝕂[X]) (hp : p.degree ≤ n) :
    nodalInterpolant 𝕂 x (fun j => p.eval ((x j).val : 𝕂)) = p := by
  exact ((nodalInterpolant_iff 𝕂 x hx _ p).mp ⟨hp, fun _ => rfl⟩).symm

theorem intervalInterpolant_eq_restrict (f : C(Set.Icc a b, 𝕂)) :
    intervalInterpolant 𝕂 x f =
      intervalRestrict 𝕂 a b (nodalInterpolant 𝕂 x (fun j => f (x j))) := by
  simp only [intervalInterpolant, cardinalFun, nodalInterpolant, Polynomial.C_mul',
    map_sum, map_smul]

theorem intervalInterpolant_iff (hx : Function.Injective x) (f g : C(Set.Icc a b, 𝕂)) :
    (g ∈ intervalPoly 𝕂 a b n ∧ ∀ j, g (x j) = f (x j)) ↔
      g = intervalInterpolant 𝕂 x f := by
  rw [intervalInterpolant_eq_restrict]
  let y := fun j => f (x j)
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, he⟩
    exact congrArg (intervalRestrict 𝕂 a b)
      ((nodalInterpolant_iff 𝕂 x hx y p).mp ⟨mem_degreeLE.mp hp, he⟩)
  · rintro rfl
    obtain ⟨hp, he⟩ := (nodalInterpolant_iff 𝕂 x hx y _).mpr rfl
    exact ⟨⟨_, mem_degreeLE.mpr hp, rfl⟩, he⟩

theorem intervalInterpolant_reproduce (hx : Function.Injective x) (f : C(Set.Icc a b, 𝕂)) (hf : f ∈ intervalPoly 𝕂 a b n) :
    intervalInterpolant 𝕂 x f = f := by
  exact ((intervalInterpolant_iff 𝕂 x hx f f).mp ⟨hf, fun _ => rfl⟩).symm

end JointExpansions.AN13
