import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TaylorJet
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Symbols
import MathGenome.Internal.FourierSobolev.P102.U4.PointSupport

noncomputable section
namespace FourVolumes.EQ01.TaylorJet
open FourVolumes.EQ01.Symbols
open P102.U4
open scoped ContDiff

abbrev polynomial : Spec.polynomialType := @Spec.polynomial

variable {n N m : ℕ}

private theorem index_ext {a b : Index n m} (h : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨d, α⟩
  rcases b with ⟨e, β⟩
  change α.val = β.val at h
  have hd : d = e := Fin.ext (α.property.symm.trans ((congrArg Multiset.card h).trans β.property))
  subst e
  exact congrArg (Sigma.mk d) (Subtype.ext h)

private theorem word_sum {ι : Type} [Fintype ι] (c : ι → ℝ) (f : ι → Space n → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (l : List (Fin n)) :
    partialWord (fun x => ∑ i, c i * f i x) l =
      fun x => ∑ i, c i * partialWord (f i) l x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    funext x
    simp only [partialWord, ih]
    have hd (i : ι) : DifferentiableAt ℝ (partialWord (f i) l) x :=
      ((partialWord_contDiff (hf i) l).differentiable (by simp)).differentiableAt
    rw [fderiv_fun_sum (A := fun i y => c i * partialWord (f i) l y)
      (fun i _ => (hd i).const_mul (c i)), ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [fderiv_const_mul (hd i)]
    rfl

/-- The normalized Taylor polynomial realizes the entire prescribed jet. -/
theorem realizes (p : Space n) (c : Jet ℝ n N m) : jet m (polynomial p c) p = c := by
  classical
  funext b j
  let f : Index n m → Space n → ℝ := fun a x =>
    ∏ i, (x i - p i) ^ a.2.val.count i / (a.2.val.count i).factorial
  have hf (a : Index n m) : ContDiff ℝ ∞ (f a) := by
    apply contDiff_prod
    intro i _
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const).pow _ |>.div_const _
  have he : (fun x => polynomial p c x j) = fun x => ∑ a, c a j * f a x := by
    funext x
    simp only [polynomial, Spec.polynomial, f, Finset.prod_div_distrib,
      Symbols.Spec.multiFactorial, Nat.cast_prod, mul_div_assoc]
  change multiPartial (fun x => polynomial p c x j) b.2.val p = _
  rw [he, multiPartial, word_sum (fun a => c a j) f hf]
  change ∑ a, c a j * multiPartial (f a) b.2.val p = c b j
  have h (a : Index n m) : multiPartial (f a) b.2.val p =
      if b.2.val = a.2.val then 1 else 0 :=
    multiPartial_normalizedMonomial p a.2.val b.2.val
  rw [Finset.sum_eq_single b]
  · rw [h b, ite_eq_left rfl, mul_one]
  · intro a _ ha
    rw [h, ite_eq_right (fun e => ha (index_ext e.symm)), mul_zero]
  · simp

end FourVolumes.EQ01.TaylorJet
