import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C03_PRODUCT_POLYNOMIAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C03_STONE_REAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C03_STONE_COMPLEX
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Products

namespace JointExpansions.AN13

theorem realCoordinatePolynomialsDense (d : ℕ) (K : Set (Fin d → ℝ)) [CompactSpace K] :
    Dense (Set.range (MvPolynomial.aeval (R := ℝ)
      (fun i : Fin d => (⟨fun x : K => x.val i,
        (continuous_apply i).comp continuous_subtype_val⟩ : C(K, ℝ))))) := by
  let z : Fin d → C(K, ℝ) := fun i =>
    ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩
  let A := (MvPolynomial.aeval (R := ℝ) z).range
  have sep : A.SeparatesPoints := by
    intro x y h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun e : x.val = y.val => h (Subtype.ext e))
    have hz : z i ∈ A := ⟨MvPolynomial.X i, MvPolynomial.aeval_X z i⟩
    exact ⟨_, ⟨z i, hz, rfl⟩, hi⟩
  intro g
  change g ∈ A.topologicalClosure
  rw [realStoneWeierstrass A sep]
  exact Algebra.mem_top

theorem complexCoordinatePolynomialsDense (d : ℕ) (K : Set (Fin d → ℂ)) [CompactSpace K] :
    let z : Fin d → C(K, ℂ) := fun i =>
      ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩
    Dense (Set.range (MvPolynomial.aeval (R := ℂ) (Sum.elim z (fun i => star (z i))))) := by
  intro z
  let w := Sum.elim z (fun i => star (z i))
  let A := (MvPolynomial.aeval (R := ℂ) w).range
  have hw (i) : w i ∈ A := ⟨MvPolynomial.X i, MvPolynomial.aeval_X w i⟩
  have sep : A.SeparatesPoints := by
    intro x y h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun e : x.val = y.val => h (Subtype.ext e))
    exact ⟨_, ⟨z i, hw (.inl i), rfl⟩, hi⟩
  have hstar : ∀ f ∈ A, star f ∈ A := by
    rintro _ ⟨p, rfl⟩
    change star (MvPolynomial.aeval w p) ∈ A
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C]
      exact A.algebraMap_mem (star a)
    | add p q hp hq =>
      rw [map_add, star_add]
      exact A.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X, star_mul]
      refine A.mul_mem ?_ hp
      cases i with
      | inl j => exact hw (.inr j)
      | inr j =>
        change star (star (z j)) ∈ A
        rw [star_star]
        exact hw (.inl j)
  intro g
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨f, hf, he⟩ := complexStoneWeierstrass A sep hstar g ε hε
  exact ⟨f, hf, by rwa [dist_comm, dist_eq_norm]⟩

theorem productFunctionsDense {ι : Type*} [Fintype ι] (K : ι → Type*)
    [∀ i, TopologicalSpace (K i)] [∀ i, CompactSpace (K i)] [∀ i, T2Space (K i)]
    (𝕂 : Type*) [RCLike 𝕂] :
    Dense (Submodule.span 𝕂
      {g : C((∀ i, K i), 𝕂) | ∃ f : ∀ i, C(K i, 𝕂),
        ∀ x : ∀ i, K i, g x = ∏ i, f i (x i)} : Set C((∀ i, K i), 𝕂)) := by
  obtain ⟨A, hA, _, hd⟩ := productSpanDense K 𝕂
  rw [← hA]
  exact hd

end JointExpansions.AN13
