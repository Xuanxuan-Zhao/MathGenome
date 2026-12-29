import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.AlgebraicData

noncomputable section
open FourVolumes.AN05
namespace JointExpansions.AN19

abbrev affinePolynomials := @AlgebraicSpec.affinePolynomials
abbrev complexGerm := @AlgebraicSpec.complexGerm
abbrev polynomialGerm := @AlgebraicSpec.polynomialGerm
abbrev pointValue := @AlgebraicSpec.pointValue
abbrev ambientLocal := @AlgebraicSpec.ambientLocal
abbrev ambientComparison := @AlgebraicSpec.ambientComparison
abbrev affinePoint := @AlgebraicSpec.affinePoint
abbrev localEquations := @AlgebraicSpec.localEquations
abbrev algebraicLocal := @AlgebraicSpec.algebraicLocal
abbrev smoothAt := @AlgebraicSpec.smoothAt
abbrev analyticLocal := @AlgebraicSpec.analyticLocal
abbrev localComparison := @AlgebraicSpec.localComparison
abbrev algebraicConstants := @AlgebraicSpec.algebraicConstants
abbrev localOperators := @AlgebraicSpec.localOperators
abbrev localOrder := @AlgebraicSpec.localOrder
abbrev algebraicD := @AlgebraicSpec.algebraicD
abbrev analyticConstants := @AlgebraicSpec.analyticConstants
abbrev analyticD := @AlgebraicSpec.analyticD
abbrev operatorExtension := @AlgebraicSpec.operatorExtension
abbrev coherentLeft := @AlgebraicSpec.coherentLeft
abbrev goodLocalFiltration := @AlgebraicSpec.goodLocalFiltration
abbrev extensionRelations := @AlgebraicSpec.extensionRelations
abbrev extendLeft := @AlgebraicSpec.extendLeft
abbrev analytification := @AlgebraicSpec.analytification
abbrev analyticGenerator := @AlgebraicSpec.analyticGenerator
abbrev analytifiedPiece := @AlgebraicSpec.analytifiedPiece

variable {n : ℕ}

theorem pointValue_eq_eval (x : Cn n) : pointValue x = MvPolynomial.eval x := by
  apply MvPolynomial.ringHom_ext
  · intro z
    rw [MvPolynomial.eval_C]
    change germValue 0 (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C z)) = z
    rw [MvPolynomial.eval₂Hom_C]
    rfl
  · intro i
    rw [MvPolynomial.eval_X]
    change germValue 0 (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i)) = x i
    rw [MvPolynomial.eval₂Hom_X', map_add]
    exact add_zero _

variable (p : affinePoint n) (e : operatorExtension p)
  {M : Type} [AddCommGroup M] [Module (algebraicD p) M]

theorem analyticGenerator_add (m l : M) :
    analyticGenerator p e (m+l) = analyticGenerator p e m + analyticGenerator p e l := by
  rw [← sub_eq_iff_eq_add, ← sub_eq_zero, sub_right_comm]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.subset_span (Or.inl ⟨m,l,rfl⟩)

theorem analyticGenerator_smul (P : algebraicD p) (m : M) :
    analyticGenerator p e (P • m) = e.val P • analyticGenerator p e m := by
  rw [← sub_eq_zero]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply Submodule.subset_span
  refine Or.inr ⟨P,m,?_⟩
  dsimp only
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

end JointExpansions.AN19
