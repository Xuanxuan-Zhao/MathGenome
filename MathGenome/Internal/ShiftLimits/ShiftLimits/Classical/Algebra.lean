import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Algebra
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInterpolation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDifferences
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDiagonalization
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSingularValues

namespace ShiftLimits.Classical.Algebra

open scoped InnerProductSpace

open Specs.ShiftLimits.Classical.Algebra

theorem interpolationUniqueness : InterpolationUniqueness :=
  @OrdinaryV89.ApInterpolation.uniqueness

theorem lagrangeFormula : LagrangeFormula :=
  @OrdinaryV89.ApInterpolation.lagrangeFormula

theorem vandermondeDeterminant : VandermondeDeterminant :=
  @OrdinaryV89.ApInterpolation.vandermondeDeterminant

theorem binomialDifference : BinomialDifference :=
  OrdinaryV89.ApDifferences.binomialDifference

theorem binomialEvaluation : BinomialEvaluation := by
  intro K _ _ j x
  rw [OrdinaryV89.ApDifferencesSpec.binomialPolynomial, Polynomial.eval_mul,
    Polynomial.eval_C, descPochhammer_eval_eq_prod_range, div_eq_mul_inv, mul_comm]

theorem polynomialNewton : PolynomialNewton :=
  OrdinaryV89.ApDifferences.polynomialNewton

theorem integerNewton : IntegerNewton :=
  OrdinaryV89.ApDifferences.integerNewton

theorem integerUniqueness : IntegerUniqueness :=
  OrdinaryV89.ApDifferences.integerUniqueness

theorem coordinateNewton : CoordinateNewton :=
  OrdinaryV89.ApDifferences.coordinateNewton

theorem maximizerEigenvector : MaximizerEigenvector := by
  intro 𝕜 E _ _ _ _ A hA v hv hmax
  have h (w : E) (hw : ‖w‖ = 1) : RCLike.re ⟪A w, w⟫_𝕜 ≤ RCLike.re ⟪A v, v⟫_𝕜 := by
    rw [inner_re_symm (A w) w, inner_re_symm (A v) v]
    exact hmax w hw
  rw [inner_re_symm v (A v)]
  exact OrdinaryV89.ApDiagonalization.maximizerEigenvector A hA v hv h

theorem quadraticMaximum : QuadraticMaximum := by
  intro 𝕜 E _ _ _ _ A hA hdim
  obtain ⟨v, hv, hmax⟩ := OrdinaryV89.ApDiagonalization.quadraticMaximum A hA hdim
  have h (w : E) (hw : ‖w‖ = 1) : RCLike.re ⟪w, A w⟫_𝕜 ≤ RCLike.re ⟪v, A v⟫_𝕜 := by
    rw [inner_re_symm w (A w), inner_re_symm v (A v)]
    exact hmax w hw
  exact ⟨v, hv, h, maximizerEigenvector A hA v hv h⟩

theorem selfAdjointEigenbasis : SelfAdjointEigenbasis :=
  @OrdinaryV89.ApDiagonalization.selfAdjointEigenbasis

theorem commutingSelfAdjointEigenbasis : CommutingSelfAdjointEigenbasis :=
  @OrdinaryV89.ApDiagonalization.commutingSelfAdjointEigenbasis

theorem commutingUnitaryEigenbasis : CommutingUnitaryEigenbasis :=
  @OrdinaryV89.ApDiagonalization.commutingUnitaryEigenbasis

theorem matrixOperatorCorrespondence : MatrixOperatorCorrespondence :=
  @OrdinaryV89.ApDiagonalization.matrixOperatorCorrespondence

private noncomputable def euclideanIndexEquiv {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] :
    n ≃ Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) :=
  (Fintype.equivFin n).trans (finCongr finrank_euclideanSpace.symm)

theorem matrixQuadraticMaximum : MatrixQuadraticMaximum := by
  classical
  intro 𝕜 n _ _ A hA hn
  exact quadraticMaximum A.toEuclideanLin
    ((matrixOperatorCorrespondence.1 A).mpr hA) (by simpa using hn)

theorem hermitianMatrixEigenbasis : HermitianMatrixEigenbasis := by
  classical
  intro 𝕜 n _ _ A hA
  obtain ⟨b, eigenvalue, hb⟩ := selfAdjointEigenbasis A.toEuclideanLin
    ((matrixOperatorCorrespondence.1 A).mpr hA)
  let e := euclideanIndexEquiv (𝕜 := 𝕜) (n := n)
  exact ⟨b.reindex e.symm, eigenvalue ∘ e, fun j => by simpa using hb (e j)⟩

theorem commutingHermitianMatrixEigenbasis : CommutingHermitianMatrixEigenbasis := by
  intro 𝕜 n ι _ _ _ A hA hc
  obtain ⟨b, eigenvalue, hb⟩ := commutingSelfAdjointEigenbasis
    (fun i => (A i).toEuclideanLin) (fun i => (matrixOperatorCorrespondence.1 (A i)).mpr (hA i))
    (fun i j => (matrixOperatorCorrespondence.2.2 (A i) (A j)).mpr (hc i j))
  let e := euclideanIndexEquiv (𝕜 := 𝕜) (n := n)
  exact ⟨b.reindex e.symm, fun i => eigenvalue i ∘ e, fun i j => by simpa using hb i (e j)⟩

theorem commutingUnitaryMatrixEigenbasis : CommutingUnitaryMatrixEigenbasis := by
  intro n ι _ _ U hU hc
  obtain ⟨b, eigenvalue, hb⟩ := commutingUnitaryEigenbasis
    (fun i => (U i).toEuclideanLin) (fun i => (matrixOperatorCorrespondence.2.1 (U i)).mpr (hU i))
    (fun i j => (matrixOperatorCorrespondence.2.2 (U i) (U j)).mpr (hc i j))
  let e := euclideanIndexEquiv (𝕜 := ℂ) (n := n)
  exact ⟨b.reindex e.symm, fun i => eigenvalue i ∘ e, fun i j => by simpa using hb i (e j)⟩

theorem singularValues : SingularValues := by
  classical
  intro 𝕜 m n _ _ _ M
  obtain ⟨e, σ, hσ, heig, horth, hzero⟩ := OrdinaryV89.singularValues M
  refine ⟨e, σ, hσ, heig, horth, fun j hj => hzero j ?_⟩
  rw [hj]
  exact lt_irrefl 0

end ShiftLimits.Classical.Algebra
