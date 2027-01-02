import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.Faithful
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace IndexGeometry.AN10.MatrixNorm.Spec
open IndexGeometry.AN10.Star.Spec
open scoped CStarAlgebra NNReal
universe u v w

abbrev Mat (n : ℕ) (A : Type*) := CStarMatrix (Fin n) (Fin n) A
abbrev Power (n : ℕ) (H : Type*) := PiLp 2 (fun _ : Fin n => H)

def Action : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (H : Type v)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Representation A H), Function.Injective π → ∀ n : ℕ,
    letI := CStarAlgebra.spectralOrder A
    letI := CStarAlgebra.spectralOrderedRing A
    ∃ ρ : Representation (Mat n A) (Power n H),
      Function.Injective ρ ∧ (∀ X x i, ρ X x i = ∑ j, π (X i j) (x j)) ∧
      ∀ X, ‖ρ X‖ = ‖X‖

def Bounds : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (n : ℕ),
    letI := CStarAlgebra.spectralOrder A
    letI := CStarAlgebra.spectralOrderedRing A
    CompleteSpace (Mat n A) ∧ ∀ X : Mat n A,
    let b := Finset.univ.sup fun i => Finset.univ.sup fun j => ‖X i j‖₊
    (b : ℝ) ≤ ‖X‖ ∧ ‖X‖ ≤ n * (b : ℝ)

def block {A : Type*} [Zero A] {n m : ℕ} (X : Mat n A) (Y : Mat m A) : Mat (n+m) A :=
  CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0 (CStarMatrix.ofMatrix.symm Y)))

def flat {A : Type*} {n m : ℕ} (X : Mat n (Mat m A)) : Mat (n*m) A :=
  CStarMatrix.ofMatrix (Matrix.of fun i j =>
    X (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
      (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)

def Operations : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (n m : ℕ),
    letI := CStarAlgebra.spectralOrder A
    letI := CStarAlgebra.spectralOrderedRing A
    Continuous (fun p : Mat n A × Mat m A => block p.1 p.2) ∧
    Continuous (fun X : Mat n (Mat m A) => flat X)

def Functorial : Prop :=
  ∀ (A : Type u) (B : Type v) (C : Type w)
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] C) (n : ℕ) (X : Mat n A),
    CStarMatrix.mapₙₐ (NonUnitalStarAlgHom.id ℂ A) X = X ∧
    CStarMatrix.mapₙₐ (g.comp f) X = CStarMatrix.mapₙₐ g (CStarMatrix.mapₙₐ f X) ∧
    (∀ i j, CStarMatrix.mapₙₐ f X i j = f (X i j)) ∧
    (∀ Y : Mat n (Unitization ℂ A), ∀ i j,
      CStarMatrix.mapₙₐ (Unitization.starMap f).toNonUnitalStarAlgHom Y i j =
        Unitization.starMap f (Y i j)) ∧
    CStarMatrix.mapₙₐ (Unitization.starMap f).toNonUnitalStarAlgHom
      (CStarMatrix.mapₙₐ (inclusion A) X) =
      CStarMatrix.mapₙₐ (inclusion B) (CStarMatrix.mapₙₐ f X)

end IndexGeometry.AN10.MatrixNorm.Spec
