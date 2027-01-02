import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Compacts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.MatrixNorm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.HilbertTensor

noncomputable section
namespace IndexGeometry.AN10.FiniteCorners.Spec
open Compacts.Spec Filter
open MatrixNorm.Spec (Mat)
open scoped CStarAlgebra
universe u

variable (A : Type u) [NonUnitalCStarAlgebra A]

def trunc (m : ℕ) : Star.Spec.Operator (tensorSpace A) :=
  ∑ i : Fin m, (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => H A) 2 i.val).comp
    (lp.evalCLM ℂ (fun _ : ℕ => H A) 2 i.val)

def Nesting : Prop := ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing A
  ∃ e : ∀ m, Mat m A →⋆ₙₐ[ℂ] B A,
    (∀ m, Isometry (e m)) ∧
    (∀ m X, (e m X).val = finiteCorner A m (CStarMatrix.ofMatrix.symm X)) ∧
    Monotone (fun m => Set.range (e m))

def Compression : Prop := ∀ (A : Type u) [NonUnitalCStarAlgebra A] (n : ℕ),
  letI := CStarAlgebra.spectralOrder (B A)
  letI := CStarAlgebra.spectralOrderedRing (B A)
  ∃ c : ℕ → Mat n (B A) →L[ℂ] Mat n (B A),
    (∀ m, ‖c m‖ ≤ 1) ∧
    (∀ m X i j, (c m X i j).val = trunc A m * (X i j).val * trunc A m ∧
      (c m X i j).val ∈ Set.range (finiteCorner A m)) ∧
    (∀ m X, (∀ i j, (X i j).val ∈ Set.range (finiteCorner A m)) → c m X = X) ∧
    ∀ S, IsCompact S → TendstoUniformlyOn (fun m X => c m X) id atTop S

abbrev U (A : Type*) [NonUnitalCStarAlgebra A] := Unitization ℂ A

def respects {D F : Type*} [CStarAlgebra D] [CStarAlgebra F] (g : D →⋆ₐ[ℂ] F) : Prop :=
  Isometry g ∧ (∀ x, IsUnit (g x) ↔ IsUnit x) ∧
  ∀ x, IsStarNormal x → ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ x) →
    g (cfc f x) = cfc f (g x)

def Comparison : Prop := ∀ (A : Type u) [NonUnitalCStarAlgebra A] (n m : ℕ), 0 < m →
  letI := CStarAlgebra.spectralOrder (U A)
  letI := CStarAlgebra.spectralOrderedRing (U A)
  letI := CStarAlgebra.spectralOrder (U (B A))
  letI := CStarAlgebra.spectralOrderedRing (U (B A))
  ∃ (E : StarSubalgebra ℂ (Mat n (U (B A)))) (_hc : IsClosed (E : Set (Mat n (U (B A))))),
    (∀ X, X ∈ E ↔ ∀ i j, (X i j).snd.val ∈ Set.range (finiteCorner A m)) ∧
    (letI := _hc
     ∃ φ : E →⋆ₐ[ℂ] Mat (n*m) (U A),
       respects (D := ↥E) (F := Mat n (U (B A))) E.subtype ∧ respects (D := ↥E) (F := Mat (n*m) (U A)) φ ∧
       (∀ X : E, ∀ i j (x : Matrix (Fin m) (Fin m) A),
        (X.val i j).snd.val = finiteCorner A m x → ∀ a b : Fin m,
        φ X (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b)) =
          (Unitization.inl (if a = b then (X.val i j).fst else 0) : U A) + (Unitization.inr (x a b) : U A)) ∧
       ∀ Y, Y ∈ Set.range φ ↔ ∃ P : Mat n ℂ, ∀ i j (a b : Fin m),
         (Y (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b))).fst =
           if a = b then P i j else 0)

def Scalars : Prop :=
  ∃ g : B ℂ →⋆ₙₐ[ℂ] K, Isometry g ∧ Function.Surjective g ∧
    ∀ z, (g (corner ℂ z)).val = z • (show Star.Spec.Operator SequenceSpace from e11)
end IndexGeometry.AN10.FiniteCorners.Spec
