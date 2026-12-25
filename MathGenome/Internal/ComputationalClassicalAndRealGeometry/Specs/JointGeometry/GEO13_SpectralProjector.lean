import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Data.Matrix.Block
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_AffineCharts

open Matrix Set
open scoped Matrix.Norms.Elementwise Topology

namespace Specs.JointGeometry.SpectralProjector
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Rect (k l : ℕ) := Matrix (Fin l) (Fin k) ℝ
abbrev BlockMat (k l : ℕ) := Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℝ

def IsProjector {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℕ) (P : Matrix n n ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ P.trace = k

def IsUpperProjector {n : Type*} [Fintype n] [DecidableEq n]
    (Q P : Matrix n n ℝ) : Prop :=
  ∀ (t : ℝ) (v : n → ℝ), Q *ᵥ v = t • v →
    P *ᵥ v = if 1 / 2 < t then v else 0

def graphFrame {k l : ℕ} (T : Rect k l) : Matrix (Fin k ⊕ Fin l) (Fin k) ℝ :=
  Matrix.of (Sum.elim (1 : Mat k) T)

noncomputable def graphProjector {k l : ℕ} (T : Rect k l) : BlockMat k l :=
  let E := graphFrame T
  E * (Eᵀ * E)⁻¹ * Eᵀ

noncomputable def graphCoordinate {k l : ℕ} (P : BlockMat k l) : Rect k l :=
  P.toBlocks₂₁ * P.toBlocks₁₁⁻¹

def riccati {k l : ℕ} (Q : BlockMat k l) (T : Rect k l) : Rect k l :=
  Q.toBlocks₂₁ + Q.toBlocks₂₂ * T - T * Q.toBlocks₁₁ - T * Q.toBlocks₁₂ * T

def RationalPlaneChart : Prop :=
  ∀ {k l : ℕ}, (∀ T : Rect k l,
    IsUnit (graphProjector T).toBlocks₁₁ ∧
    IsProjector k (graphProjector T) ∧
    graphCoordinate (graphProjector T) = T ∧
    Set.range ((graphProjector T).mulVec) = Set.range ((graphFrame T).mulVec)) ∧
  (∀ P : BlockMat k l, IsProjector k P → IsUnit P.toBlocks₁₁ →
    graphProjector (graphCoordinate P) = P)

def RiccatiEquation : Prop :=
  ∀ {k l : ℕ} (Q : BlockMat k l) (T : Rect k l), Qᵀ = Q →
    (Commute Q (graphProjector T) ↔ riccati Q T = 0)

def SylvesterDerivative : Prop :=
  ∀ {k l : ℕ} (Q : BlockMat k l),
    ∃ D : Rect k l →L[ℝ] Rect k l,
      (∀ H, D H = Q.toBlocks₂₂ * H - H * Q.toBlocks₁₁) ∧
      HasFDerivAt (riccati Q) D 0

def SeparatedSylvester : Prop :=
  ∀ {k l : ℕ} (A : Mat k) (B : Mat l), Aᵀ = A → Bᵀ = B →
    Disjoint (spectrum ℝ A) (spectrum ℝ B) →
    ∃ D : Rect k l ≃L[ℝ] Rect k l, ∀ H, D H = B * H - H * A

def LocalSpectralBranch : Prop :=
  ∀ {n k : ℕ} (P : Mat n), IsProjector k P →
    ∀ c : ℝ, 0 < c → c < 1 / 2 →
    ∃ (U V : Set (Mat n)) (S : Mat n → Mat n),
      IsOpen U ∧ P ∈ U ∧ IsOpen V ∧ P ∈ V ∧
      S P = P ∧ ContDiffOn ℝ ⊤ S U ∧
      ∀ Q ∈ U, Qᵀ = Q →
        spectrum ℝ Q ⊆ Metric.ball (0 : ℝ) c ∪ Metric.ball 1 c ∧
        S Q ∈ V ∧ IsProjector k (S Q) ∧ Commute Q (S Q) ∧
        IsUpperProjector Q (S Q) ∧
        ∀ A ∈ V, IsProjector k A → Commute Q A → A = S Q

def CompactC1Control : Prop :=
  ∀ {d n k : ℕ} (W K : Set (Fin d → ℝ)) (B : (Fin d → ℝ) → Mat n),
    IsOpen W → K ⊆ W → IsCompact K → ContDiffOn ℝ 1 B W →
    (∀ x ∈ W, IsProjector k (B x)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (δ : ℝ) (U : Set (Mat n)) (S : Mat n → Mat n),
      0 < δ ∧ IsOpen U ∧ B '' K ⊆ U ∧ ContDiffOn ℝ ⊤ S U ∧
      (∀ x ∈ K, S (B x) = B x) ∧
      ∀ Q : (Fin d → ℝ) → Mat n, ContDiffOn ℝ 1 Q W →
        (∀ x ∈ K, (Q x)ᵀ = Q x ∧ ‖Q x - B x‖ < δ ∧
          ContinuousLinearMap.opNorm (fderiv ℝ Q x - fderiv ℝ B x) < δ) →
        ∀ x ∈ K, Q x ∈ U ∧ IsProjector k (S (Q x)) ∧ Commute (Q x) (S (Q x)) ∧
          IsUpperProjector (Q x) (S (Q x)) ∧
          ‖S (Q x) - B x‖ < ε ∧ ContinuousLinearMap.opNorm (fderiv ℝ (S ∘ Q) x - fderiv ℝ B x) < ε

open RealAffine

noncomputable def regularCommutingLocus {d n : ℕ} (k : ℕ)
    (numerator : Matrix (Fin n) (Fin n) (Poly d)) (denominator : Poly d) :
    Set (Point (d + n * n)) :=
  {y | let x : Point d := fun i => y (Fin.castAdd (n*n) i)
       let A : Mat n := fun i j => y (Fin.natAdd d (finProdFinEquiv (i,j)))
       let Q : Mat n := fun i j => MvPolynomial.eval x (numerator i j) /
          MvPolynomial.eval x denominator
       IsProjector k A ∧ Commute Q A}

/-- At a branch point of the regular commuting graph, its full real
vanishing ideal gives a regular local ring of the base dimension. -/
def RegularCommutingGraph : Prop :=
  ∀ {d n k : ℕ}
    (numerator : Matrix (Fin n) (Fin n) (Poly d)) (denominator : Poly d),
    (∀ x : Point d, MvPolynomial.eval x denominator ≠ 0) →
    numeratorᵀ = numerator →
    ∀ y : regularCommutingLocus k numerator denominator,
      let x : Point d := fun i => y.val (Fin.castAdd (n*n) i)
      let A : Mat n := fun i j => y.val (Fin.natAdd d (finProdFinEquiv (i,j)))
      let Q : Mat n := fun i j => MvPolynomial.eval x (numerator i j) /
        MvPolynomial.eval x denominator
      (1 / 2 : ℝ) ∉ spectrum ℝ Q → IsUpperProjector Q A →
      localDimension (evalPoint y) = (d : WithBot ℕ∞) ∧ isNonsingularAt y

end Specs.JointGeometry.SpectralProjector
