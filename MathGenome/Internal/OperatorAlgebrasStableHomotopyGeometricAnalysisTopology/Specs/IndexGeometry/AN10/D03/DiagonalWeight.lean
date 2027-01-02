import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DiagonalIdeal

noncomputable section
namespace IndexGeometry.AN10.DiagonalWeight
open HilbertTensor SchmidtModel DiagonalIdeal
open scoped InnerProductSpace ENNReal
universe u v w
variable {I : Type u} {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def phase (t a : ℝ) : ℂ := Complex.exp ((t * Real.log a : ℝ) * Complex.I)

def diag (M : K ≃ₗᵢ[ℂ] Scalar I) (a : I → ℝ) (x y : K) : Prop :=
  ∀ p, M y p = (a p : ℂ) * M x p

def positiveSA (R : K → K → Prop) : Prop :=
  (∀ x y, R x y ↔ ∀ z w, R z w → ⟪w,x⟫_ℂ = ⟪z,y⟫_ℂ) ∧
  ∀ x y, R x y → 0 ≤ (⟪x,y⟫_ℂ).re

def powers [CompleteSpace K] (M : K ≃ₗᵢ[ℂ] Scalar I) (a : I → ℝ) (U : ℝ → K →L[ℂ] K) : Prop :=
  (∀ t x p, M (U t x) p = phase t (a p) * M x p) ∧ U 0 = 1 ∧
  (∀ s t, U (s+t) = U s * U t) ∧ ∀ t, star (U t) = U (-t)

/-- The two output columns must both belong to the Hilbert–Schmidt space. -/
def initial [CompleteSpace K] (b : HilbertBasis I ℂ K) (d : I → ℝ) :
    Set (HS I K × HS I K) :=
  {P | ∃ A : K →L[ℂ] K,
    (∀ j, P.1 j = (Real.sqrt (d j) : ℂ) • A (b j)) ∧
    (∀ j, P.2 j = (Real.sqrt (d j) : ℂ) • (star A) (b j))}

def ratio (d : I → ℝ) (p : I × I) := d p.2 / d p.1

/-- Identify the column graph with the graph in any realization satisfying
the weight domain and column formulas. -/
def initialAgreement [CompleteSpace K] (b : HilbertBasis I ℂ K) (d : I → ℝ) : Prop :=
  ∀ (N : Submodule ℂ (K →L[ℂ] K)) (Λ : N →ₗ[ℂ] HS I K),
    (∀ A, A ∈ N ↔ weight b d (star A * A) < ∞) →
    (∀ (A : N) j, Λ A j = (Real.sqrt (d j) : ℂ) • A.val (b j)) →
    ∀ X Y, (X,Y) ∈ initial b d ↔
      ∃ A B : N, B.val = star A.val ∧ Λ A = X ∧ Λ B = Y

def Spec.result : Prop :=
  DiagonalIdeal.Spec.laws.{u,v,w} ∧ DiagonalIdeal.Spec.realization.{u,v} ∧
  ∀ (I : Type u) (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] [Countable I]
    (b : HilbertBasis I ℂ K) (d : I → ℝ), (∀ j, 0 < d j) →
  ∃ (M : HS I K ≃ₗᵢ[ℂ] Scalar (I × I))
    (J : HS I K ≃ₗᵢ⋆[ℂ] HS I K) (L : (K →L[ℂ] K) → HS I K →L[ℂ] HS I K)
    (U : ℝ → K →L[ℂ] K) (V : ℝ → HS I K →L[ℂ] HS I K),
    let B := diag M (fun p => Real.sqrt (ratio d p))
    let D := diag M (ratio d)
    (∀ X i j, M X (j,i) = ⟪b i, op b X (b j)⟫_ℂ) ∧
    (∀ X, op b (J X) = (op b X).adjoint) ∧ Function.Involutive J ∧
    (∀ A X, op b (L A X) = A.comp (op b X)) ∧
    (∀ T, T ∈ Star.Spec.commutant (HS I K) (Set.range L) ↔
      ∃ A, ∀ X, T X = J (L A (J X))) ∧
    positiveSA (diagonalGraph b d) ∧ initialAgreement b d ∧
    (∀ X Y, (X,Y) ∈ closure (initial b d) ↔ B X (J Y)) ∧
    positiveSA B ∧ positiveSA D ∧ (∀ X Z, D X Z ↔ ∃ Y, B X Y ∧ B Y Z) ∧
    powers b.repr d U ∧ powers M (ratio d) V ∧
    (∀ t X, op b (V t X) = U t * op b X * U (-t)) ∧
    (∀ t A, V t * L A * V (-t) = L (U t * A * U (-t))) ∧
    ∀ (I' : Type u) [Countable I'] (c : HilbertBasis I' ℂ K)
      (e : I' → ℝ), (∀ j, 0 < e j) →
      ∃ W : ℝ → K →L[ℂ] K, powers c.repr e W ∧
        let u := fun t => W t * U (-t)
        (∀ t, star (u t) * u t = 1 ∧ u t * star (u t) = 1) ∧
        (∀ s t, u (s+t) = u s * (U s * u t * U (-s))) ∧
        ∀ t A, W t * A * W (-t) = u t * (U t * A * U (-t)) * star (u t)
end IndexGeometry.AN10.DiagonalWeight
