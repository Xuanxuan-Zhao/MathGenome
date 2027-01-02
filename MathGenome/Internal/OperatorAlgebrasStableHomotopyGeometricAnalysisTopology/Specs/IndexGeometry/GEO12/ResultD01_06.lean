import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Getzler
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Mehler

noncomputable section
namespace IndexGeometry.GEO12.NormalOperator
open Getzler Mehler
open scoped TensorProduct ContDiff Matrix.Norms.Elementwise

variable {m r : ℕ}

def curvature (P : Local (2*m) (Coef r)) (i j : Fin (2*m)) : E m :=
  ∑ a, ∑ b, (P.R i j a b / 2) • (wedge a * wedge b)

def entry (m : ℕ) (k l : Fin r) : Forms (2*m) (Coef r) →ₗ[ℂ] E m :=
  (TensorProduct.rid ℂ (E m)).toLinearMap.comp
    (TensorProduct.map LinearMap.id (Matrix.entryLinearMap ℂ ℂ k l))

/-- Compare ordinary and model heat coefficients by their radial transport
recursions, at any finite order. The final two entry identities identify
the linear connection and constant potential of that same H in Mehler coordinates. -/
def statement : Prop :=
  ∀ {m r : ℕ} (Q : Ball (2*m) r), ∃ P : Local (2*m) (Coef r),
    (∀ i j a b, P.R i j a b =
      ((pd i (Q.LC j) 0 b a - pd j (Q.LC i) 0 b a +
        (Q.LC i 0 * Q.LC j 0 - Q.LC j 0 * Q.LC i 0) b a : ℝ) : ℂ)) ∧
    (∀ i j, P.F i j [] = pd i (Q.W j) 0 - pd j (Q.W i) 0 +
      (Q.W i 0 * Q.W j 0 - Q.W j 0 * Q.W i 0) +
      ((pd i (Q.L j) 0 - pd j (Q.L i) 0) / 2) • (1 : Coef r)) ∧
    (∀ f : Getzler.X (2*m) → Total (2*m) r, ContDiffAt ℝ ∞ f 0 →
      (∃ u, realizes u f) ∧ ∀ u, realizes u f → realizes (P.square u) (Q.D (Q.D f))) ∧
    (∀ (d : ℤ) u v, Weight d u v → Weight (d+2) (P.square u) (P.H v)) ∧
    (∀ N u, Q.transport N u → ∀ j ≤ N,
      realizes (P.heat j) (u j) ∧ Weight (2*j) (P.heat j) (P.model j) ∧
      Degree (2*m) (Coef r) (2*j) (P.heat j []) (P.model j [])) ∧
    ∃ (R : Spatial m) (F : Mat m r),
      (∀ i j, (R i j).val = curvature P i j) ∧
      (∀ i j, P.modelConnection i [j] =
        ((-1/4 : ℂ) • (R i j).val) ⊗ₜ[ℂ] (1 : Coef r)) ∧
      (∀ k l, (F k l).val = entry m k l P.modelPotential) ∧
      R.transpose = -R ∧ (∀ i j, Two (R i j)) ∧ (∀ k l, Two (F k l)) ∧
      Formula R ∧ Heat R F ∧ Pole R F ∧ Diagonal R F ∧
      (∀ t : ℝ, ((t/2) • R)^(m+1) = 0 ∧ ((-t) • F)^(m+1) = 0) ∧
      (m = 0 → ∀ t : ℝ, 0 < t → kernel R F t 0 = 1)

end IndexGeometry.GEO12.NormalOperator
